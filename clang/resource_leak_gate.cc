#include "gate_common.h"

#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/StmtCXX.h"
#include "clang/Analysis/CFG.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"

#include <algorithm>
#include <cstdint>
#include <deque>
#include <functional>
#include <memory>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

using namespace clang;

constexpr llvm::StringLiteral kAcquirePrefix = "safecpp.acquire_resource:";
constexpr llvm::StringLiteral kReleasePrefix = "safecpp.release_resource:";
constexpr llvm::StringLiteral kEscapePrefix = "safecpp.escape_resource:";
constexpr llvm::StringLiteral kMixedKind = "<mixed>";

constexpr llvm::StringLiteral kDiagLeak = "resource handle leaked without release";
constexpr llvm::StringLiteral kDiagOverwrite =
    "overwriting open resource handle leaks previous resource";
constexpr llvm::StringLiteral kDiagDoubleRelease = "double release/close of resource handle";
constexpr llvm::StringLiteral kDiagMismatch =
    "resource handle released with mismatched releaser";
constexpr llvm::StringLiteral kDiagUseAfterClose = "use of resource handle after close/release";

enum class DiagKind : uint8_t {
    Leak = 1,
    Overwrite = 2,
    DoubleRelease = 3,
    Mismatch = 4,
    UseAfterClose = 5,
};

enum class ResourceState : uint8_t {
    Unowned,
    Open,
    MaybeOpen,
    Closed,
    MaybeClosed,
    Escaped,
};

struct ResourceValue {
    static constexpr uint8_t BitUnowned = 1u << 0;
    static constexpr uint8_t BitOpen = 1u << 1;
    static constexpr uint8_t BitClosed = 1u << 2;
    static constexpr uint8_t BitEscaped = 1u << 3;

    uint8_t bits = BitUnowned;
    std::string kind;
    // Canonical unqualified origin type of the acquired resource handle when uniform across
    // incoming paths (e.g., `int` for a POSIX fd stored into a wider `long` variable), so
    // lossless round-trips back to the origin type remain value-preserving while true narrowing
    // is rejected.
    QualType origin_type;
    bool origin_type_mixed = false;

    static QualType canonical_origin_type(QualType ty) {
        if (ty.isNull()) return QualType();
        return ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
    }

    static ResourceValue unowned() { return ResourceValue{BitUnowned, {}, {}, false}; }
    static ResourceValue open(llvm::StringRef k, QualType orig_ty = QualType()) {
        return ResourceValue{BitOpen, k.str(), canonical_origin_type(orig_ty), false};
    }
    static ResourceValue closed(llvm::StringRef k) {
        return ResourceValue{BitClosed, k.str(), {}, false};
    }
    static ResourceValue escaped(llvm::StringRef k) {
        return ResourceValue{BitEscaped, k.str(), {}, false};
    }

    bool has(uint8_t bit) const { return (bits & bit) != 0; }
    bool may_be_open() const { return has(BitOpen); }
    bool may_be_closed() const { return has(BitClosed); }

    ResourceState state() const {
        if (bits == BitUnowned) return ResourceState::Unowned;
        if (bits == BitOpen) return ResourceState::Open;
        if (bits == BitClosed) return ResourceState::Closed;
        if (bits == BitEscaped) return ResourceState::Escaped;
        if (has(BitClosed)) return ResourceState::MaybeClosed;
        if (has(BitOpen)) return ResourceState::MaybeOpen;
        return ResourceState::Escaped;
    }

    bool join_from(const ResourceValue& other) {
        bool changed = false;
        const uint8_t merged = bits | other.bits;
        if (merged != bits) {
            bits = merged;
            changed = true;
        }
        if (!other.kind.empty() && kind != kMixedKind) {
            if (kind.empty()) {
                kind = other.kind;
                changed = true;
            } else if (kind != other.kind) {
                kind = kMixedKind.str();
                changed = true;
            }
        }
        if (!origin_type_mixed) {
            if (other.origin_type_mixed) {
                origin_type = QualType();
                origin_type_mixed = true;
                changed = true;
            } else if (!other.origin_type.isNull()) {
                if (origin_type.isNull()) {
                    origin_type = other.origin_type;
                    changed = true;
                } else if (origin_type != other.origin_type) {
                    origin_type = QualType();
                    origin_type_mixed = true;
                    changed = true;
                }
            }
        }
        return changed;
    }

    void refine_invalid() {
        if (has(BitOpen)) {
            bits = static_cast<uint8_t>((bits & ~BitOpen) | BitUnowned);
        }
    }

    void refine_valid() {
        if (has(BitUnowned) && (bits & (BitOpen | BitClosed | BitEscaped)) != 0) {
            bits = static_cast<uint8_t>(bits & ~BitUnowned);
        }
    }
};

struct FieldStep {
    const FieldDecl* field = nullptr;
    int synthetic_index = -1;  // Used only when field == nullptr (opaque non-RAII ctor arg).

    bool operator==(const FieldStep& other) const {
        return field == other.field && synthetic_index == other.synthetic_index;
    }
    bool operator!=(const FieldStep& other) const { return !(*this == other); }
};

// A first-class resource storage location: either a root local variable `(var, {})`, a
// nested field path inside a tracked non-RAII local aggregate `(var, {f1, f2, ...})`, a
// synthetic constant descriptor slot `(var == nullptr, const_fd >= 3)` created by dup2/dup3,
// a synthetic temporary descriptor slot `(var == nullptr, temp_expr != nullptr)` created
// for an unslotted acquisition passed to fdopen/fdopendir, or a synthetic `std::exchange`
// pre-overwrite result slot `(var == nullptr, exchange_expr != nullptr, path)` (used for
// `std::exchange` and consumed postfix increment/decrement expressions).
struct Slot {
    const VarDecl* var = nullptr;
    int64_t const_fd = -1;
    const Expr* temp_expr = nullptr;
    const Expr* exchange_expr = nullptr;
    const Expr* init_obj_expr = nullptr;
    llvm::SmallVector<FieldStep, 4> path;
    QualType type;
    uint32_t id = 0;

    bool is_const_fd() const { return !var && const_fd >= 0; }
    bool is_temp_fd() const {
        return !var && temp_expr != nullptr && !exchange_expr && !init_obj_expr;
    }
    bool is_exchange_result() const { return !var && exchange_expr != nullptr; }
    bool is_init_obj() const { return !var && init_obj_expr != nullptr; }
    bool is_synthetic() const { return !var; }
    bool is_root() const { return path.empty(); }
    bool has_param_root() const { return var && isa<ParmVarDecl>(var); }
    const FieldDecl* terminal_field() const {
        return !path.empty() ? path.back().field : nullptr;
    }

    bool has_prefix(const Slot* prefix) const {
        if (!prefix) return false;
        if (exchange_expr || prefix->exchange_expr) {
            if (exchange_expr != prefix->exchange_expr) return false;
        } else if (init_obj_expr || prefix->init_obj_expr) {
            if (init_obj_expr != prefix->init_obj_expr) return false;
        } else if (is_synthetic() || prefix->is_synthetic()) {
            return this == prefix;
        } else if (var != prefix->var) {
            return false;
        }
        if (prefix->path.size() > path.size()) return false;
        for (size_t i = 0; i < prefix->path.size(); ++i) {
            if (path[i] != prefix->path[i]) return false;
        }
        return true;
    }

    static bool less(const Slot* a, const Slot* b) {
        if (a == b) return false;
        if (!a) return true;
        if (!b) return false;
        return a->id < b->id;
    }
};

// Per-function interned arena of pointer-stable `Slot` objects.
class SlotPool {
    std::deque<Slot> storage;
    llvm::DenseMap<const VarDecl*, llvm::SmallVector<const Slot*, 4>> by_var;
    llvm::DenseMap<int64_t, const Slot*> by_const_fd;
    llvm::DenseMap<const CallExpr*, const Slot*> by_temp_fd;
    llvm::DenseMap<const Expr*, llvm::SmallVector<const Slot*, 4>> by_exchange;
    llvm::DenseMap<const Expr*, llvm::SmallVector<const Slot*, 4>> by_init_obj;

public:
    const Slot* get_root(const VarDecl* var) {
        if (!var) return nullptr;
        return get_slot(var, {});
    }

    const Slot* get_const_fd(int64_t fd, QualType int_ty) {
        if (fd < 3) return nullptr;
        if (auto it = by_const_fd.find(fd); it != by_const_fd.end()) return it->second;
        const uint32_t id = static_cast<uint32_t>(storage.size());
        storage.push_back(Slot{nullptr, fd, nullptr, nullptr, nullptr, {}, int_ty, id});
        const Slot* ptr = &storage.back();
        by_const_fd[fd] = ptr;
        return ptr;
    }

    const Slot* find_const_fd(int64_t fd) const {
        if (fd < 3) return nullptr;
        auto it = by_const_fd.find(fd);
        return (it != by_const_fd.end()) ? it->second : nullptr;
    }

    const Slot* get_temp_fd(const CallExpr* call, const Expr* temp_expr, QualType int_ty) {
        if (!call) return nullptr;
        if (auto it = by_temp_fd.find(call); it != by_temp_fd.end()) return it->second;
        const Expr* loc_expr =
            (temp_expr && temp_expr->getBeginLoc().isValid()) ? temp_expr : call;
        const uint32_t id = static_cast<uint32_t>(storage.size());
        storage.push_back(Slot{nullptr, -1, loc_expr, nullptr, nullptr, {}, int_ty, id});
        const Slot* ptr = &storage.back();
        by_temp_fd[call] = ptr;
        return ptr;
    }

    const Slot* find_temp_fd(const CallExpr* call) const {
        if (!call) return nullptr;
        auto it = by_temp_fd.find(call);
        return (it != by_temp_fd.end()) ? it->second : nullptr;
    }

    const Slot* get_exchange_slot(const Expr* expr,
                                  llvm::ArrayRef<FieldStep> path = {},
                                  QualType explicit_type = QualType()) {
        if (!expr) return nullptr;
        auto& list = by_exchange[expr];
        for (const Slot* s : list) {
            if (s->path.size() == path.size() &&
                std::equal(s->path.begin(), s->path.end(), path.begin())) {
                return s;
            }
        }
        QualType ty = explicit_type;
        if (ty.isNull()) {
            if (path.empty()) {
                ty = expr->getType();
            } else if (path.back().field) {
                ty = path.back().field->getType();
            }
        }
        if (!ty.isNull()) ty = ty.getNonReferenceType();
        const uint32_t id = static_cast<uint32_t>(storage.size());
        storage.push_back(Slot{nullptr, -1, expr, expr, nullptr,
                               llvm::SmallVector<FieldStep, 4>(path.begin(), path.end()), ty, id});
        const Slot* ptr = &storage.back();
        list.push_back(ptr);
        return ptr;
    }

    const Slot* find_exchange_slot(const Expr* expr,
                                   llvm::ArrayRef<FieldStep> path = {}) const {
        if (!expr) return nullptr;
        auto it = by_exchange.find(expr);
        if (it == by_exchange.end()) return nullptr;
        for (const Slot* s : it->second) {
            if (s->path.size() == path.size() &&
                std::equal(s->path.begin(), s->path.end(), path.begin())) {
                return s;
            }
        }
        return nullptr;
    }

    const Slot* get_init_obj_slot(const Expr* expr,
                                  llvm::ArrayRef<FieldStep> path = {},
                                  QualType explicit_type = QualType()) {
        if (!expr) return nullptr;
        auto& list = by_init_obj[expr];
        for (const Slot* s : list) {
            if (s->path.size() == path.size() &&
                std::equal(s->path.begin(), s->path.end(), path.begin())) {
                return s;
            }
        }
        QualType ty = explicit_type;
        if (ty.isNull()) {
            if (path.empty()) {
                ty = expr->getType();
            } else if (path.back().field) {
                ty = path.back().field->getType();
            }
        }
        if (!ty.isNull()) ty = ty.getNonReferenceType();
        const uint32_t id = static_cast<uint32_t>(storage.size());
        storage.push_back(Slot{nullptr, -1, expr, nullptr, expr,
                               llvm::SmallVector<FieldStep, 4>(path.begin(), path.end()), ty, id});
        const Slot* ptr = &storage.back();
        list.push_back(ptr);
        return ptr;
    }

    const Slot* find_init_obj_slot(const Expr* expr,
                                   llvm::ArrayRef<FieldStep> path = {}) const {
        if (!expr) return nullptr;
        auto it = by_init_obj.find(expr);
        if (it == by_init_obj.end()) return nullptr;
        for (const Slot* s : it->second) {
            if (s->path.size() == path.size() &&
                std::equal(s->path.begin(), s->path.end(), path.begin())) {
                return s;
            }
        }
        return nullptr;
    }

    const Slot* get_slot(const VarDecl* var,
                         llvm::ArrayRef<FieldStep> path,
                         QualType explicit_type = QualType()) {
        if (!var) return nullptr;
        auto& list = by_var[var];
        for (const Slot* s : list) {
            if (s->path.size() == path.size() &&
                std::equal(s->path.begin(), s->path.end(), path.begin())) {
                return s;
            }
        }
        QualType ty = explicit_type;
        if (ty.isNull()) {
            if (path.empty()) {
                ty = var->getType();
            } else if (path.back().field) {
                ty = path.back().field->getType();
            }
        }
        if (!ty.isNull()) ty = ty.getNonReferenceType();
        const uint32_t id = static_cast<uint32_t>(storage.size());
        storage.push_back(Slot{var, -1, nullptr, nullptr, nullptr,
                               llvm::SmallVector<FieldStep, 4>(path.begin(), path.end()), ty, id});
        const Slot* ptr = &storage.back();
        list.push_back(ptr);
        return ptr;
    }

    const Slot* get_field(const Slot* parent, const FieldDecl* field) {
        if (!parent || !field) return nullptr;
        llvm::SmallVector<FieldStep, 4> path(parent->path.begin(), parent->path.end());
        path.push_back(FieldStep{field, -1});
        if (parent->is_exchange_result()) {
            return get_exchange_slot(parent->exchange_expr, path, field->getType());
        }
        if (parent->is_init_obj()) {
            return get_init_obj_slot(parent->init_obj_expr, path, field->getType());
        }
        return get_slot(parent->var, path, field->getType());
    }

    const Slot* get_subpath(const Slot* parent,
                            llvm::ArrayRef<FieldStep> suffix,
                            QualType explicit_type = QualType()) {
        if (!parent) return nullptr;
        if (suffix.empty()) return parent;
        llvm::SmallVector<FieldStep, 4> path(parent->path.begin(), parent->path.end());
        path.append(suffix.begin(), suffix.end());
        if (parent->is_exchange_result()) {
            return get_exchange_slot(parent->exchange_expr, path, explicit_type);
        }
        if (parent->is_init_obj()) {
            return get_init_obj_slot(parent->init_obj_expr, path, explicit_type);
        }
        return get_slot(parent->var, path, explicit_type);
    }
};

struct GuardInfo {
    // Canonical (id-sorted, deduplicated, non-null) guarded resource slots.
    // A boolean-returning out-param acquirer with multiple SAFECPP_ACQUIRE_RESOURCE outputs
    // populates all annotated target slots here so failure/success edges refine every output.
    llvm::SmallVector<const Slot*, 2> targets;
    bool true_means_valid = true;
    bool from_direct_call = false;

    GuardInfo() = default;
    GuardInfo(const Slot* single_target, bool tmv, bool direct = false)
        : true_means_valid(tmv), from_direct_call(direct) {
        if (single_target) targets.push_back(single_target);
    }
    GuardInfo(llvm::SmallVector<const Slot*, 2> tgts, bool tmv, bool direct = false)
        : targets(std::move(tgts)), true_means_valid(tmv), from_direct_call(direct) {
        normalize_targets();
    }

    bool empty() const { return targets.empty(); }
    bool has_target(const Slot* s) const {
        return s && std::find(targets.begin(), targets.end(), s) != targets.end();
    }
    void normalize_targets() {
        targets.erase(std::remove(targets.begin(), targets.end(), nullptr), targets.end());
        std::sort(targets.begin(), targets.end(), Slot::less);
        targets.erase(std::unique(targets.begin(), targets.end()), targets.end());
    }

    bool operator==(const GuardInfo& other) const {
        return targets == other.targets && true_means_valid == other.true_means_valid &&
               from_direct_call == other.from_direct_call;
    }
    bool operator!=(const GuardInfo& other) const { return !(*this == other); }
};

enum class RebindFailureAction : uint8_t {
    RestoreTarget,  // dup2/dup3, signalfd(existing_fd): failure preserves pre-call target state
    CloseTarget,    // freopen: failure closes the original stream (and all its prior aliases)
};

struct PendingRebindInfo {
    const Slot* target = nullptr;
    RebindFailureAction on_failure = RebindFailureAction::RestoreTarget;
    // Canonical (id-sorted) pre-call ResourceValue for each slot in target's alias group.
    llvm::SmallVector<std::pair<const Slot*, ResourceValue>, 4> saved_states;
    // Pre-call conditional open-alias coverage for target (if any).
    llvm::SmallVector<const Slot*, 2> saved_open_deps;
    // True when keyed on `target` itself for a direct call in a condition
    // (e.g. `if (dup2(src, dst) < 0)` or `if (!freopen(..., f))`).
    bool direct_call = false;
    // Non-null when the return value overwrote a member of `target`'s own alias group
    // (e.g. `dst = dup2(src, dst)` or `f = freopen(..., f)`).
    const Slot* overwritten_slot = nullptr;
    // Source location of the self-overwriting assignment (for diagnostics on failure).
    SourceLocation assign_loc;

    bool has_saved_slot(const Slot* s) const {
        for (const auto& [sv, _] : saved_states) {
            if (sv == s) return true;
        }
        return false;
    }

    bool operator==(const PendingRebindInfo& other) const {
        if (target != other.target || on_failure != other.on_failure ||
            direct_call != other.direct_call || overwritten_slot != other.overwritten_slot ||
            assign_loc.getRawEncoding() != other.assign_loc.getRawEncoding() ||
            saved_states.size() != other.saved_states.size() ||
            saved_open_deps != other.saved_open_deps) {
            return false;
        }
        for (size_t i = 0; i < saved_states.size(); ++i) {
            if (saved_states[i].first != other.saved_states[i].first ||
                saved_states[i].second.bits != other.saved_states[i].second.bits ||
                saved_states[i].second.kind != other.saved_states[i].second.kind ||
                saved_states[i].second.origin_type != other.saved_states[i].second.origin_type ||
                saved_states[i].second.origin_type_mixed !=
                    other.saved_states[i].second.origin_type_mixed) {
                return false;
            }
        }
        return true;
    }
    bool operator!=(const PendingRebindInfo& other) const { return !(*this == other); }
};

struct AdoptedInfo {
    // Adopted underlying descriptor slot (or nullptr if overwritten/dead after being closed).
    const Slot* src_fd = nullptr;
    // True once the wrapper has been proven non-null (fdopen/fdopendir succeeded).
    bool confirmed = false;
    // True if the adopted underlying descriptor was directly closed while the wrapper is live.
    bool src_closed = false;

    bool operator==(const AdoptedInfo& other) const {
        return src_fd == other.src_fd && confirmed == other.confirmed &&
               src_closed == other.src_closed;
    }
    bool operator!=(const AdoptedInfo& other) const { return !(*this == other); }
};

struct CfgState {
    bool initialized = false;
    llvm::DenseMap<const Slot*, ResourceValue> vars;
    // Canonical must-alias map: maps each non-root member of an alias group to the minimum-id
    // Slot* representative of its group. Roots are not present as keys.
    llvm::DenseMap<const Slot*, const Slot*> alias_of;
    // Conditional / path-dependent open-alias coverage:
    // If `open_alias_deps[slot] = D` (sorted, deduplicated, non-empty, not containing `slot`),
    // then on every path reaching this point where `slot` holds an Open handle, `slot`
    // must-aliases some `d` in `D`.
    llvm::DenseMap<const Slot*, llvm::SmallVector<const Slot*, 2>> open_alias_deps;
    // Boolean guard variable tracking: e.g., bool ok = (fd >= 0); or bool ok = try_acquire(&h);
    llvm::DenseMap<const Slot*, GuardInfo> bool_guards;
    // Tracked local slots (or aggregate prefixes) whose address was taken or to which a
    // persistent non-const reference/capture was bound, preventing stale bool_guards entries.
    llvm::DenseSet<const Slot*> aliased_bool_slots;
    // Lifecycle adoption from fdopen/fdopendir: wrapper -> adopted source fd info.
    // Pending until the wrapper is validated non-null, then retained until release or overwrite.
    llvm::DenseMap<const Slot*, AdoptedInfo> adopted_from;
    // Pending conditional rebind/alias results (dup2/dup3, signalfd reconfig, freopen).
    llvm::DenseMap<const Slot*, PendingRebindInfo> pending_rebinds;
    // Active local RAII scope-guard variables (e.g. `ScopeGuard g([&fd] { if (fd >= 0) close(fd); });`)
    // mapped to the local slots their wrapped lambda may release when `~g()` runs.
    llvm::DenseMap<const VarDecl*, llvm::SmallVector<const Slot*, 2>> raii_guards;
    // Progress counters for aggregate/constructor temporary init objects (`init_obj_expr` ->
    // next element index to populate). Cleared when the temporary init object is retired.
    llvm::DenseMap<const Expr*, unsigned> init_obj_progress;

    bool has_init_obj(const Expr* expr) const {
        if (!expr) return false;
        if (init_obj_progress.count(expr)) return true;
        for (const auto& [s, _] : vars) {
            if (s->init_obj_expr == expr) return true;
        }
        return false;
    }

    static bool slot_less(const Slot* a, const Slot* b) { return a->id < b->id; }

    static bool dense_ptr_maps_equal(
        const llvm::DenseMap<const Slot*, const Slot*>& a,
        const llvm::DenseMap<const Slot*, const Slot*>& b) {
        if (a.size() != b.size()) return false;
        for (const auto& [k, v] : a) {
            auto it = b.find(k);
            if (it == b.end() || it->second != v) return false;
        }
        return true;
    }

    static bool open_alias_maps_equal(
        const llvm::DenseMap<const Slot*, llvm::SmallVector<const Slot*, 2>>& a,
        const llvm::DenseMap<const Slot*, llvm::SmallVector<const Slot*, 2>>& b) {
        if (a.size() != b.size()) return false;
        for (const auto& [k, v] : a) {
            auto it = b.find(k);
            if (it == b.end() || it->second != v) return false;
        }
        return true;
    }

    static void normalize_dep_list(const Slot* self, llvm::SmallVectorImpl<const Slot*>& deps) {
        deps.erase(std::remove(deps.begin(), deps.end(), self), deps.end());
        std::sort(deps.begin(), deps.end(), slot_less);
        deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
    }

    bool join_from(const CfgState& other) {
        if (!other.initialized) return false;
        if (!initialized) {
            *this = other;
            return true;
        }
        bool changed = false;

        // Flat-lattice join for fdopen/fdopendir adoptions (must run before mutating vars):
        // A path where the wrapper is strictly Unowned (null) acts as Bottom for that wrapper;
        // a path where the wrapper is non-Unowned without a matching adoption acts as Top.
        if (!adopted_from.empty() || !other.adopted_from.empty()) {
            llvm::SmallPtrSet<const Slot*, 4> wrappers;
            for (const auto& [w, _] : adopted_from) wrappers.insert(w);
            for (const auto& [w, _] : other.adopted_from) wrappers.insert(w);

            for (const Slot* w : wrappers) {
                const bool this_unowned = (get_slot(w).bits == ResourceValue::BitUnowned);
                const bool other_unowned = (other.get_slot(w).bits == ResourceValue::BitUnowned);
                auto it_this = adopted_from.find(w);
                auto it_other = other.adopted_from.find(w);
                const bool has_this = (it_this != adopted_from.end());
                const bool has_other = (it_other != other.adopted_from.end());

                bool has_merged = false;
                AdoptedInfo merged;
                if (this_unowned && !has_this) {
                    has_merged = has_other;
                    if (has_other) merged = it_other->second;
                } else if (other_unowned && !has_other) {
                    has_merged = has_this;
                    if (has_this) merged = it_this->second;
                } else if (has_this && has_other) {
                    const AdoptedInfo& a = it_this->second;
                    const AdoptedInfo& b = it_other->second;
                    const Slot* common_src = nullptr;
                    if (a.src_fd == b.src_fd) {
                        common_src = a.src_fd;
                    } else if (a.src_fd && b.src_fd) {
                        const bool aliased_here = are_aliased(a.src_fd, b.src_fd);
                        const bool aliased_there = other.are_aliased(a.src_fd, b.src_fd);
                        if (aliased_here && aliased_there) {
                            common_src = slot_less(a.src_fd, b.src_fd) ? a.src_fd : b.src_fd;
                        } else if (aliased_here) {
                            common_src = b.src_fd;
                        } else if (aliased_there) {
                            common_src = a.src_fd;
                        }
                    }
                    if (common_src || (a.src_fd == nullptr && b.src_fd == nullptr)) {
                        has_merged = true;
                        merged = AdoptedInfo{common_src, a.confirmed && b.confirmed,
                                             a.src_closed || b.src_closed};
                    } else if (a.src_closed && b.src_closed) {
                        has_merged = true;
                        merged = AdoptedInfo{nullptr, a.confirmed && b.confirmed, true};
                    }
                }

                if (has_merged) {
                    if (!has_this || it_this->second != merged) {
                        adopted_from[w] = merged;
                        changed = true;
                    }
                } else if (has_this) {
                    adopted_from.erase(w);
                    changed = true;
                }
            }
        }

        llvm::SmallPtrSet<const Expr*, 4> this_init_objs;
        llvm::SmallPtrSet<const Expr*, 4> other_init_objs;
        for (const auto& [s, _] : vars) {
            if (s->is_init_obj()) this_init_objs.insert(s->init_obj_expr);
        }
        for (const auto& [e, _] : init_obj_progress) this_init_objs.insert(e);
        for (const auto& [s, _] : other.vars) {
            if (s->is_init_obj()) other_init_objs.insert(s->init_obj_expr);
        }
        for (const auto& [e, _] : other.init_obj_progress) other_init_objs.insert(e);

        // Pre-compute post-join must-alias equivalence classes (intersection) and conditional
        // open-alias coverage before mutating `vars` / `alias_of`.
        llvm::DenseMap<const Slot*, const Slot*> new_aliases;
        if (!alias_of.empty()) {
            llvm::SmallPtrSet<const Slot*, 8> participants;
            for (const auto& [member, rep] : alias_of) {
                participants.insert(member);
                participants.insert(rep);
            }
            llvm::DenseMap<std::pair<const Slot*, const Slot*>, llvm::SmallVector<const Slot*, 4>>
                buckets;
            for (const Slot* s : participants) {
                if (s->is_init_obj() && !other_init_objs.count(s->init_obj_expr)) continue;
                buckets[{alias_root(s), other.alias_root(s)}].push_back(s);
            }
            for (const auto& [key, members] : buckets) {
                if (members.size() < 2) continue;
                const Slot* new_root = members[0];
                for (size_t i = 1; i < members.size(); ++i) {
                    if (slot_less(members[i], new_root)) new_root = members[i];
                }
                for (const Slot* m : members) {
                    if (m != new_root) new_aliases[m] = new_root;
                }
            }
        }
        // Preserve aliases for synthetic `init_obj` expressions that exist on only one side
        // (the absent side never evaluated that expression, so it acts as Bottom).
        auto preserve_one_sided_init_obj_aliases =
            [&](const CfgState& src, const llvm::SmallPtrSetImpl<const Expr*>& src_objs,
                const llvm::SmallPtrSetImpl<const Expr*>& absent_in) {
                if (src.alias_of.empty()) return;
                auto find_new_root = [&](const Slot* s) -> const Slot* {
                    if (auto it = new_aliases.find(s); it != new_aliases.end()) return it->second;
                    return s;
                };
                auto merge_new_alias = [&](const Slot* a, const Slot* b) {
                    const Slot* ra = find_new_root(a);
                    const Slot* rb = find_new_root(b);
                    if (ra == rb) return;
                    const Slot* keep = slot_less(ra, rb) ? ra : rb;
                    const Slot* drop = (keep == ra) ? rb : ra;
                    for (auto& [k, v] : new_aliases) {
                        if (v == drop) v = keep;
                    }
                    new_aliases[drop] = keep;
                };
                llvm::SmallPtrSet<const Slot*, 8> seen_src_roots;
                for (const auto& [member, rep] : src.alias_of) {
                    for (const Slot* candidate : {member, rep}) {
                        if (!candidate->is_init_obj() ||
                            !src_objs.count(candidate->init_obj_expr) ||
                            absent_in.count(candidate->init_obj_expr)) {
                            continue;
                        }
                        const Slot* src_root = src.alias_root(candidate);
                        if (!seen_src_roots.insert(src_root).second) continue;
                        const auto grp = src.alias_group(src_root);
                        llvm::DenseMap<const Expr*, llvm::SmallVector<const Slot*, 4>> by_expr;
                        const Slot* ext_root = nullptr;
                        bool ext_ambiguous = false;
                        for (const Slot* m : grp) {
                            if (m->is_init_obj() && !absent_in.count(m->init_obj_expr)) {
                                by_expr[m->init_obj_expr].push_back(m);
                            } else {
                                const Slot* nr = find_new_root(m);
                                if (!ext_root) {
                                    ext_root = nr;
                                } else if (ext_root != nr) {
                                    ext_ambiguous = true;
                                }
                            }
                        }
                        for (auto& [_, slots_for_e] : by_expr) {
                            for (size_t i = 1; i < slots_for_e.size(); ++i) {
                                merge_new_alias(slots_for_e[0], slots_for_e[i]);
                            }
                            if (ext_root && !ext_ambiguous && !slots_for_e.empty()) {
                                merge_new_alias(slots_for_e[0], ext_root);
                            }
                        }
                    }
                }
            };
        preserve_one_sided_init_obj_aliases(*this, this_init_objs, other_init_objs);
        preserve_one_sided_init_obj_aliases(other, other_init_objs, this_init_objs);

        llvm::DenseMap<const Slot*, llvm::SmallVector<const Slot*, 2>> new_open_alias_deps;
        if (!alias_of.empty() || !other.alias_of.empty() || !open_alias_deps.empty() ||
            !other.open_alias_deps.empty()) {
            llvm::SmallPtrSet<const Slot*, 8> has_new_must_alias;
            for (const auto& [m, rep] : new_aliases) {
                has_new_must_alias.insert(m);
                has_new_must_alias.insert(rep);
            }
            auto new_alias_root_of = [&](const Slot* s) -> const Slot* {
                if (auto it = new_aliases.find(s); it != new_aliases.end()) return it->second;
                return s;
            };
            auto get_cover = [](const CfgState& st, const Slot* s, bool allow_must_alias,
                                llvm::SmallVectorImpl<const Slot*>& out) -> bool {
                if (!st.get_slot(s).may_be_open()) return true;
                if (auto it = st.open_alias_deps.find(s);
                    it != st.open_alias_deps.end() && !it->second.empty()) {
                    out.append(it->second.begin(), it->second.end());
                    return true;
                }
                if (allow_must_alias) {
                    const Slot* best = nullptr;
                    for (const Slot* m : st.alias_group(s)) {
                        if (m != s && st.vars.count(m) && (!best || slot_less(m, best))) {
                            best = m;
                        }
                    }
                    if (best) {
                        out.push_back(best);
                        return true;
                    }
                }
                return false;
            };

            llvm::SmallPtrSet<const Slot*, 16> candidates;
            for (const auto& [s, rv] : vars) {
                if (rv.may_be_open()) candidates.insert(s);
            }
            for (const auto& [s, rv] : other.vars) {
                if (rv.may_be_open()) candidates.insert(s);
            }
            for (const auto& [s, _] : open_alias_deps) candidates.insert(s);
            for (const auto& [s, _] : other.open_alias_deps) candidates.insert(s);

            for (const Slot* s : candidates) {
                if (!get_slot(s).may_be_open() && !other.get_slot(s).may_be_open()) continue;
                const bool allow_must = !has_new_must_alias.count(s);
                llvm::SmallVector<const Slot*, 4> d1;
                llvm::SmallVector<const Slot*, 4> d2;
                if (get_cover(*this, s, allow_must, d1) && get_cover(other, s, allow_must, d2)) {
                    llvm::SmallVector<const Slot*, 2> merged;
                    const Slot* s_new_root = new_alias_root_of(s);
                    auto append_dep = [&](const Slot* d) {
                        if (!d) return;
                        const Slot* dr = new_alias_root_of(d);
                        if (dr != s && dr != s_new_root) merged.push_back(dr);
                    };
                    for (const Slot* d : d1) append_dep(d);
                    for (const Slot* d : d2) append_dep(d);
                    normalize_dep_list(s, merged);
                    if (!merged.empty()) {
                        new_open_alias_deps[s] = std::move(merged);
                    }
                }
            }
        }

        for (const auto& [slot, val] : other.vars) {
            auto it = vars.find(slot);
            if (it == vars.end()) {
                if (slot->is_init_obj() && !this_init_objs.count(slot->init_obj_expr)) {
                    vars.try_emplace(slot, val);
                } else {
                    ResourceValue merged = ResourceValue::unowned();
                    merged.join_from(val);
                    vars.try_emplace(slot, std::move(merged));
                }
                changed = true;
            } else {
                changed |= it->second.join_from(val);
            }
        }
        for (auto& [slot, val] : vars) {
            if (!other.vars.count(slot)) {
                if (slot->is_init_obj() && !other_init_objs.count(slot->init_obj_expr)) {
                    continue;
                }
                changed |= val.join_from(ResourceValue::unowned());
            }
        }
        for (const auto& [expr, prog] : other.init_obj_progress) {
            auto it = init_obj_progress.find(expr);
            if (it == init_obj_progress.end()) {
                init_obj_progress[expr] = prog;
                changed = true;
            } else if (prog > it->second) {
                it->second = prog;
                changed = true;
            }
        }

        if (!dense_ptr_maps_equal(new_aliases, alias_of)) {
            alias_of = std::move(new_aliases);
            changed = true;
        }
        if (!open_alias_maps_equal(new_open_alias_deps, open_alias_deps)) {
            open_alias_deps = std::move(new_open_alias_deps);
            changed = true;
        }

        // Union join for externally aliased boolean guard slots.
        for (const Slot* as : other.aliased_bool_slots) {
            if (aliased_bool_slots.insert(as).second) {
                changed = true;
            }
        }

        // Intersection join for boolean guards.
        llvm::SmallVector<const Slot*, 4> drop_guards;
        for (auto& [gs, gi] : bool_guards) {
            auto it = other.bool_guards.find(gs);
            if (it == other.bool_guards.end() || is_bool_slot_aliased(gs) ||
                it->second.true_means_valid != gi.true_means_valid ||
                it->second.from_direct_call != gi.from_direct_call) {
                drop_guards.push_back(gs);
                continue;
            }
            if (it->second.targets != gi.targets) {
                llvm::SmallVector<const Slot*, 2> common;
                for (const Slot* t : gi.targets) {
                    if (it->second.has_target(t)) {
                        common.push_back(t);
                    }
                }
                if (common.empty()) {
                    drop_guards.push_back(gs);
                } else {
                    gi.targets = std::move(common);
                    changed = true;
                }
            }
        }
        for (const Slot* gs : drop_guards) {
            bool_guards.erase(gs);
            changed = true;
        }

        // Intersection join for pending conditional rebinds.
        llvm::SmallVector<const Slot*, 4> drop_rebinds;
        for (const auto& [rs, ri] : pending_rebinds) {
            auto it = other.pending_rebinds.find(rs);
            if (it == other.pending_rebinds.end() || it->second != ri) {
                drop_rebinds.push_back(rs);
            }
        }
        for (const Slot* rs : drop_rebinds) {
            pending_rebinds.erase(rs);
            changed = true;
        }

        // Intersection join for active local RAII scope-guard variables.
        llvm::SmallVector<const VarDecl*, 4> drop_raii_guards;
        for (const auto& [gv, targets] : raii_guards) {
            auto it = other.raii_guards.find(gv);
            if (it == other.raii_guards.end() || it->second != targets) {
                drop_raii_guards.push_back(gv);
            }
        }
        for (const VarDecl* gv : drop_raii_guards) {
            raii_guards.erase(gv);
            changed = true;
        }

        return changed;
    }

    ResourceValue get_slot(const Slot* slot) const {
        if (!slot) return ResourceValue::unowned();
        auto it = vars.find(slot);
        if (it == vars.end()) return ResourceValue::unowned();
        return it->second;
    }

    const Slot* alias_root(const Slot* slot) const {
        if (auto it = alias_of.find(slot); it != alias_of.end()) {
            return it->second;
        }
        return slot;
    }

    bool are_aliased(const Slot* a, const Slot* b) const {
        return a && b && (a == b || alias_root(a) == alias_root(b));
    }

    void add_alias(const Slot* a, const Slot* b) {
        if (!a || !b) return;
        const Slot* ra = alias_root(a);
        const Slot* rb = alias_root(b);
        if (ra == rb) return;
        const Slot* new_root = slot_less(ra, rb) ? ra : rb;
        const Slot* old_root = (new_root == ra) ? rb : ra;
        alias_of[old_root] = new_root;
        for (auto& [member, rep] : alias_of) {
            if (rep == old_root) rep = new_root;
        }
    }

    void invalidate_guards_for(const Slot* target) {
        if (!target || bool_guards.empty()) return;
        llvm::SmallVector<const Slot*, 4> drop;
        for (auto& [gs, gi] : bool_guards) {
            gi.targets.erase(
                std::remove_if(gi.targets.begin(), gi.targets.end(),
                               [&](const Slot* t) { return t && t->has_prefix(target); }),
                gi.targets.end());
            if (gi.targets.empty()) drop.push_back(gs);
        }
        for (const Slot* gs : drop) bool_guards.erase(gs);
    }

    void erase_bool_guards_under(const Slot* prefix) {
        if (!prefix || bool_guards.empty()) return;
        llvm::SmallVector<const Slot*, 4> drop;
        for (const auto& [gs, _] : bool_guards) {
            if (gs->has_prefix(prefix)) drop.push_back(gs);
        }
        for (const Slot* gs : drop) bool_guards.erase(gs);
    }

    bool is_bool_slot_aliased(const Slot* slot) const {
        if (!slot || aliased_bool_slots.empty()) return false;
        for (const Slot* as : aliased_bool_slots) {
            if (slot->has_prefix(as)) return true;
        }
        return false;
    }

    void mark_bool_slot_aliased(const Slot* slot) {
        if (!slot) return;
        erase_bool_guards_under(slot);
        if (!slot->is_synthetic()) {
            aliased_bool_slots.insert(slot);
        }
    }

    void invalidate_pending_rebinds_for(const Slot* slot) {
        if (!slot || pending_rebinds.empty()) return;
        llvm::SmallVector<const Slot*, 4> drop;
        for (const auto& [k, info] : pending_rebinds) {
            if (k == slot || info.target == slot || info.has_saved_slot(slot)) {
                drop.push_back(k);
            }
        }
        for (const Slot* k : drop) pending_rebinds.erase(k);
    }

    void invalidate_adoptions_for(const Slot* slot, const VarDecl* skip_var = nullptr) {
        if (!slot || adopted_from.empty()) return;
        const Slot* replacement = nullptr;
        for (const Slot* m : alias_group(slot)) {
            if (m != slot && (!skip_var || m->var != skip_var) && vars.count(m) &&
                (!replacement || slot_less(m, replacement))) {
                replacement = m;
            }
        }
        if (auto it = adopted_from.find(slot); it != adopted_from.end()) {
            const AdoptedInfo info = it->second;
            adopted_from.erase(it);
            if (replacement) {
                auto [rep_it, inserted] = adopted_from.try_emplace(replacement, info);
                if (!inserted) {
                    rep_it->second.confirmed = rep_it->second.confirmed && info.confirmed;
                    rep_it->second.src_closed = rep_it->second.src_closed || info.src_closed;
                }
            }
        }
        llvm::SmallVector<const Slot*, 4> drop;
        for (auto& [wrapper, info] : adopted_from) {
            if (info.src_fd == slot) {
                if (replacement) {
                    info.src_fd = replacement;
                } else if (info.src_closed) {
                    info.src_fd = nullptr;
                } else {
                    drop.push_back(wrapper);
                }
            }
        }
        for (const Slot* w : drop) adopted_from.erase(w);
    }

    enum class DepSatisfyKind : uint8_t { Close, Escape, Invalidate };

    // Propagate close, escape, or invalid-guard refinement of `initial_slots` to any slots
    // whose Open state is conditionally covered by `open_alias_deps`.
    void satisfy_open_alias_deps(llvm::ArrayRef<const Slot*> initial_slots,
                                 DepSatisfyKind satisfy_kind,
                                 llvm::StringRef expected_kind = {}) {
        if (open_alias_deps.empty()) return;
        llvm::SmallPtrSet<const Slot*, 8> visited;
        llvm::SmallVector<const Slot*, 8> worklist;
        for (const Slot* s : initial_slots) {
            if (s && visited.insert(s).second) worklist.push_back(s);
        }
        while (!worklist.empty()) {
            const Slot* cur = worklist.pop_back_val();
            open_alias_deps.erase(cur);
            if (open_alias_deps.empty()) break;

            llvm::SmallVector<const Slot*, 4> satisfied;
            for (auto& [holder, deps] : open_alias_deps) {
                auto it = std::find(deps.begin(), deps.end(), cur);
                if (it != deps.end()) {
                    deps.erase(it);
                    if (deps.empty()) satisfied.push_back(holder);
                }
            }
            for (const Slot* holder : satisfied) {
                open_alias_deps.erase(holder);
                for (const Slot* m : alias_group(holder)) {
                    invalidate_pending_rebinds_for(m);
                    if (auto it = vars.find(m); it != vars.end()) {
                        if (satisfy_kind == DepSatisfyKind::Close) {
                            if (it->second.bits != ResourceValue::BitUnowned) {
                                it->second.bits = static_cast<uint8_t>(
                                    (it->second.bits & ~ResourceValue::BitOpen) |
                                    ResourceValue::BitClosed);
                            }
                            if (it->second.kind.empty() && !expected_kind.empty()) {
                                it->second.kind = expected_kind.str();
                            }
                            invalidate_guards_for(m);
                        } else if (satisfy_kind == DepSatisfyKind::Invalidate) {
                            if (it->second.may_be_open()) {
                                it->second.bits = static_cast<uint8_t>(
                                    (it->second.bits & ~ResourceValue::BitOpen) |
                                    ResourceValue::BitUnowned);
                            }
                        } else if (it->second.may_be_open()) {
                            it->second.bits = static_cast<uint8_t>(
                                (it->second.bits & ~ResourceValue::BitOpen) |
                                ResourceValue::BitEscaped);
                        }
                    }
                    if (visited.insert(m).second) worklist.push_back(m);
                }
            }
        }
    }

    void break_aliases_for(const Slot* slot, const VarDecl* skip_var = nullptr) {
        if (!slot) return;
        // Update conditional open-alias dependencies before removing `slot` from its must-alias
        // group so a surviving must-alias can take over as the dependency target.
        if (!open_alias_deps.empty()) {
            const Slot* replacement = nullptr;
            for (const Slot* m : alias_group(slot)) {
                if (m != slot && (!skip_var || m->var != skip_var) && vars.count(m) &&
                    (!replacement || slot_less(m, replacement))) {
                    replacement = m;
                }
            }
            open_alias_deps.erase(slot);
            llvm::SmallVector<const Slot*, 4> drop_deps;
            for (auto& [holder, deps] : open_alias_deps) {
                auto it = std::find(deps.begin(), deps.end(), slot);
                if (it == deps.end()) continue;
                if (replacement && replacement != holder && !are_aliased(replacement, holder)) {
                    *it = replacement;
                    normalize_dep_list(holder, deps);
                    if (deps.empty()) drop_deps.push_back(holder);
                } else {
                    drop_deps.push_back(holder);
                }
            }
            for (const Slot* holder : drop_deps) {
                open_alias_deps.erase(holder);
            }
        }
        if (alias_of.erase(slot)) return;
        llvm::SmallVector<const Slot*, 4> children;
        for (const auto& [member, rep] : alias_of) {
            if (rep == slot) children.push_back(member);
        }
        if (children.empty()) return;
        const Slot* new_root = children[0];
        for (size_t i = 1; i < children.size(); ++i) {
            if (slot_less(children[i], new_root)) new_root = children[i];
        }
        alias_of.erase(new_root);
        for (const Slot* child : children) {
            if (child != new_root) alias_of[child] = new_root;
        }
    }

    llvm::SmallVector<const Slot*, 4> alias_group(const Slot* slot) const {
        if (!slot) return {};
        const Slot* root = alias_root(slot);
        llvm::SmallVector<const Slot*, 4> group;
        group.push_back(root);
        for (const auto& [member, rep] : alias_of) {
            if (rep == root) group.push_back(member);
        }
        return group;
    }

    llvm::SmallVector<const Slot*, 4> slots_with_prefix(const Slot* prefix,
                                                        bool strict = false) const {
        llvm::SmallVector<const Slot*, 4> out;
        if (!prefix) return out;
        for (const auto& [s, _] : vars) {
            if (s->has_prefix(prefix) && (!strict || s != prefix)) {
                out.push_back(s);
            }
        }
        std::sort(out.begin(), out.end(), slot_less);
        return out;
    }

    llvm::SmallVector<const Slot*, 4> all_slots_for_var(const VarDecl* vd) const {
        llvm::SmallPtrSet<const Slot*, 8> seen;
        llvm::SmallVector<const Slot*, 4> out;
        auto add = [&](const Slot* s) {
            if (s && s->var == vd && seen.insert(s).second) out.push_back(s);
        };
        for (const auto& [s, _] : vars) add(s);
        for (const auto& [s, _] : alias_of) add(s);
        for (const auto& [s, _] : open_alias_deps) add(s);
        for (const auto& [s, _] : bool_guards) add(s);
        for (const auto& [s, _] : adopted_from) add(s);
        for (const auto& [s, _] : pending_rebinds) add(s);
        std::sort(out.begin(), out.end(), slot_less);
        return out;
    }

    llvm::SmallVector<const Slot*, 8> all_slots_with_prefix(const Slot* prefix) const {
        llvm::SmallPtrSet<const Slot*, 8> seen;
        llvm::SmallVector<const Slot*, 8> out;
        if (!prefix) return out;
        auto add = [&](const Slot* s) {
            if (s && s->has_prefix(prefix) && seen.insert(s).second) out.push_back(s);
        };
        for (const auto& [s, _] : vars) add(s);
        for (const auto& [m, rep] : alias_of) {
            add(m);
            add(rep);
        }
        for (const auto& [h, deps] : open_alias_deps) {
            add(h);
            for (const Slot* d : deps) add(d);
        }
        for (const auto& [gs, gi] : bool_guards) {
            add(gs);
            for (const Slot* t : gi.targets) add(t);
        }
        for (const auto& [w, info] : adopted_from) {
            add(w);
            add(info.src_fd);
        }
        for (const auto& [k, info] : pending_rebinds) {
            add(k);
            add(info.target);
            add(info.overwritten_slot);
            for (const auto& [sv, _] : info.saved_states) add(sv);
            for (const Slot* d : info.saved_open_deps) add(d);
        }
        std::sort(out.begin(), out.end(), slot_less);
        return out;
    }

    // If `slot` currently holds Open ownership and another live slot remains in its
    // alias group (excluding slots owned by `skip_var` if provided), transfer Open ownership
    // to a surviving alias and return true.
    bool transfer_open_to_surviving_alias(const Slot* slot, const VarDecl* skip_var = nullptr) {
        if (!slot) return false;
        auto it = vars.find(slot);
        if (it == vars.end() || !it->second.may_be_open()) return false;

        const Slot* target = nullptr;
        for (const Slot* m : alias_group(slot)) {
            if (m == slot || m->is_exchange_result() ||
                (!slot->is_init_obj() && m->is_init_obj()) ||
                (skip_var && m->var == skip_var) || !vars.count(m)) {
                continue;
            }
            if (!target) {
                target = m;
                continue;
            }
            const bool m_is_init = m->is_init_obj();
            const bool t_is_init = target->is_init_obj();
            if (m_is_init != t_is_init) {
                if (!m_is_init) target = m;
                continue;
            }
            const bool m_is_param = m->has_param_root();
            const bool t_is_param = target->has_param_root();
            if (m_is_param != t_is_param) {
                if (!m_is_param) target = m;
            } else if (slot_less(m, target)) {
                target = m;
            }
        }
        if (target) {
            ResourceValue& dst_rv = vars[target];
            const bool target_was_open = dst_rv.may_be_open();
            dst_rv.bits = static_cast<uint8_t>(dst_rv.bits | ResourceValue::BitOpen);
            if (!it->second.kind.empty() && dst_rv.kind != kMixedKind) {
                if (dst_rv.kind.empty()) {
                    dst_rv.kind = it->second.kind;
                } else if (dst_rv.kind != it->second.kind) {
                    dst_rv.kind = kMixedKind.str();
                }
            }
            if (auto dep_it = open_alias_deps.find(slot); dep_it != open_alias_deps.end()) {
                llvm::SmallVector<const Slot*, 2> moved = dep_it->second;
                open_alias_deps.erase(dep_it);
                normalize_dep_list(target, moved);
                if (!moved.empty()) {
                    if (!target_was_open) {
                        open_alias_deps[target] = std::move(moved);
                    } else if (auto t_dep = open_alias_deps.find(target);
                               t_dep != open_alias_deps.end()) {
                        t_dep->second.append(moved.begin(), moved.end());
                        normalize_dep_list(target, t_dep->second);
                    }
                }
            }
            it->second.bits = static_cast<uint8_t>(it->second.bits & ~ResourceValue::BitOpen);
            return true;
        }

        // If `slot` has conditional open-alias coverage and every dependency slot survives,
        // transfer Open ownership to those surviving dependency slots.
        if (auto dep_it = open_alias_deps.find(slot);
            dep_it != open_alias_deps.end() && !dep_it->second.empty()) {
            const llvm::SmallVector<const Slot*, 2> deps = dep_it->second;
            bool all_survive = true;
            for (const Slot* d : deps) {
                if (!d || d == slot || d->is_exchange_result() ||
                    (!slot->is_init_obj() && d->is_init_obj()) ||
                    (skip_var && d->var == skip_var) || !vars.count(d)) {
                    all_survive = false;
                    break;
                }
            }
            if (all_survive) {
                for (const Slot* d : deps) {
                    ResourceValue& dst_rv = vars[d];
                    dst_rv.bits = static_cast<uint8_t>(dst_rv.bits | ResourceValue::BitOpen);
                    if (!it->second.kind.empty() && dst_rv.kind != kMixedKind) {
                        if (dst_rv.kind.empty()) {
                            dst_rv.kind = it->second.kind;
                        } else if (dst_rv.kind != it->second.kind) {
                            dst_rv.kind = kMixedKind.str();
                        }
                    }
                }
                open_alias_deps.erase(slot);
                it->second.bits = static_cast<uint8_t>(it->second.bits & ~ResourceValue::BitOpen);
                return true;
            }
        }
        return false;
    }
};

// Collect all statements inside unevaluated operands (sizeof, decltype, noexcept, alignof, etc.).
class UnevaluatedStmtCollector : public RecursiveASTVisitor<UnevaluatedStmtCollector> {
    llvm::DenseSet<const Stmt*>& unevaluated;
    unsigned depth = 0;

public:
    explicit UnevaluatedStmtCollector(llvm::DenseSet<const Stmt*>& unevaluated)
        : unevaluated(unevaluated) {}

    bool VisitStmt(Stmt* s) {
        if (depth > 0 && s) unevaluated.insert(s);
        return true;
    }

    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* e) {
        ++depth;
        const bool ok = RecursiveASTVisitor::TraverseUnaryExprOrTypeTraitExpr(e);
        --depth;
        return ok;
    }

    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr* e) {
        ++depth;
        const bool ok = RecursiveASTVisitor::TraverseCXXNoexceptExpr(e);
        --depth;
        return ok;
    }

    bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
        if (e && !e->isPotentiallyEvaluated()) {
            ++depth;
            const bool ok = RecursiveASTVisitor::TraverseCXXTypeidExpr(e);
            --depth;
            return ok;
        }
        return RecursiveASTVisitor::TraverseCXXTypeidExpr(e);
    }

    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc tl, bool traverse_qualifier = true) {
        ++depth;
        const bool ok =
            RecursiveASTVisitor::TraverseDecltypeTypeLoc(tl, traverse_qualifier);
        --depth;
        return ok;
    }

    bool TraverseDecltypeType(DecltypeType* t, bool traverse_qualifier = true) {
        ++depth;
        const bool ok = RecursiveASTVisitor::TraverseDecltypeType(t, traverse_qualifier);
        --depth;
        return ok;
    }

    bool TraverseLambdaExpr(LambdaExpr*) {
        // Do not descend into nested lambda bodies when analyzing enclosing function.
        return true;
    }
};

// Check if a DeclContext is global or ::std namespace (ignoring linkage specs and inline namespaces).
bool is_global_or_std_ns(const Decl* d) {
    if (!d || isa<CXXMethodDecl>(d)) return false;
    const DeclContext* dc = d->getDeclContext();
    while (dc && (isa<LinkageSpecDecl>(dc) ||
                  (isa<NamespaceDecl>(dc) && cast<NamespaceDecl>(dc)->isInline()))) {
        dc = dc->getParent();
    }
    if (!dc) return false;
    if (dc->isTranslationUnit()) return true;
    if (const auto* ns = dyn_cast<NamespaceDecl>(dc)) {
        if (ns->getIdentifier() && ns->getName() == "std") {
            const DeclContext* parent = ns->getParent();
            while (parent && (isa<LinkageSpecDecl>(parent) ||
                              (isa<NamespaceDecl>(parent) &&
                               cast<NamespaceDecl>(parent)->isInline()))) {
                parent = parent->getParent();
            }
            return parent && parent->isTranslationUnit();
        }
    }
    return false;
}

llvm::StringRef find_fn_annotation(const FunctionDecl* fn, llvm::StringRef prefix) {
    if (!fn) return {};
    for (const FunctionDecl* redecl : fn->redecls()) {
        const llvm::StringRef val = safecpp_plugin::annotation_with_prefix(redecl, prefix);
        if (!val.empty()) return val;
    }
    if (const FunctionDecl* pattern = fn->getTemplateInstantiationPattern()) {
        for (const FunctionDecl* redecl : pattern->redecls()) {
            const llvm::StringRef val = safecpp_plugin::annotation_with_prefix(redecl, prefix);
            if (!val.empty()) return val;
        }
    }
    return {};
}

llvm::StringRef find_param_annotation(const FunctionDecl* fn,
                                      unsigned param_idx,
                                      llvm::StringRef prefix) {
    if (!fn) return {};
    for (const FunctionDecl* redecl : fn->redecls()) {
        if (param_idx < redecl->getNumParams()) {
            const llvm::StringRef val =
                safecpp_plugin::annotation_with_prefix(redecl->getParamDecl(param_idx), prefix);
            if (!val.empty()) return val;
        }
    }
    if (const FunctionDecl* pattern = fn->getTemplateInstantiationPattern()) {
        for (const FunctionDecl* redecl : pattern->redecls()) {
            if (param_idx < redecl->getNumParams()) {
                const llvm::StringRef val =
                    safecpp_plugin::annotation_with_prefix(redecl->getParamDecl(param_idx), prefix);
                if (!val.empty()) return val;
            }
        }
    }
    return {};
}

bool is_std_move_or_forward(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* fn = call->getDirectCallee();
    if (!fn || !fn->getIdentifier()) return false;
    const llvm::StringRef name = fn->getName();
    if (name != "move" && name != "forward" && name != "forward_like" &&
        name != "move_if_noexcept" && name != "as_const") {
        return false;
    }
    return is_global_or_std_ns(fn);
}

bool is_std_exchange(const CallExpr* call) {
    if (!call || call->getNumArgs() != 2) return false;
    const FunctionDecl* fn = call->getDirectCallee();
    if (!fn || !fn->getIdentifier() || fn->getName() != "exchange") return false;
    return is_global_or_std_ns(fn);
}

bool is_postfix_inc_dec_op(const Expr* expr) {
    if (const auto* un = dyn_cast_or_null<UnaryOperator>(expr)) {
        return un->isPostfix();
    }
    if (const auto* op = dyn_cast_or_null<CXXOperatorCallExpr>(expr)) {
        return (op->getOperator() == OO_PlusPlus || op->getOperator() == OO_MinusMinus) &&
               op->getNumArgs() == 2;
    }
    return false;
}

bool is_std_addressof(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* fn = call->getDirectCallee();
    if (!fn || !fn->getIdentifier()) return false;
    const llvm::StringRef name = fn->getName();
    if (name == "__builtin_addressof") return true;
    return (name == "addressof" || name == "__addressof") && is_global_or_std_ns(fn);
}

bool call_may_persist_bool_alias(const CallExpr* call, const FunctionDecl* callee) {
    if (!call) return false;
    if (is_std_addressof(call)) return true;
    if (callee && is_global_or_std_ns(callee) && callee->getIdentifier()) {
        const llvm::StringRef name = callee->getName();
        if (name == "ref" || name == "tie" || name == "forward_as_tuple") {
            return true;
        }
    }
    const QualType ret_ty = call->getType();
    if (!ret_ty.isNull()) {
        if (ret_ty->isReferenceType() && !ret_ty.getNonReferenceType().isConstQualified()) {
            return true;
        }
        if (ret_ty->isPointerType() && !ret_ty->getPointeeType().isConstQualified()) {
            return true;
        }
    }
    return false;
}

bool is_boolean_converting_cast(const CastExpr* cast_expr) {
    if (!cast_expr) return false;
    switch (cast_expr->getCastKind()) {
        case CK_PointerToBoolean:
        case CK_IntegralToBoolean:
        case CK_FloatingToBoolean:
        case CK_MemberPointerToBoolean:
        case CK_FloatingComplexToBoolean:
        case CK_IntegralComplexToBoolean:
            return true;
        default:
            break;
    }
    const Expr* sub = cast_expr->getSubExpr();
    return cast_expr->getType()->isBooleanType() &&
           (!sub || !sub->getType()->isBooleanType());
}

const Expr* strip_non_cast_wrappers(const Expr* expr) {
    while (expr) {
        expr = expr->IgnoreParens();
        if (const auto* clean = dyn_cast<ExprWithCleanups>(expr)) {
            expr = clean->getSubExpr();
            continue;
        }
        if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(expr)) {
            expr = mat->getSubExpr();
            continue;
        }
        if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(expr)) {
            expr = bind->getSubExpr();
            continue;
        }
        if (const auto* ove = dyn_cast<OpaqueValueExpr>(expr)) {
            if (const Expr* src = ove->getSourceExpr()) {
                expr = src;
                continue;
            }
            break;
        }
        if (const auto* init_list = dyn_cast<InitListExpr>(expr)) {
            const InitListExpr* sem =
                (init_list->isSyntacticForm() && init_list->getSemanticForm())
                    ? init_list->getSemanticForm()
                    : init_list;
            if (!sem->getType().isNull() && !sem->getType()->isRecordType() &&
                !sem->getType()->isArrayType() && sem->getNumInits() == 1) {
                expr = sem->getInit(0);
                continue;
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(expr); call && is_std_move_or_forward(call)) {
            expr = call->getArg(0);
            continue;
        }
        break;
    }
    return expr;
}

const Expr* strip_wrappers(const Expr* expr, bool unwrap_bool_casts = false) {
    while (expr) {
        expr = strip_non_cast_wrappers(expr);
        if (!expr) break;
        if (const auto* imp = dyn_cast<ImplicitCastExpr>(expr)) {
            if (!unwrap_bool_casts && is_boolean_converting_cast(imp)) break;
            expr = imp->getSubExpr();
            continue;
        }
        break;
    }
    return expr;
}

struct IntRepr {
    uint64_t bits = 0;
    bool is_signed = false;
};

// Extract the representable integer bit width and signedness of `ty`, clamped to the bit-field
// width when `field` is a bit-field (in C++, bit-field widths larger than the underlying type
// add padding bits rather than value bits). Returns std::nullopt for non-integer, boolean,
// dependent, or value-dependent bit-field types.
std::optional<IntRepr> get_int_repr(QualType ty,
                                    const ASTContext& context,
                                    const FieldDecl* field = nullptr) {
    if (ty.isNull()) return std::nullopt;
    ty = ty.getNonReferenceType();
    if (ty->isDependentType() || ty->isBooleanType()) {
        return std::nullopt;
    }
    const bool is_signed = ty->isSignedIntegerType();
    const bool is_unsigned = ty->isUnsignedIntegerType();
    if (!is_signed && !is_unsigned) {
        return std::nullopt;
    }
    uint64_t bits = context.getIntWidth(ty);
    if (field && field->isBitField()) {
        if (!field->hasConstantIntegerBitWidth()) return std::nullopt;
        bits = std::min<uint64_t>(bits, field->getBitWidthValue());
    }
    if (bits == 0) return std::nullopt;
    return IntRepr{bits, is_signed};
}

bool is_value_preserving_int_repr(IntRepr src, IntRepr dst) {
    const bool same_sign = (src.is_signed == dst.is_signed);
    const bool widening_unsigned_to_signed =
        !src.is_signed && dst.is_signed && dst.bits > src.bits;
    return (same_sign && dst.bits >= src.bits) || widening_unsigned_to_signed;
}

// Check whether converting an integer value from `(src_ty, src_field)` to `(dst_ty, dst_field)`
// preserves its exact numeric value (no narrowing truncation, bit-field width truncation,
// signed-to-unsigned / same-width unsigned-to-signed reinterpretation, or boolean collapse).
bool is_value_preserving_int_type_conversion(QualType src_ty,
                                             QualType dst_ty,
                                             const ASTContext& context,
                                             const FieldDecl* src_field = nullptr,
                                             const FieldDecl* dst_field = nullptr) {
    const auto src_repr = get_int_repr(src_ty, context, src_field);
    const auto dst_repr = get_int_repr(dst_ty, context, dst_field);
    if (!src_repr || !dst_repr) return false;
    return is_value_preserving_int_repr(*src_repr, *dst_repr);
}

// Check whether a single CastExpr preserves exact integer values.
bool is_value_preserving_int_cast(const CastExpr* cast_expr, const ASTContext& context) {
    if (!cast_expr) return false;
    const CastKind ck = cast_expr->getCastKind();
    if (ck == CK_LValueToRValue || ck == CK_NoOp) {
        return true;
    }
    if (ck != CK_IntegralCast) {
        return false;
    }
    const Expr* sub = cast_expr->getSubExpr();
    if (!sub) return false;
    const FieldDecl* src_field = sub->getSourceBitField();
    return is_value_preserving_int_type_conversion(sub->getType(), cast_expr->getType(), context,
                                                   src_field, nullptr);
}

// Check whether a type conversion from `(src_ty, src_field)` to `(dst_ty, dst_field)` preserves
// validity-guard / handle identity semantics (exact value/sign and bit-field representable range
// for integer/enum handles, non-truncating pointer representation for pointers, or identical
// unqualified type for non-bit-field bool/opaque handles).
bool is_guard_preserving_type_conversion(QualType src_ty,
                                         QualType dst_ty,
                                         const ASTContext& context,
                                         const FieldDecl* src_field = nullptr,
                                         const FieldDecl* dst_field = nullptr) {
    if (src_ty.isNull() || dst_ty.isNull()) return false;
    src_ty = src_ty.getNonReferenceType();
    dst_ty = dst_ty.getNonReferenceType();
    if (dst_field && dst_field->isBitField()) {
        if (dst_ty->isBooleanType()) {
            return src_ty->isBooleanType() && dst_field->hasConstantIntegerBitWidth() &&
                   dst_field->getBitWidthValue() >= 1;
        }
        if (dst_ty->isEnumeralType()) {
            if (!context.hasSameUnqualifiedType(src_ty, dst_ty) ||
                !dst_field->hasConstantIntegerBitWidth()) {
                return false;
            }
            const auto* et = dst_ty->getAs<EnumType>();
            const QualType under = et ? et->getDecl()->getIntegerType() : QualType();
            if (under.isNull() || under->isDependentType()) return false;
            const uint64_t under_bits = context.getIntWidth(under);
            const uint64_t src_bits =
                (src_field && src_field->isBitField() && src_field->hasConstantIntegerBitWidth())
                    ? std::min<uint64_t>(under_bits, src_field->getBitWidthValue())
                    : under_bits;
            return dst_field->getBitWidthValue() >= src_bits;
        }
        return is_value_preserving_int_type_conversion(src_ty, dst_ty, context, src_field,
                                                       dst_field);
    }
    if (context.hasSameUnqualifiedType(src_ty, dst_ty)) {
        return true;
    }
    if (src_ty->isPointerType() && dst_ty->isPointerType()) {
        return context.getTypeSize(dst_ty) == context.getTypeSize(src_ty);
    }
    return is_value_preserving_int_type_conversion(src_ty, dst_ty, context, src_field, nullptr);
}

// Check whether writing a value of `(src_ty, src_field)` into a scalar/pointer/bit-field target
// `(dst_ty, dst_field)` preserves resource handle identity. Non-scalar non-bit-field targets
// (e.g., aggregate/opaque record values) are unaffected and return true.
bool is_guard_preserving_target_write(QualType dst_ty,
                                      const FieldDecl* dst_field,
                                      QualType src_ty,
                                      const FieldDecl* src_field,
                                      const ASTContext& context) {
    if (dst_ty.isNull()) return true;
    dst_ty = dst_ty.getNonReferenceType();
    const bool dst_is_bf = dst_field && dst_field->isBitField();
    if (!dst_ty->isArithmeticType() && !dst_ty->isPointerType() && !dst_is_bf) {
        return true;
    }
    if (src_ty.isNull()) return false;
    return is_guard_preserving_type_conversion(src_ty, dst_ty, context, src_field, dst_field);
}

bool is_guard_preserving_field_write(const FieldDecl* dst_field,
                                     QualType src_ty,
                                     const ASTContext& context,
                                     const FieldDecl* src_field = nullptr) {
    if (!dst_field) return true;
    return is_guard_preserving_target_write(dst_field->getType(), dst_field, src_ty, src_field,
                                            context);
}

// Check whether a single CastExpr preserves validity-guard semantics (sentinel/sign for integer
// handles, nullness for pointer handles). Rejects narrowing/sign-changing integer casts,
// floating-point casts, boolean conversions, dynamic_cast (which may return nullptr for a valid
// non-null pointer), and pointer<->integer conversions.
bool is_guard_preserving_cast(const CastExpr* cast_expr, const ASTContext& context) {
    if (!cast_expr) return false;
    const CastKind ck = cast_expr->getCastKind();
    if (ck == CK_LValueToRValue || ck == CK_NoOp) {
        return true;
    }
    if (ck == CK_IntegralCast) {
        return is_value_preserving_int_cast(cast_expr, context);
    }
    if (ck == CK_BitCast || ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase ||
        ck == CK_BaseToDerived) {
        const Expr* sub = cast_expr->getSubExpr();
        if (!sub) return false;
        const QualType dst_ty = cast_expr->getType().getNonReferenceType();
        const QualType src_ty = sub->getType().getNonReferenceType();
        if (dst_ty.isNull() || src_ty.isNull() || !dst_ty->isPointerType() ||
            !src_ty->isPointerType()) {
            return false;
        }
        return ck != CK_BitCast || context.getTypeSize(dst_ty) == context.getTypeSize(src_ty);
    }
    return false;
}

QualType effective_slot_value_type(const Slot* slot, const CfgState* state) {
    if (!slot) return QualType();
    if (state) {
        if (auto it = state->vars.find(slot);
            it != state->vars.end() && !it->second.origin_type_mixed &&
            !it->second.origin_type.isNull()) {
            return it->second.origin_type;
        }
    }
    return slot->type.getNonReferenceType();
}

struct SwapCallInfo {
    const Expr* arg0 = nullptr;
    const Expr* arg1 = nullptr;
    bool is_iter_swap = false;
};

bool is_std_ns_ctx(const DeclContext* dc) {
    while (dc && (isa<LinkageSpecDecl>(dc) ||
                  (isa<NamespaceDecl>(dc) && cast<NamespaceDecl>(dc)->isInline()))) {
        dc = dc->getParent();
    }
    const auto* ns = dyn_cast_or_null<NamespaceDecl>(dc);
    if (!ns || !ns->getIdentifier() || ns->getName() != "std") return false;
    const DeclContext* parent = ns->getParent();
    while (parent && (isa<LinkageSpecDecl>(parent) ||
                      (isa<NamespaceDecl>(parent) && cast<NamespaceDecl>(parent)->isInline()))) {
        parent = parent->getParent();
    }
    return parent && parent->isTranslationUnit();
}

bool is_std_ranges_ns_ctx(const DeclContext* dc,
                          bool allow_helper_ns = false,
                          llvm::StringRef* helper_ns_out = nullptr) {
    llvm::SmallVector<llvm::StringRef, 4> names;
    while (dc) {
        if (isa<LinkageSpecDecl>(dc)) {
            dc = dc->getParent();
            continue;
        }
        if (const auto* ns = dyn_cast<NamespaceDecl>(dc)) {
            if (!ns->isInline()) {
                if (!ns->getIdentifier()) return false;
                names.push_back(ns->getName());
            }
            dc = ns->getParent();
            continue;
        }
        if (dc->isTranslationUnit()) break;
        return false;
    }
    if (!dc || !dc->isTranslationUnit()) return false;
    if (names.size() == 2 && names[0] == "ranges" && names[1] == "std") {
        if (helper_ns_out) *helper_ns_out = {};
        return true;
    }
    if (allow_helper_ns && names.size() == 3 && names[1] == "ranges" && names[2] == "std") {
        if (helper_ns_out) *helper_ns_out = names[0];
        return true;
    }
    return false;
}

bool has_any_resource_param_annotation(const FunctionDecl* fn, unsigned count) {
    if (!fn) return false;
    const unsigned n = std::min<unsigned>(count, fn->getNumParams());
    for (unsigned p = 0; p < n; ++p) {
        if (!find_param_annotation(fn, p, kReleasePrefix).empty() ||
            !find_param_annotation(fn, p, kEscapePrefix).empty() ||
            !find_param_annotation(fn, p, kAcquirePrefix).empty()) {
            return true;
        }
    }
    return false;
}

bool classify_swap_call(const CallExpr* call, SwapCallInfo& out) {
    if (!call) return false;

    // C++20 customization point objects: std::ranges::swap / std::ranges::iter_swap.
    const Expr* cpo_obj = nullptr;
    const Expr* cpo_a0 = nullptr;
    const Expr* cpo_a1 = nullptr;
    const CXXMethodDecl* cpo_md = nullptr;
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
        op && op->getOperator() == OO_Call && op->getNumArgs() == 3) {
        cpo_obj = op->getArg(0);
        cpo_a0 = op->getArg(1);
        cpo_a1 = op->getArg(2);
        cpo_md = dyn_cast_or_null<CXXMethodDecl>(op->getDirectCallee());
    } else if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call); mcall && mcall->getNumArgs() == 2) {
        cpo_md = mcall->getMethodDecl();
        if (cpo_md && cpo_md->getOverloadedOperator() == OO_Call) {
            cpo_obj = mcall->getImplicitObjectArgument();
            cpo_a0 = mcall->getArg(0);
            cpo_a1 = mcall->getArg(1);
        }
    }
    if (cpo_obj && cpo_a0 && cpo_a1) {
        if (const auto* ref = dyn_cast_or_null<DeclRefExpr>(strip_wrappers(cpo_obj))) {
            if (const auto* vd = dyn_cast<VarDecl>(ref->getDecl());
                vd && vd->getIdentifier() && is_std_ranges_ns_ctx(vd->getDeclContext())) {
                if (vd->getName() == "swap") {
                    out = SwapCallInfo{cpo_a0, cpo_a1, /*is_iter_swap=*/false};
                    return true;
                }
                if (vd->getName() == "iter_swap") {
                    out = SwapCallInfo{cpo_a0, cpo_a1, /*is_iter_swap=*/true};
                    return true;
                }
            }
        }
        if (cpo_md) {
            if (const CXXRecordDecl* rec = cpo_md->getParent()) {
                llvm::StringRef helper_ns;
                if (is_std_ranges_ns_ctx(rec->getDeclContext(), /*allow_helper_ns=*/true,
                                         &helper_ns)) {
                    const llvm::StringRef rname =
                        rec->getIdentifier() ? rec->getName() : llvm::StringRef();
                    if (helper_ns == "__swap" || helper_ns == "__cust_swap" ||
                        helper_ns == "_Swap" || rname == "_Swap") {
                        out = SwapCallInfo{cpo_a0, cpo_a1, /*is_iter_swap=*/false};
                        return true;
                    }
                    if (helper_ns == "__iswap" || helper_ns == "__iter_swap" ||
                        helper_ns == "__cust_iswap" || helper_ns == "_Iter_swap" ||
                        rname == "_IterSwap" || rname == "_Iter_swap") {
                        out = SwapCallInfo{cpo_a0, cpo_a1, /*is_iter_swap=*/true};
                        return true;
                    }
                }
            }
        }
    }

    // Free/non-member std::swap, std::iter_swap, std::ranges::swap (if free), and ADL swap.
    const FunctionDecl* fn = call->getDirectCallee();
    if (!fn || isa<CXXMethodDecl>(fn) || !fn->getIdentifier() || call->getNumArgs() != 2) {
        return false;
    }
    if (has_any_resource_param_annotation(fn, 2)) return false;

    const llvm::StringRef name = fn->getName();
    if (name == "iter_swap") {
        if (is_std_ns_ctx(fn->getDeclContext()) || is_std_ranges_ns_ctx(fn->getDeclContext())) {
            out = SwapCallInfo{call->getArg(0), call->getArg(1), /*is_iter_swap=*/true};
            return true;
        }
        return false;
    }
    if (name == "swap") {
        if (is_std_ns_ctx(fn->getDeclContext()) || is_std_ranges_ns_ctx(fn->getDeclContext())) {
            out = SwapCallInfo{call->getArg(0), call->getArg(1), /*is_iter_swap=*/false};
            return true;
        }
        // ADL / global / friend swap(T&, T&) -> void.
        if (fn->getNumParams() == 2 && fn->getReturnType()->isVoidType()) {
            const QualType t0 = fn->getParamDecl(0)->getType();
            const QualType t1 = fn->getParamDecl(1)->getType();
            if (t0->isLValueReferenceType() && !t0.getNonReferenceType().isConstQualified() &&
                t1->isLValueReferenceType() && !t1.getNonReferenceType().isConstQualified() &&
                t0.getNonReferenceType().getCanonicalType().getUnqualifiedType() ==
                    t1.getNonReferenceType().getCanonicalType().getUnqualifiedType()) {
                out = SwapCallInfo{call->getArg(0), call->getArg(1), /*is_iter_swap=*/false};
                return true;
            }
        }
    }
    return false;
}

struct AggregateInitInfo {
    const Expr* expr = nullptr;
    llvm::ArrayRef<Expr*> inits;
    QualType type;
    const FieldDecl* union_field = nullptr;
    const Expr* array_filler = nullptr;
};

bool get_aggregate_init_info(const Expr* expr, AggregateInitInfo& out) {
    if (const auto* init_list = dyn_cast_or_null<InitListExpr>(expr)) {
        const InitListExpr* sem =
            (init_list->isSyntacticForm() && init_list->getSemanticForm())
                ? init_list->getSemanticForm()
                : init_list;
        out.expr = sem;
        out.inits = sem->inits();
        out.type = sem->getType();
        out.union_field = sem->getInitializedFieldInUnion();
        out.array_filler = sem->getArrayFiller();
        return true;
    }
    if (const auto* paren_init = dyn_cast_or_null<CXXParenListInitExpr>(expr)) {
        out.expr = paren_init;
        out.inits = paren_init->getInitExprs();
        out.type = paren_init->getType();
        out.union_field = paren_init->getInitializedFieldInUnion();
        out.array_filler = paren_init->getArrayFiller();
        return true;
    }
    return false;
}

const FieldDecl* resolve_union_init_field(const RecordDecl* rd, const AggregateInitInfo& agg) {
    if (!rd || !rd->isUnion()) return nullptr;
    if (agg.union_field) return agg.union_field;
    if (isa_and_nonnull<CXXParenListInitExpr>(agg.expr) && !agg.inits.empty()) {
        for (const FieldDecl* f : rd->fields()) {
            if (!f->isUnnamedBitField()) return f;
        }
    }
    return nullptr;
}

// Return the named non-base FieldDecl initialized by `agg.inits[idx]`, or nullptr for base
// subobjects, arrays, or out-of-range indices.
const FieldDecl* resolve_agg_init_elem_field(const AggregateInitInfo& agg, unsigned idx) {
    if (idx >= agg.inits.size() || agg.type.isNull()) return nullptr;
    const RecordDecl* rd = agg.type->getAsRecordDecl();
    if (!rd) return nullptr;
    if (rd->isUnion()) {
        return (idx == 0) ? resolve_union_init_field(rd, agg) : nullptr;
    }
    unsigned num_bases = 0;
    if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
        num_bases = cxx->getNumBases();
    }
    if (idx < num_bases) return nullptr;
    const unsigned target_ord = idx - num_bases;
    unsigned cur_ord = 0;
    for (const FieldDecl* field : rd->fields()) {
        if (field->isUnnamedBitField()) continue;
        if (cur_ord == target_ord) return field;
        ++cur_ord;
    }
    return nullptr;
}

struct DmiParentInfo {
    const Expr* agg_init = nullptr;
    unsigned elem_idx = 0;
    const FieldDecl* field = nullptr;
};

bool extract_this_field_path(const Expr* expr, llvm::SmallVectorImpl<FieldStep>& out);
bool eval_const_bool_cond(const Expr* cond,
                          const ASTContext& context,
                          bool& result,
                          unsigned depth = 0);
const Expr* resolve_const_conditional_branch(const Expr* expr, const ASTContext& context);

bool is_raii_class(const CXXRecordDecl* record) {
    if (!record || !record->hasDefinition()) return false;
    return !record->hasTrivialDestructor();
}

bool is_trackable_aggregate_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType();
    if (!qt->isRecordType()) return false;
    if (const CXXRecordDecl* rec = qt->getAsCXXRecordDecl()) {
        if (is_raii_class(rec) || rec->isLambda()) return false;
    }
    return true;
}

bool is_in_current_fn(const VarDecl* var, const FunctionDecl* current_fn) {
    if (!var || !var->hasLocalStorage()) return false;
    // Must belong to current_fn (not captured from an enclosing function).
    const DeclContext* dc = var->getDeclContext();
    while (dc && dc != current_fn) {
        if (isa<FunctionDecl>(dc)) return false;
        dc = dc->getParent();
    }
    return dc == current_fn;
}

bool expr_extends_temp_for(const Expr* expr, const VarDecl* var) {
    while (expr) {
        expr = expr->IgnoreParens();
        if (const auto* clean = dyn_cast<ExprWithCleanups>(expr)) {
            expr = clean->getSubExpr();
            continue;
        }
        if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(expr)) {
            return mat->getExtendingDecl() == var;
        }
        if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(expr)) {
            expr = bind->getSubExpr();
            continue;
        }
        if (const auto* ove = dyn_cast<OpaqueValueExpr>(expr)) {
            if (const Expr* src = ove->getSourceExpr()) {
                expr = src;
                continue;
            }
            break;
        }
        if (const auto* cast_expr = dyn_cast<CastExpr>(expr)) {
            expr = cast_expr->getSubExpr();
            continue;
        }
        if (const auto* init_list = dyn_cast<InitListExpr>(expr)) {
            const InitListExpr* sem =
                (init_list->isSyntacticForm() && init_list->getSemanticForm())
                    ? init_list->getSemanticForm()
                    : init_list;
            if (!sem->getType().isNull() && !sem->getType()->isRecordType() &&
                !sem->getType()->isArrayType() && sem->getNumInits() == 1) {
                expr = sem->getInit(0);
                continue;
            }
            return false;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
            expr = mem->getBase();
            continue;
        }
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr)) {
            expr = sub->getBase();
            continue;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr);
            bin && bin->getOpcode() == BO_Comma) {
            expr = bin->getRHS();
            continue;
        }
        if (var) {
            if (const Expr* sel = resolve_const_conditional_branch(expr, var->getASTContext())) {
                expr = sel;
                continue;
            }
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            return expr_extends_temp_for(cond->getTrueExpr(), var) ||
                   expr_extends_temp_for(cond->getFalseExpr(), var);
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            return expr_extends_temp_for(bcond->getCommon(), var) ||
                   expr_extends_temp_for(bcond->getFalseExpr(), var);
        }
        break;
    }
    return false;
}

bool is_temp_owning_local_ref(const VarDecl* var, const FunctionDecl* current_fn) {
    if (!var || isa<ParmVarDecl>(var) || !var->getType()->isReferenceType()) return false;
    if (!is_in_current_fn(var, current_fn) || !var->hasInit()) return false;
    return expr_extends_temp_for(var->getInit(), var);
}

bool is_local_tracked_var(const VarDecl* var, const FunctionDecl* current_fn) {
    if (!var || !is_in_current_fn(var, current_fn)) return false;
    if (!var->getType()->isReferenceType()) return true;
    return is_temp_owning_local_ref(var, current_fn);
}

bool is_local_ref_var(const VarDecl* var, const FunctionDecl* current_fn) {
    if (!var || isa<ParmVarDecl>(var) || !var->getType()->isReferenceType()) return false;
    if (!is_in_current_fn(var, current_fn)) return false;
    return !is_temp_owning_local_ref(var, current_fn);
}

const Slot* resolve_local_ref_slot(const Expr* expr,
                                   const FunctionDecl* fn,
                                   SlotPool& slots,
                                   llvm::SmallPtrSetImpl<const VarDecl*>& visited) {
    while (expr) {
        expr = expr->IgnoreParens();
        if (const auto* clean = dyn_cast<ExprWithCleanups>(expr)) {
            expr = clean->getSubExpr();
            continue;
        }
        if (const auto* ove = dyn_cast<OpaqueValueExpr>(expr)) {
            if (const Expr* src = ove->getSourceExpr()) {
                expr = src;
                continue;
            }
            break;
        }
        if (const auto* cast_expr = dyn_cast<CastExpr>(expr);
            cast_expr && cast_expr->isGLValue() &&
            (cast_expr->getCastKind() == CK_NoOp ||
             cast_expr->getCastKind() == CK_DerivedToBase ||
             cast_expr->getCastKind() == CK_UncheckedDerivedToBase)) {
            expr = cast_expr->getSubExpr();
            continue;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr); call && is_std_move_or_forward(call)) {
            expr = call->getArg(0);
            continue;
        }
        break;
    }
    if (!expr) return nullptr;

    if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
        if (const auto* bd = dyn_cast<BindingDecl>(ref->getDecl())) {
            if (const Expr* binding = bd->getBinding()) {
                return resolve_local_ref_slot(binding, fn, slots, visited);
            }
            return nullptr;
        }
        const auto* vd = dyn_cast<VarDecl>(ref->getDecl());
        if (!vd) return nullptr;
        if (is_local_tracked_var(vd, fn)) return slots.get_root(vd);
        if (is_local_ref_var(vd, fn) && vd->hasInit() && visited.insert(vd).second) {
            return resolve_local_ref_slot(vd->getInit(), fn, slots, visited);
        }
        return nullptr;
    }
    if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
        if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
            if (const Slot* base = resolve_local_ref_slot(mem->getBase(), fn, slots, visited)) {
                if (is_trackable_aggregate_type(base->type)) {
                    return slots.get_field(base, field);
                }
            }
        }
        return nullptr;
    }
    if (const auto* call = dyn_cast<CallExpr>(expr); call && call->getNumArgs() == 1) {
        if (const FunctionDecl* callee = call->getDirectCallee();
            callee && is_global_or_std_ns(callee) && callee->getIdentifier() &&
            callee->getName() == "get") {
            if (const auto* targs = callee->getTemplateSpecializationArgs();
                targs && targs->size() >= 1 &&
                targs->get(0).getKind() == TemplateArgument::Integral) {
                const llvm::APSInt idx = targs->get(0).getAsIntegral();
                if (const Slot* base =
                        resolve_local_ref_slot(call->getArg(0), fn, slots, visited)) {
                    if (is_trackable_aggregate_type(base->type)) {
                        if (const CXXRecordDecl* rec = base->type->getAsCXXRecordDecl();
                            rec && is_global_or_std_ns(rec) && rec->getIdentifier() &&
                            rec->getName() == "pair") {
                            unsigned fi = 0;
                            for (const FieldDecl* field : rec->fields()) {
                                if (field->isUnnamedBitField()) continue;
                                if (idx == fi) return slots.get_field(base, field);
                                ++fi;
                            }
                        }
                    }
                }
            }
        }
    }
    if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
        if (bin->getOpcode() == BO_Assign) {
            return resolve_local_ref_slot(bin->getLHS(), fn, slots, visited);
        }
        if (bin->getOpcode() == BO_Comma) {
            return resolve_local_ref_slot(bin->getRHS(), fn, slots, visited);
        }
        return nullptr;
    }
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
        op && op->getOperator() == OO_Equal && op->isGLValue() && op->getNumArgs() >= 1) {
        return resolve_local_ref_slot(op->getArg(0), fn, slots, visited);
    }
    if (fn) {
        if (const Expr* sel = resolve_const_conditional_branch(expr, fn->getASTContext())) {
            return resolve_local_ref_slot(sel, fn, slots, visited);
        }
    }
    if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
        llvm::SmallPtrSet<const VarDecl*, 4> visited_true(visited.begin(), visited.end());
        llvm::SmallPtrSet<const VarDecl*, 4> visited_false(visited.begin(), visited.end());
        const Slot* t = resolve_local_ref_slot(cond->getTrueExpr(), fn, slots, visited_true);
        if (!t) return nullptr;
        const Slot* f = resolve_local_ref_slot(cond->getFalseExpr(), fn, slots, visited_false);
        return (t == f) ? t : nullptr;
    }
    if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
        llvm::SmallPtrSet<const VarDecl*, 4> visited_true(visited.begin(), visited.end());
        llvm::SmallPtrSet<const VarDecl*, 4> visited_false(visited.begin(), visited.end());
        const Slot* t = resolve_local_ref_slot(bcond->getCommon(), fn, slots, visited_true);
        if (!t) return nullptr;
        const Slot* f = resolve_local_ref_slot(bcond->getFalseExpr(), fn, slots, visited_false);
        return (t == f) ? t : nullptr;
    }
    return nullptr;
}

const Slot* extract_direct_slot(const Expr* expr,
                                const FunctionDecl* fn,
                                SlotPool& slots,
                                const Slot* dmi_this_slot = nullptr,
                                const CfgState* state = nullptr);

const Slot* extract_direct_slot_no_casts(const Expr* expr,
                                         const FunctionDecl* fn,
                                         SlotPool& slots,
                                         const Slot* dmi_this_slot = nullptr,
                                         const CfgState* state = nullptr) {
    if (!expr) return nullptr;
    if (dmi_this_slot) {
        if (isa<CXXThisExpr>(expr)) return dmi_this_slot;
        llvm::SmallVector<FieldStep, 4> this_path;
        if (extract_this_field_path(expr, this_path) && !this_path.empty()) {
            return slots.get_subpath(dmi_this_slot, this_path);
        }
    }
    if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
        if (const auto* bd = dyn_cast<BindingDecl>(ref->getDecl())) {
            if (const Expr* binding = bd->getBinding()) {
                llvm::SmallPtrSet<const VarDecl*, 4> visited;
                return resolve_local_ref_slot(binding, fn, slots, visited);
            }
            return nullptr;
        }
        if (const auto* vd = dyn_cast<VarDecl>(ref->getDecl())) {
            if (is_local_tracked_var(vd, fn)) return slots.get_root(vd);
            if (is_local_ref_var(vd, fn) && vd->hasInit()) {
                llvm::SmallPtrSet<const VarDecl*, 4> visited;
                visited.insert(vd);
                return resolve_local_ref_slot(vd->getInit(), fn, slots, visited);
            }
        }
        return nullptr;
    }
    if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
        if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
            if (const Slot* base =
                    extract_direct_slot(mem->getBase(), fn, slots, dmi_this_slot, state)) {
                if (is_trackable_aggregate_type(base->type)) {
                    return slots.get_field(base, field);
                }
            }
        }
    }
    return nullptr;
}

QualType effective_expr_value_type(const Expr* expr,
                                   const ASTContext& context,
                                   const FunctionDecl* fn,
                                   SlotPool* slots,
                                   const CfgState* state,
                                   const Slot* dmi_this_slot,
                                   unsigned depth = 0,
                                   const FieldDecl** out_field = nullptr) {
    if (out_field) *out_field = nullptr;
    if (!expr || depth > 8) return QualType();
    expr = strip_non_cast_wrappers(expr);
    if (!expr) return QualType();
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(expr)) {
        return effective_expr_value_type(die->getExpr(), context, fn, slots, state, dmi_this_slot,
                                         depth + 1, out_field);
    }
    if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(expr)) {
        return effective_expr_value_type(dae->getExpr(), context, fn, slots, state, dmi_this_slot,
                                         depth + 1, out_field);
    }
    if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
        if (bin->getOpcode() == BO_Comma) {
            return effective_expr_value_type(bin->getRHS(), context, fn, slots, state,
                                             dmi_this_slot, depth + 1, out_field);
        }
        if (bin->getOpcode() == BO_Assign) {
            return effective_expr_value_type(bin->getLHS(), context, fn, slots, state,
                                             dmi_this_slot, depth + 1, out_field);
        }
    }
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
        op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
        return effective_expr_value_type(op->getArg(0), context, fn, slots, state, dmi_this_slot,
                                         depth + 1, out_field);
    }
    if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
        return effective_expr_value_type(sel, context, fn, slots, state, dmi_this_slot, depth + 1,
                                         out_field);
    }
    if (slots && state) {
        if ((isa<CallExpr>(expr) && is_std_exchange(cast<CallExpr>(expr))) ||
            is_postfix_inc_dec_op(expr)) {
            if (const Slot* ex_slot = slots->find_exchange_slot(expr)) {
                auto it = state->vars.find(ex_slot);
                const bool has_origin =
                    it != state->vars.end() && !it->second.origin_type_mixed &&
                    !it->second.origin_type.isNull();
                const QualType eff = effective_slot_value_type(ex_slot, state);
                if (!eff.isNull()) {
                    if (out_field && !has_origin) *out_field = ex_slot->terminal_field();
                    return eff;
                }
            }
        }
        if (fn) {
            if (const Slot* s =
                    extract_direct_slot_no_casts(expr, fn, *slots, dmi_this_slot, state)) {
                auto it = state->vars.find(s);
                const bool has_origin =
                    it != state->vars.end() && !it->second.origin_type_mixed &&
                    !it->second.origin_type.isNull();
                const QualType eff = effective_slot_value_type(s, state);
                if (!eff.isNull()) {
                    if (out_field && !has_origin) *out_field = s->terminal_field();
                    return eff;
                }
            }
        }
    }
    if (out_field) *out_field = expr->getSourceBitField();
    return expr->getType().getNonReferenceType();
}

// Unwrap non-cast wrappers and cast chains (implicit and optionally explicit) that preserve
// resource handle identity (exact numeric value for integers, non-truncating non-dynamic pointer
// value for pointers, glvalue derived-to-base subobject access, or constructor conversion wrappers).
// For integer cast chains `T_0 -> T_1 -> ... -> T_k`, every intermediate destination type `T_i`
// must losslessly represent all values of `base_ty` (accepting widening and lossless round-trips
// such as `int -> long -> int`, while rejecting narrowing, sign-changing, boolean, floating-point,
// dynamic_cast, or pointer<->integer conversions). Returns nullptr if any cast loses identity.
const Expr* unwrap_identity_preserving_casts(const Expr* expr,
                                             const ASTContext& context,
                                             bool unwrap_explicit = true,
                                             const FunctionDecl* fn = nullptr,
                                             SlotPool* slots = nullptr,
                                             const CfgState* state = nullptr,
                                             const Slot* dmi_this_slot = nullptr) {
    if (!expr) return nullptr;
    llvm::SmallVector<const CastExpr*, 8> casts;
    const Expr* cur = expr;
    unsigned depth = 0;
    while (cur && depth++ < 32) {
        cur = strip_non_cast_wrappers(cur);
        if (!cur) return nullptr;
        if (const auto* cast_expr = dyn_cast<CastExpr>(cur)) {
            if (!unwrap_explicit && isa<ExplicitCastExpr>(cast_expr)) {
                break;
            }
            casts.push_back(cast_expr);
            cur = cast_expr->getSubExpr();
            continue;
        }
        break;
    }
    if (!cur) return nullptr;
    if (casts.empty()) return cur;

    const FieldDecl* cur_val_field = nullptr;
    QualType cur_val_ty = effective_expr_value_type(cur, context, fn, slots, state, dmi_this_slot,
                                                    0, &cur_val_field);

    for (auto it = casts.rbegin(); it != casts.rend(); ++it) {
        const CastExpr* cast_expr = *it;
        const CastKind ck = cast_expr->getCastKind();
        if (cast_expr->getType().isNull() || cast_expr->getType()->isVoidType()) {
            return nullptr;
        }
        if (ck == CK_LValueToRValue || ck == CK_NoOp) {
            continue;
        }
        if (ck == CK_ConstructorConversion) {
            const Expr* sub = strip_non_cast_wrappers(cast_expr->getSubExpr());
            if (!isa_and_nonnull<CXXConstructExpr>(sub)) {
                return nullptr;
            }
            cur_val_ty = cast_expr->getType().getNonReferenceType();
            cur_val_field = nullptr;
            continue;
        }
        if (ck == CK_IntegralCast) {
            const QualType dst_ty = cast_expr->getType().getNonReferenceType();
            if (!is_value_preserving_int_type_conversion(cur_val_ty, dst_ty, context, cur_val_field,
                                                         nullptr)) {
                return nullptr;
            }
            continue;
        }
        if (ck == CK_BitCast || ck == CK_LValueBitCast || ck == CK_DerivedToBase ||
            ck == CK_UncheckedDerivedToBase || ck == CK_BaseToDerived) {
            const Expr* sub = cast_expr->getSubExpr();
            if (!sub) return nullptr;
            const QualType dst_ty = cast_expr->getType().getNonReferenceType();
            const QualType src_ty = sub->getType().getNonReferenceType();
            if (dst_ty.isNull() || src_ty.isNull()) return nullptr;
            if ((ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase ||
                 ck == CK_BaseToDerived) &&
                cast_expr->isGLValue()) {
                cur_val_ty = dst_ty;
                cur_val_field = nullptr;
                continue;
            }
            if (!dst_ty->isPointerType() || !src_ty->isPointerType()) {
                return nullptr;
            }
            if ((ck == CK_BitCast || ck == CK_LValueBitCast) &&
                context.getTypeSize(dst_ty) != context.getTypeSize(src_ty)) {
                return nullptr;
            }
            cur_val_ty = dst_ty;
            cur_val_field = nullptr;
            continue;
        }
        return nullptr;
    }
    return cur;
}

bool is_guard_preserving_lhs_write(const Expr* lhs,
                                   QualType src_ty,
                                   const ASTContext& context,
                                   const FieldDecl* src_field = nullptr,
                                   unsigned depth = 0) {
    if (!lhs || depth > 8) return true;
    const Expr* stripped = strip_wrappers(lhs);
    if (!stripped) return true;
    if (const Expr* sel = resolve_const_conditional_branch(stripped, context)) {
        return is_guard_preserving_lhs_write(sel, src_ty, context, src_field, depth + 1);
    }
    if (const auto* cond = dyn_cast<ConditionalOperator>(stripped)) {
        return is_guard_preserving_lhs_write(cond->getTrueExpr(), src_ty, context, src_field,
                                             depth + 1) &&
               is_guard_preserving_lhs_write(cond->getFalseExpr(), src_ty, context, src_field,
                                             depth + 1);
    }
    if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(stripped)) {
        return is_guard_preserving_lhs_write(bcond->getCommon(), src_ty, context, src_field,
                                             depth + 1) &&
               is_guard_preserving_lhs_write(bcond->getFalseExpr(), src_ty, context, src_field,
                                             depth + 1);
    }
    const FieldDecl* dst_field = stripped->getSourceBitField();
    if (!dst_field && stripped->refersToBitField()) {
        return false;
    }
    return is_guard_preserving_target_write(stripped->getType(), dst_field, src_ty, src_field,
                                            context);
}

bool is_expr_guard_preserving_for_target(const Expr* expr,
                                         QualType dst_ty,
                                         const FieldDecl* dst_field,
                                         const ASTContext& context,
                                         const FunctionDecl* fn = nullptr,
                                         SlotPool* slots = nullptr,
                                         const CfgState* state = nullptr,
                                         const Slot* dmi_this_slot = nullptr) {
    if (dst_ty.isNull()) return true;
    dst_ty = dst_ty.getNonReferenceType();
    const bool dst_is_bf = dst_field && dst_field->isBitField();
    if (!dst_ty->isArithmeticType() && !dst_ty->isPointerType() && !dst_is_bf) {
        return true;
    }
    if (!expr) return false;
    const Expr* unwrapped = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true,
                                                             fn, slots, state, dmi_this_slot);
    if (!unwrapped) return false;
    const FieldDecl* src_field = nullptr;
    const QualType src_ty = effective_expr_value_type(unwrapped, context, fn, slots, state,
                                                      dmi_this_slot, 0, &src_field);
    return is_guard_preserving_target_write(dst_ty, dst_field, src_ty, src_field, context);
}

bool is_expr_guard_preserving_for_field(const Expr* expr,
                                        const FieldDecl* dst_field,
                                        const ASTContext& context,
                                        const FunctionDecl* fn = nullptr,
                                        SlotPool* slots = nullptr,
                                        const CfgState* state = nullptr,
                                        const Slot* dmi_this_slot = nullptr) {
    if (!dst_field) return true;
    return is_expr_guard_preserving_for_target(expr, dst_field->getType(), dst_field, context, fn,
                                               slots, state, dmi_this_slot);
}

bool is_expr_guard_preserving_for_lhs(const Expr* expr,
                                      const Expr* lhs,
                                      const ASTContext& context,
                                      const FunctionDecl* fn = nullptr,
                                      SlotPool* slots = nullptr,
                                      const CfgState* state = nullptr,
                                      const Slot* dmi_this_slot = nullptr) {
    if (!lhs) return true;
    const Expr* stripped_lhs = strip_wrappers(lhs);
    if (!stripped_lhs) return true;
    const QualType lhs_ty = stripped_lhs->getType().getNonReferenceType();
    if (!lhs_ty.isNull() && !lhs_ty->isArithmeticType() && !lhs_ty->isPointerType() &&
        !stripped_lhs->refersToBitField()) {
        return true;
    }
    if (!expr) return false;
    const Expr* unwrapped = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true,
                                                             fn, slots, state, dmi_this_slot);
    if (!unwrapped) return false;
    const FieldDecl* src_field = nullptr;
    const QualType src_ty = effective_expr_value_type(unwrapped, context, fn, slots, state,
                                                      dmi_this_slot, 0, &src_field);
    return is_guard_preserving_lhs_write(lhs, src_ty, context, src_field);
}

// Resolve a pure (side-effect-free) local variable, structured binding, or tracked non-RAII
// aggregate member chain (e.g. `fd`, `h.fd`, `p.first`, `o.inner.fd`, or local reference
// thereto) to its Slot. When `dmi_this_slot` is non-null, also resolves `this` / `this->field`
// chains relative to the aggregate/constructor object being initialized.
// Only unwraps implicit casts that preserve resource handle identity.
const Slot* extract_direct_slot(const Expr* expr,
                                const FunctionDecl* fn,
                                SlotPool& slots,
                                const Slot* dmi_this_slot,
                                const CfgState* state) {
    if (!expr) return nullptr;
    if (fn) {
        expr = unwrap_identity_preserving_casts(expr, fn->getASTContext(),
                                                /*unwrap_explicit=*/false, fn, &slots, state,
                                                dmi_this_slot);
    } else {
        expr = strip_non_cast_wrappers(expr);
    }
    if (!expr) return nullptr;
    return extract_direct_slot_no_casts(expr, fn, slots, dmi_this_slot, state);
}

struct LambdaCaptureSummary {
    // Tracked local slots (variables or nested aggregate fields) in the enclosing function
    // captured by reference that the lambda body may release or escape.
    llvm::SmallVector<const Slot*, 4> ref_releasing_slots;
    // Tracked local slots in the enclosing function captured by reference
    // that the lambda body directly returns (e.g., `[&fd] { return fd; }`, `[&p] { return p.a; }`).
    llvm::SmallVector<const Slot*, 4> ref_returned_slots;
    // Tracked local slots directly returned as the return expression value (not wrapped
    // inside an aggregate literal).
    llvm::SmallVector<const Slot*, 4> direct_returned_slots;
    // True if any return statement in the lambda body may return a value that is NOT
    // directly one of the tracked by-reference captured slots (e.g., `-1`, `nullptr`,
    // or an aggregate literal).
    bool has_non_direct_return = false;
    // Per-specialization summaries for generic lambdas (`operator()<...>`).
    llvm::DenseMap<const FunctionDecl*, std::unique_ptr<LambdaCaptureSummary>> spec_summaries;
};

const LambdaCaptureSummary* lookup_lambda_summary_in_map(
    QualType qt,
    const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& summaries) {
    if (qt.isNull()) return nullptr;
    qt = qt.getNonReferenceType();
    if (qt->isPointerType()) qt = qt->getPointeeType();
    const CXXRecordDecl* rec = qt->getAsCXXRecordDecl();
    if (!rec || !rec->isLambda()) return nullptr;
    auto it = summaries.find(rec);
    return (it != summaries.end()) ? &it->second : nullptr;
}

const LambdaCaptureSummary* lookup_lambda_call_summary_in_map(
    const CallExpr* call,
    const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& summaries) {
    if (!call) return nullptr;
    const LambdaCaptureSummary* cls_sum = nullptr;
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
        op && op->getOperator() == OO_Call && op->getNumArgs() >= 1) {
        cls_sum = lookup_lambda_summary_in_map(op->getArg(0)->getType(), summaries);
    } else if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
        if (const CXXMethodDecl* md = mcall->getMethodDecl();
            md && md->getOverloadedOperator() == OO_Call) {
            if (const Expr* obj = mcall->getImplicitObjectArgument()) {
                cls_sum = lookup_lambda_summary_in_map(obj->getType(), summaries);
            }
        }
    }
    if (!cls_sum) return nullptr;
    if (const FunctionDecl* callee = call->getDirectCallee()) {
        if (const FunctionDecl* canonical = callee->getCanonicalDecl()) {
            if (auto it = cls_sum->spec_summaries.find(canonical);
                it != cls_sum->spec_summaries.end() && it->second) {
                return it->second.get();
            }
        }
    }
    return cls_sum;
}

void collect_lambda_releases_in_record_in_map(
    const CXXRecordDecl* rec,
    const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& summaries,
    llvm::SmallVectorImpl<const Slot*>& out,
    unsigned depth = 0) {
    if (!rec || !rec->hasDefinition() || depth > 4) return;
    if (rec->isLambda()) {
        if (auto it = summaries.find(rec); it != summaries.end()) {
            for (const Slot* s : it->second.ref_releasing_slots) {
                if (std::find(out.begin(), out.end(), s) == out.end()) {
                    out.push_back(s);
                }
            }
        }
        return;
    }
    for (const FieldDecl* field : rec->fields()) {
        if (!field) continue;
        QualType ft = field->getType().getNonReferenceType();
        if (ft->isPointerType()) ft = ft->getPointeeType();
        if (const CXXRecordDecl* frec = ft->getAsCXXRecordDecl()) {
            collect_lambda_releases_in_record_in_map(frec, summaries, out, depth + 1);
        }
    }
    for (const CXXBaseSpecifier& base : rec->bases()) {
        if (const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl()) {
            collect_lambda_releases_in_record_in_map(brec, summaries, out, depth + 1);
        }
    }
}

bool type_has_known_lambda_summary_in_map(
    QualType qt,
    const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& summaries,
    unsigned depth = 0) {
    if (qt.isNull() || depth > 4) return false;
    qt = qt.getNonReferenceType();
    if (qt->isPointerType()) qt = qt->getPointeeType();
    const CXXRecordDecl* rec = qt->getAsCXXRecordDecl();
    if (!rec || !rec->hasDefinition()) return false;
    if (rec->isLambda()) {
        auto it = summaries.find(rec);
        return it != summaries.end() &&
               (!it->second.ref_releasing_slots.empty() || !it->second.ref_returned_slots.empty());
    }
    for (const FieldDecl* field : rec->fields()) {
        if (field && type_has_known_lambda_summary_in_map(field->getType(), summaries, depth + 1)) {
            return true;
        }
    }
    for (const CXXBaseSpecifier& base : rec->bases()) {
        if (type_has_known_lambda_summary_in_map(base.getType(), summaries, depth + 1)) {
            return true;
        }
    }
    return false;
}

bool is_fieldwise_identity_copy_or_move_ctor(
    const CXXConstructorDecl* decl,
    llvm::SmallPtrSetImpl<const CXXRecordDecl*>* visited = nullptr);

// Resolve the Slot whose handle/value is produced by `expr` after its side effects
// have been evaluated. Unwraps side-effecting expressions (`BO_Assign`, `OO_Equal`,
// `BO_Comma`), non-void explicit casts, `ConditionalOperator` / `BinaryConditionalOperator`
// (resolving only the selected branch for compile-time constant conditions, or when both
// branches resolve to the same or must-aliased slot), non-RAII copy/move constructors,
// direct-returning tracked lambda calls, and non-arrow `MemberExpr` chains over tracked
// non-RAII local aggregates.
const Slot* extract_result_slot(
    const Expr* expr,
    const FunctionDecl* fn,
    SlotPool& slots,
    const CfgState* state = nullptr,
    const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>* lambda_summaries = nullptr,
    const Slot* dmi_this_slot = nullptr) {
    if (!expr) return nullptr;
    if (fn) {
        expr = unwrap_identity_preserving_casts(expr, fn->getASTContext(),
                                                /*unwrap_explicit=*/true, fn, &slots, state,
                                                dmi_this_slot);
    } else {
        expr = strip_non_cast_wrappers(expr);
    }
    if (!expr) return nullptr;
    if (const Slot* s = extract_direct_slot_no_casts(expr, fn, slots, dmi_this_slot, state)) {
        return s;
    }
    if (const auto* call = dyn_cast<CallExpr>(expr); call && is_std_exchange(call)) {
        return slots.find_exchange_slot(call);
    }
    if (is_postfix_inc_dec_op(expr)) {
        return slots.find_exchange_slot(expr);
    }
    if (const auto* un = dyn_cast<UnaryOperator>(expr);
        un && un->isPrefix() && un->isIncrementDecrementOp()) {
        return extract_result_slot(un->getSubExpr(), fn, slots, state, lambda_summaries,
                                   dmi_this_slot);
    }
    if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
        if (bin->getOpcode() == BO_Assign || bin->isCompoundAssignmentOp()) {
            return extract_result_slot(bin->getLHS(), fn, slots, state, lambda_summaries,
                                       dmi_this_slot);
        }
        if (bin->getOpcode() == BO_Comma) {
            return extract_result_slot(bin->getRHS(), fn, slots, state, lambda_summaries,
                                       dmi_this_slot);
        }
        return nullptr;
    }
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
        op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
        return extract_result_slot(op->getArg(0), fn, slots, state,
                                   op->getArg(0)->isLValue() ? lambda_summaries : nullptr,
                                   dmi_this_slot);
    }
    if (lambda_summaries) {
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const LambdaCaptureSummary* sum =
                    lookup_lambda_call_summary_in_map(call, *lambda_summaries);
                sum && !sum->has_non_direct_return && !sum->direct_returned_slots.empty()) {
                const Slot* common = sum->direct_returned_slots[0];
                bool all_same = true;
                for (size_t i = 1; i < sum->direct_returned_slots.size(); ++i) {
                    const Slot* s = sum->direct_returned_slots[i];
                    if (s != common && !(state && state->are_aliased(s, common))) {
                        all_same = false;
                        break;
                    }
                }
                if (all_same) {
                    if (state) {
                        for (const Slot* s : sum->direct_returned_slots) {
                            if (state->get_slot(s).may_be_open()) {
                                common = s;
                                break;
                            }
                        }
                    }
                    return common;
                }
            }
        }
    }
    if (fn) {
        if (const Expr* sel = resolve_const_conditional_branch(expr, fn->getASTContext())) {
            return extract_result_slot(sel, fn, slots, state, lambda_summaries, dmi_this_slot);
        }
    }
    if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
        const Slot* t = extract_result_slot(cond->getTrueExpr(), fn, slots, state,
                                            lambda_summaries, dmi_this_slot);
        if (!t) return nullptr;
        const Slot* f = extract_result_slot(cond->getFalseExpr(), fn, slots, state,
                                            lambda_summaries, dmi_this_slot);
        if (!f) return nullptr;
        if (t == f || (state && state->are_aliased(t, f))) return t;
        return nullptr;
    }
    if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
        const Slot* t = extract_result_slot(bcond->getCommon(), fn, slots, state,
                                            lambda_summaries, dmi_this_slot);
        if (!t) return nullptr;
        const Slot* f = extract_result_slot(bcond->getFalseExpr(), fn, slots, state,
                                            lambda_summaries, dmi_this_slot);
        if (!f) return nullptr;
        if (t == f || (state && state->are_aliased(t, f))) return t;
        return nullptr;
    }
    if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
        const CXXConstructorDecl* decl = ctor->getConstructor();
        if (decl && !is_raii_class(decl->getParent()) && ctor->getNumArgs() == 1 &&
            is_fieldwise_identity_copy_or_move_ctor(decl)) {
            return extract_result_slot(ctor->getArg(0), fn, slots, state, lambda_summaries,
                                       dmi_this_slot);
        }
        return nullptr;
    }
    if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
        if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
            if (const Slot* base = extract_result_slot(mem->getBase(), fn, slots, state,
                                                       lambda_summaries, dmi_this_slot)) {
                if (is_trackable_aggregate_type(base->type)) {
                    return slots.get_field(base, field);
                }
            }
        }
    }
    return nullptr;
}

// Check if an expression is an assignment LHS that escapes (non-local, non-tracked field,
// *ptr, array, ref). Tracked local variables and fields of tracked non-RAII local aggregates
// are NOT escaping LHS expressions.
bool is_escaping_lhs(const Expr* lhs,
                     const FunctionDecl* fn,
                     SlotPool& slots,
                     const Slot* dmi_this_slot = nullptr) {
    lhs = strip_wrappers(lhs);
    if (!lhs) return false;
    if (fn) {
        if (const Expr* sel = resolve_const_conditional_branch(lhs, fn->getASTContext())) {
            return is_escaping_lhs(sel, fn, slots, dmi_this_slot);
        }
    }
    if (extract_direct_slot(lhs, fn, slots, dmi_this_slot)) return false;
    if (isa<MemberExpr>(lhs) || isa<ArraySubscriptExpr>(lhs)) return true;
    if (const auto* un = dyn_cast<UnaryOperator>(lhs); un && un->getOpcode() == UO_Deref) {
        return true;
    }
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(lhs)) {
        const OverloadedOperatorKind ok = op->getOperator();
        if (ok == OO_Subscript || ok == OO_Star || ok == OO_Arrow) return true;
    }
    if (const auto* ref = dyn_cast<DeclRefExpr>(lhs)) {
        if (isa<VarDecl>(ref->getDecl()) || isa<BindingDecl>(ref->getDecl())) {
            if (!extract_direct_slot(ref, fn, slots)) return true;
        }
    }
    return false;
}

bool eval_int_const_expr(const Expr* expr, ASTContext& ctx, int64_t& out, unsigned depth = 0) {
    if (!expr || depth > 16 || expr->isValueDependent() || expr->isTypeDependent()) return false;
    expr = expr->IgnoreParenImpCasts();
    Expr::EvalResult res;
    if (expr->EvaluateAsInt(res, ctx)) {
        const llvm::APSInt val = res.Val.getInt();
        if (val.isSignedIntN(64)) {
            out = val.getExtValue();
            return true;
        }
    }
    if (const Expr* sel = resolve_const_conditional_branch(expr, ctx)) {
        return eval_int_const_expr(sel, ctx, out, depth + 1);
    }
    return false;
}

// Built-in POSIX/C acquirer lookup (returns resource kind or empty).
// Note: dup2/dup3, signalfd, and freopen are handled separately because their ownership
// semantics depend on their descriptor/stream arguments.
llvm::StringRef builtin_acquire_kind(const FunctionDecl* fn) {
    if (!is_global_or_std_ns(fn) || !fn->getIdentifier()) return {};
    const llvm::StringRef name = fn->getName();
    if (name == "open" || name == "openat" || name == "creat" || name == "socket" ||
        name == "accept" || name == "accept4" || name == "dup" ||
        name == "epoll_create" || name == "epoll_create1" ||
        name == "eventfd" || name == "timerfd_create" ||
        name == "memfd_create") {
        return "fd";
    }
    if (name == "fopen" || name == "fdopen" || name == "tmpfile") {
        return "FILE";
    }
    if (name == "popen") return "POPEN";
    if (name == "opendir" || name == "fdopendir") return "DIR";
    if (name == "dlopen") return "dl";
    return {};
}

// Check if `fn` is built-in `dup2` or `dup3` (replaces destination descriptor arg 1).
bool is_dup_replace_fn(const FunctionDecl* fn) {
    if (!is_global_or_std_ns(fn) || !fn->getIdentifier()) return false;
    const llvm::StringRef name = fn->getName();
    return name == "dup2" || name == "dup3";
}

bool is_signalfd_fn(const FunctionDecl* fn) {
    return is_global_or_std_ns(fn) && fn->getIdentifier() && fn->getName() == "signalfd";
}

// `signalfd(-1, mask, flags)` creates a new descriptor; any other arg 0 reconfigures it.
bool is_signalfd_acquire_call(const CallExpr* call, ASTContext& ctx) {
    if (!call || call->getNumArgs() < 1 || !is_signalfd_fn(call->getDirectCallee())) return false;
    int64_t cval = 0;
    return eval_int_const_expr(call->getArg(0), ctx, cval) && cval == -1;
}

bool is_signalfd_reconfig_call(const CallExpr* call, ASTContext& ctx) {
    if (!call || call->getNumArgs() < 1 || !is_signalfd_fn(call->getDirectCallee())) return false;
    return !is_signalfd_acquire_call(call, ctx);
}

// Built-in POSIX/C releaser lookup (returns resource kind for arg 0, or empty).
llvm::StringRef builtin_release_kind(const FunctionDecl* fn) {
    if (!is_global_or_std_ns(fn) || !fn->getIdentifier()) return {};
    const llvm::StringRef name = fn->getName();
    if (name == "close") return "fd";
    if (name == "fclose") return "FILE";
    if (name == "pclose") return "POPEN";
    if (name == "closedir") return "DIR";
    if (name == "dlclose") return "dl";
    return {};
}

// Returns resource kind acquired by calling `call` (return value), or empty.
llvm::StringRef acquire_return_kind(const CallExpr* call, ASTContext& ctx) {
    if (!call) return {};
    const FunctionDecl* fn = call->getDirectCallee();
    if (!fn) return {};
    const llvm::StringRef ann = find_fn_annotation(fn, kAcquirePrefix);
    if (!ann.empty()) return ann;
    if (is_signalfd_acquire_call(call, ctx)) return "fd";
    return builtin_acquire_kind(fn);
}

// Check if `fn` is built-in `fdopen` or `fdopendir` (escapes its arg 0 fd).
bool is_fd_taking_wrapper(const FunctionDecl* fn) {
    if (!is_global_or_std_ns(fn) || !fn->getIdentifier()) return false;
    const llvm::StringRef name = fn->getName();
    return name == "fdopen" || name == "fdopendir";
}

bool is_freopen_fn(const FunctionDecl* fn) {
    return is_global_or_std_ns(fn) && fn->getIdentifier() && fn->getName() == "freopen";
}

// Extract the call-argument index corresponding to `param_idx`.
// For member CXXOperatorCallExpr, arg 0 is `this`, so param_idx maps to arg_idx = param_idx + 1.
unsigned call_arg_offset(const CallExpr* call, const FunctionDecl* callee) {
    if (isa<CXXOperatorCallExpr>(call) && isa<CXXMethodDecl>(callee)) return 1;
    return 0;
}

bool is_ctor_defaulted(const CXXConstructorDecl* decl) {
    if (!decl) return false;
    if (decl->isDefaulted()) return true;
    if (const auto* def = dyn_cast_or_null<CXXConstructorDecl>(decl->getDefinition())) {
        return def->isDefaulted();
    }
    return false;
}

bool is_method_defaulted(const CXXMethodDecl* decl) {
    if (!decl) return false;
    if (decl->isDefaulted()) return true;
    if (const auto* def = dyn_cast_or_null<CXXMethodDecl>(decl->getDefinition())) {
        return def->isDefaulted();
    }
    return false;
}

// Returns true only when `decl` is a trivial or compiler-defaulted copy/move constructor
// whose non-RAII base/member subobjects also perform fieldwise identity copy/move.
bool is_fieldwise_identity_copy_or_move_ctor(
    const CXXConstructorDecl* decl,
    llvm::SmallPtrSetImpl<const CXXRecordDecl*>* visited) {
    if (!decl || !decl->isCopyOrMoveConstructor()) return false;
    if (decl->isTrivial()) return true;
    if (!is_ctor_defaulted(decl)) return false;
    const CXXRecordDecl* rec = decl->getParent();
    if (!rec || !rec->hasDefinition()) return false;
    llvm::SmallPtrSet<const CXXRecordDecl*, 8> local_visited;
    auto* v = visited ? visited : &local_visited;
    if (!v->insert(rec).second) return true;
    const bool is_move = decl->isMoveConstructor();
    auto sub_record_ok = [&](const CXXRecordDecl* sub) -> bool {
        if (!sub || !sub->hasDefinition() || is_raii_class(sub)) return true;
        bool has_matching = false;
        for (const CXXConstructorDecl* c : sub->ctors()) {
            if (!c || c->isDeleted()) continue;
            if (is_move ? c->isMoveConstructor() : c->isCopyConstructor()) {
                has_matching = true;
                if (!is_fieldwise_identity_copy_or_move_ctor(c, v)) return false;
            }
        }
        if (is_move && !has_matching) {
            for (const CXXConstructorDecl* c : sub->ctors()) {
                if (!c || c->isDeleted()) continue;
                if (c->isCopyConstructor()) {
                    if (!is_fieldwise_identity_copy_or_move_ctor(c, v)) return false;
                }
            }
        }
        return true;
    };
    for (const CXXBaseSpecifier& base : rec->bases()) {
        if (const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl()) {
            if (!sub_record_ok(brec)) {
                v->erase(rec);
                return false;
            }
        }
    }
    for (const FieldDecl* field : rec->fields()) {
        if (!field || field->isUnnamedBitField()) continue;
        QualType ft = field->getType().getNonReferenceType();
        while (const auto* arr = dyn_cast_or_null<ConstantArrayType>(ft.getTypePtrOrNull())) {
            ft = arr->getElementType();
        }
        if (const CXXRecordDecl* frec = ft->getAsCXXRecordDecl()) {
            if (!sub_record_ok(frec)) {
                v->erase(rec);
                return false;
            }
        }
    }
    v->erase(rec);
    return true;
}

// Returns true only when `decl` is a trivial or compiler-defaulted copy/move assignment
// operator whose non-RAII base/member subobjects also perform fieldwise identity assignment.
bool is_fieldwise_identity_copy_or_move_assign(
    const CXXMethodDecl* decl,
    llvm::SmallPtrSetImpl<const CXXRecordDecl*>* visited = nullptr) {
    if (!decl || (!decl->isCopyAssignmentOperator() && !decl->isMoveAssignmentOperator())) {
        return false;
    }
    if (decl->isTrivial()) return true;
    if (!is_method_defaulted(decl)) return false;
    const CXXRecordDecl* rec = decl->getParent();
    if (!rec || !rec->hasDefinition()) return false;
    llvm::SmallPtrSet<const CXXRecordDecl*, 8> local_visited;
    auto* v = visited ? visited : &local_visited;
    if (!v->insert(rec).second) return true;
    const bool is_move = decl->isMoveAssignmentOperator();
    auto sub_record_ok = [&](const CXXRecordDecl* sub) -> bool {
        if (!sub || !sub->hasDefinition() || is_raii_class(sub)) return true;
        bool has_matching = false;
        for (const CXXMethodDecl* m : sub->methods()) {
            if (!m || m->isDeleted()) continue;
            if (is_move ? m->isMoveAssignmentOperator() : m->isCopyAssignmentOperator()) {
                has_matching = true;
                if (!is_fieldwise_identity_copy_or_move_assign(m, v)) return false;
            }
        }
        if (is_move && !has_matching) {
            for (const CXXMethodDecl* m : sub->methods()) {
                if (!m || m->isDeleted()) continue;
                if (m->isCopyAssignmentOperator()) {
                    if (!is_fieldwise_identity_copy_or_move_assign(m, v)) return false;
                }
            }
        }
        return true;
    };
    for (const CXXBaseSpecifier& base : rec->bases()) {
        if (const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl()) {
            if (!sub_record_ok(brec)) {
                v->erase(rec);
                return false;
            }
        }
    }
    for (const FieldDecl* field : rec->fields()) {
        if (!field || field->isUnnamedBitField()) continue;
        QualType ft = field->getType().getNonReferenceType();
        while (const auto* arr = dyn_cast_or_null<ConstantArrayType>(ft.getTypePtrOrNull())) {
            ft = arr->getElementType();
        }
        if (const CXXRecordDecl* frec = ft->getAsCXXRecordDecl()) {
            if (!sub_record_ok(frec)) {
                v->erase(rec);
                return false;
            }
        }
    }
    v->erase(rec);
    return true;
}

// Returns true only when `decl` is guaranteed not to execute a user-provided body that
// could release, escape, or overwrite resources acquired by member/default initializers.
bool ctor_has_trivial_empty_body(const CXXConstructorDecl* decl) {
    if (!decl) return false;
    if (is_ctor_defaulted(decl)) return true;
    const auto* def = dyn_cast_or_null<CXXConstructorDecl>(decl->getDefinition());
    if (!def) return false;
    const auto* body = dyn_cast_or_null<CompoundStmt>(def->getBody());
    return body && body->body_empty();
}

// Map constructor parameter indices (optionally a sub-field chain `src_path` on that param,
// e.g. `other.fd`) to the member field paths they initialize in a non-RAII constructor.
struct CtorParamPath {
    unsigned param_idx = 0;
    llvm::SmallVector<FieldStep, 4> src_path;
    llvm::SmallVector<FieldStep, 4> path;

    bool operator==(const CtorParamPath& other) const {
        return param_idx == other.param_idx && src_path == other.src_path && path == other.path;
    }
};

struct CtorParamReset {
    unsigned param_idx = 0;
    llvm::SmallVector<FieldStep, 4> src_path;

    bool operator==(const CtorParamReset& other) const {
        return param_idx == other.param_idx && src_path == other.src_path;
    }
};

struct CtorParamSummary {
    bool has_definition = false;
    llvm::SmallVector<CtorParamPath, 4> surviving_param_paths;
    llvm::SmallVector<CtorParamReset, 4> reset_param_paths;
    llvm::SmallVector<unsigned, 4> consumed_params;
    llvm::SmallVector<unsigned, 4> opaque_params;
    llvm::SmallVector<unsigned, 4> narrowed_params;

    bool is_param_consumed(unsigned idx) const {
        return std::find(consumed_params.begin(), consumed_params.end(), idx) !=
               consumed_params.end();
    }

    bool is_param_opaque(unsigned idx) const {
        return std::find(opaque_params.begin(), opaque_params.end(), idx) != opaque_params.end();
    }

    bool is_param_narrowed(unsigned idx) const {
        return std::find(narrowed_params.begin(), narrowed_params.end(), idx) !=
               narrowed_params.end();
    }
};

// Returns true if `expr` is a simple non-resource invalidation sentinel (e.g. `-1`, `0`,
// `nullptr`, `NULL`) commonly used when a move constructor nulls out a source handle.
bool is_sentinel_reset_rhs(const Expr* expr) {
    expr = strip_wrappers(expr);
    if (!expr) return false;
    if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
        if (!cast_expr->getType()->isVoidType() && !is_boolean_converting_cast(cast_expr)) {
            return is_sentinel_reset_rhs(cast_expr->getSubExpr());
        }
        return false;
    }
    if (isa<CXXNullPtrLiteralExpr>(expr) || isa<GNUNullExpr>(expr)) return true;
    if (const auto* lit = dyn_cast<IntegerLiteral>(expr)) {
        return lit->getValue().isZero();
    }
    if (const auto* un = dyn_cast<UnaryOperator>(expr); un && un->getOpcode() == UO_Minus) {
        if (const auto* lit = dyn_cast_or_null<IntegerLiteral>(strip_wrappers(un->getSubExpr()))) {
            return true;
        }
    }
    return false;
}

// Returns true if `expr` refers to parameter `out_param_idx` of `def` (`out_src_path` empty)
// or a non-arrow member chain rooted at that parameter (`out_src_path` outermost-to-innermost).
bool extract_param_field_path(const Expr* expr,
                              const CXXConstructorDecl* def,
                              unsigned& out_param_idx,
                              llvm::SmallVectorImpl<FieldStep>& out_src_path) {
    if (!expr || !def) return false;
    expr = unwrap_identity_preserving_casts(expr, def->getASTContext(), /*unwrap_explicit=*/true);
    if (!expr) return false;
    if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
        if (const auto* pv = dyn_cast<ParmVarDecl>(ref->getDecl())) {
            for (unsigned i = 0; i < def->getNumParams(); ++i) {
                if (def->getParamDecl(i) == pv) {
                    out_param_idx = i;
                    return true;
                }
            }
        }
        return false;
    }
    if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
        if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
            if (extract_param_field_path(mem->getBase(), def, out_param_idx, out_src_path)) {
                out_src_path.push_back(FieldStep{field, -1});
                return true;
            }
        }
    }
    return false;
}

// Recognizes `std::exchange(param[.field...], sentinel)` in a constructor initializer or body.
bool extract_std_exchange_param_path(const Expr* expr,
                                     const CXXConstructorDecl* def,
                                     unsigned& out_param_idx,
                                     llvm::SmallVectorImpl<FieldStep>& out_src_path,
                                     bool& out_resets_sentinel) {
    out_resets_sentinel = false;
    expr = strip_wrappers(expr);
    const auto* call = dyn_cast_or_null<CallExpr>(expr);
    if (!call || call->getNumArgs() < 2) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !is_global_or_std_ns(callee) || !callee->getIdentifier() ||
        callee->getName() != "exchange") {
        return false;
    }
    if (!extract_param_field_path(call->getArg(0), def, out_param_idx, out_src_path)) {
        return false;
    }
    out_resets_sentinel = is_sentinel_reset_rhs(call->getArg(1));
    return true;
}

bool field_path_has_prefix(llvm::ArrayRef<FieldStep> full, llvm::ArrayRef<FieldStep> prefix) {
    return full.size() >= prefix.size() &&
           std::equal(prefix.begin(), prefix.end(), full.begin());
}

// Returns true if `expr` refers to `this` (`out` empty) or a member chain rooted at `this`
// (`out` populated outermost-to-innermost).
bool extract_this_field_path(const Expr* expr, llvm::SmallVectorImpl<FieldStep>& out) {
    expr = strip_wrappers(expr);
    if (!expr) return false;
    if (isa<CXXThisExpr>(expr)) {
        return true;
    }
    if (const auto* un = dyn_cast<UnaryOperator>(expr); un && un->getOpcode() == UO_Deref) {
        return extract_this_field_path(un->getSubExpr(), out);
    }
    if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
        const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl());
        if (!field) return false;
        const Expr* base = strip_wrappers(mem->getBase());
        if (mem->isArrow()) {
            if (!isa_and_nonnull<CXXThisExpr>(base)) return false;
            out.push_back(FieldStep{field, -1});
            return true;
        }
        if (!extract_this_field_path(base, out)) return false;
        out.push_back(FieldStep{field, -1});
        return true;
    }
    return false;
}

const CtorParamSummary& summarize_ctor_params_impl(
    const CXXConstructorDecl* decl,
    std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& cache,
    llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& active_ctors,
    unsigned depth);

void collect_param_indices_in_init_expr(const Expr* expr,
                                        const CXXConstructorDecl* def,
                                        llvm::SmallVectorImpl<unsigned>& out,
                                        unsigned depth = 0) {
    if (!expr || !def || depth > 6) return;
    expr = unwrap_identity_preserving_casts(expr, def->getASTContext(), /*unwrap_explicit=*/true);
    if (!expr) return;
    if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
        if (const auto* pv = dyn_cast<ParmVarDecl>(ref->getDecl())) {
            for (unsigned i = 0; i < def->getNumParams(); ++i) {
                if (def->getParamDecl(i) == pv) {
                    if (std::find(out.begin(), out.end(), i) == out.end()) out.push_back(i);
                    return;
                }
            }
        }
        return;
    }
    if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
        collect_param_indices_in_init_expr(mem->getBase(), def, out, depth + 1);
        return;
    }
    if (const Expr* sel = resolve_const_conditional_branch(expr, def->getASTContext())) {
        collect_param_indices_in_init_expr(sel, def, out, depth + 1);
        return;
    }
    if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
        collect_param_indices_in_init_expr(cond->getTrueExpr(), def, out, depth + 1);
        collect_param_indices_in_init_expr(cond->getFalseExpr(), def, out, depth + 1);
        return;
    }
    if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
        collect_param_indices_in_init_expr(bcond->getCommon(), def, out, depth + 1);
        collect_param_indices_in_init_expr(bcond->getFalseExpr(), def, out, depth + 1);
        return;
    }
    if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
        if (bin->getOpcode() == BO_Comma) {
            collect_param_indices_in_init_expr(bin->getRHS(), def, out, depth + 1);
        }
        return;
    }
    if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
        for (const Expr* arg : ctor->arguments()) {
            collect_param_indices_in_init_expr(arg, def, out, depth + 1);
        }
        return;
    }
    AggregateInitInfo agg;
    if (get_aggregate_init_info(expr, agg)) {
        for (const Expr* init : agg.inits) {
            collect_param_indices_in_init_expr(init, def, out, depth + 1);
        }
        return;
    }
}

void collect_param_paths_from_expr(
    const Expr* expr,
    const CXXConstructorDecl* def,
    llvm::SmallVectorImpl<FieldStep>& cur_path,
    llvm::SmallVectorImpl<CtorParamPath>& out_paths,
    llvm::SmallVectorImpl<CtorParamReset>& reset_paths,
    llvm::SmallDenseSet<unsigned, 4>& consumed_params,
    llvm::SmallDenseSet<unsigned, 4>& opaque_params,
    llvm::SmallDenseSet<unsigned, 4>& narrowed_params,
    std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& cache,
    llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& active_ctors,
    unsigned depth = 0,
    size_t this_prefix_len = 0) {
    if (!expr || !def || depth > 6) return;
    const Expr* raw_expr = expr;
    expr = unwrap_identity_preserving_casts(expr, def->getASTContext(), /*unwrap_explicit=*/true);
    if (!expr) {
        // Record parameters lost to a narrowing/sign-changing cast in a member initializer.
        const Expr* cur = raw_expr;
        unsigned unwrap_depth = 0;
        while (cur && unwrap_depth++ < 16) {
            cur = strip_wrappers(cur);
            if (!cur) break;
            if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(cur);
                cast_expr && !cast_expr->getType()->isVoidType() &&
                !is_boolean_converting_cast(cast_expr)) {
                cur = cast_expr->getSubExpr();
                continue;
            }
            break;
        }
        unsigned param_idx = 0;
        llvm::SmallVector<FieldStep, 4> src_path;
        if (cur && extract_param_field_path(cur, def, param_idx, src_path)) {
            narrowed_params.insert(param_idx);
        }
        return;
    }
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(expr)) {
        collect_param_paths_from_expr(die->getExpr(), def, cur_path, out_paths, reset_paths,
                                      consumed_params, opaque_params, narrowed_params, cache,
                                      active_ctors, depth + 1, this_prefix_len);
        return;
    }
    auto cur_field_preserves = [&](QualType src_ty, const FieldDecl* src_field) -> bool {
        if (cur_path.empty() || !cur_path.back().field) return true;
        return is_guard_preserving_field_write(cur_path.back().field, src_ty, def->getASTContext(),
                                               src_field);
    };
    {
        unsigned param_idx = 0;
        llvm::SmallVector<FieldStep, 4> src_path;
        if (extract_param_field_path(expr, def, param_idx, src_path)) {
            const FieldDecl* src_field = !src_path.empty() ? src_path.back().field : nullptr;
            if (cur_field_preserves(expr->getType(), src_field)) {
                out_paths.push_back(CtorParamPath{
                    param_idx, std::move(src_path),
                    llvm::SmallVector<FieldStep, 4>(cur_path.begin(), cur_path.end())});
            } else {
                narrowed_params.insert(param_idx);
            }
            return;
        }
    }
    {
        unsigned param_idx = 0;
        llvm::SmallVector<FieldStep, 4> src_path;
        bool resets_sentinel = false;
        if (extract_std_exchange_param_path(expr, def, param_idx, src_path, resets_sentinel)) {
            if (resets_sentinel) {
                CtorParamReset reset{param_idx, src_path};
                if (std::find(reset_paths.begin(), reset_paths.end(), reset) == reset_paths.end()) {
                    reset_paths.push_back(std::move(reset));
                }
            }
            const FieldDecl* src_field = !src_path.empty() ? src_path.back().field : nullptr;
            if (cur_field_preserves(expr->getType(), src_field)) {
                out_paths.push_back(CtorParamPath{
                    param_idx, std::move(src_path),
                    llvm::SmallVector<FieldStep, 4>(cur_path.begin(), cur_path.end())});
            } else {
                narrowed_params.insert(param_idx);
            }
            return;
        }
    }
    {
        llvm::SmallVector<FieldStep, 4> this_path;
        if (extract_this_field_path(expr, this_path) && !this_path.empty()) {
            const FieldDecl* src_field = this_path.back().field;
            if (!cur_field_preserves(expr->getType(), src_field)) {
                return;
            }
            const size_t prefix_len = std::min(this_prefix_len, cur_path.size());
            llvm::SmallVector<FieldStep, 4> full_src(cur_path.begin(),
                                                     cur_path.begin() + prefix_len);
            full_src.append(this_path.begin(), this_path.end());
            const size_t existing_n = out_paths.size();
            for (size_t j = 0; j < existing_n; ++j) {
                if (field_path_has_prefix(out_paths[j].path, full_src)) {
                    llvm::SmallVector<FieldStep, 4> dst_path(cur_path.begin(), cur_path.end());
                    dst_path.append(out_paths[j].path.begin() + full_src.size(),
                                    out_paths[j].path.end());
                    out_paths.push_back(CtorParamPath{out_paths[j].param_idx, out_paths[j].src_path,
                                                      std::move(dst_path)});
                }
            }
            return;
        }
    }
    if (const auto* call = dyn_cast<CallExpr>(expr)) {
        if (const FunctionDecl* callee = call->getDirectCallee()) {
            auto mark_call_arg_consumed = [&](const Expr* arg) {
                llvm::SmallVector<unsigned, 2> pidxs;
                collect_param_indices_in_init_expr(arg, def, pidxs);
                for (unsigned p : pidxs) consumed_params.insert(p);
            };
            if ((!builtin_release_kind(callee).empty() || is_fd_taking_wrapper(callee)) &&
                call->getNumArgs() >= 1) {
                mark_call_arg_consumed(call->getArg(0));
            }
            if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
                mark_call_arg_consumed(call->getArg(2));
            }
            if (is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
                mark_call_arg_consumed(call->getArg(1));
            }
            const unsigned offset = call_arg_offset(call, callee);
            for (unsigned p = 0; p < callee->getNumParams() && (p + offset) < call->getNumArgs();
                 ++p) {
                if (!find_param_annotation(callee, p, kReleasePrefix).empty() ||
                    !find_param_annotation(callee, p, kEscapePrefix).empty()) {
                    mark_call_arg_consumed(call->getArg(p + offset));
                }
            }
        }
        return;
    }
    AggregateInitInfo agg;
    if (get_aggregate_init_info(expr, agg)) {
        if (const RecordDecl* rd = !agg.type.isNull() ? agg.type->getAsRecordDecl() : nullptr) {
            const size_t obj_prefix_len = cur_path.size();
            if (rd->isUnion()) {
                if (const FieldDecl* uf = resolve_union_init_field(rd, agg);
                    uf && !agg.inits.empty()) {
                    const Expr* elem = agg.inits[0];
                    const size_t elem_prefix =
                        isa_and_nonnull<CXXDefaultInitExpr>(strip_wrappers(elem))
                            ? obj_prefix_len
                            : this_prefix_len;
                    cur_path.push_back(FieldStep{uf, -1});
                    collect_param_paths_from_expr(elem, def, cur_path, out_paths, reset_paths,
                                                  consumed_params, opaque_params, narrowed_params,
                                                  cache, active_ctors, depth + 1, elem_prefix);
                    cur_path.pop_back();
                }
            } else {
                unsigned idx = 0;
                if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
                    const unsigned num_bases = cxx->getNumBases();
                    for (; idx < num_bases && idx < agg.inits.size(); ++idx) {
                        const Expr* elem = agg.inits[idx];
                        const size_t elem_prefix =
                            isa_and_nonnull<CXXDefaultInitExpr>(strip_wrappers(elem))
                                ? obj_prefix_len
                                : this_prefix_len;
                        collect_param_paths_from_expr(elem, def, cur_path, out_paths, reset_paths,
                                                      consumed_params, opaque_params,
                                                      narrowed_params, cache, active_ctors,
                                                      depth + 1, elem_prefix);
                    }
                }
                auto field_it = rd->field_begin();
                for (; idx < agg.inits.size(); ++idx) {
                    while (field_it != rd->field_end() && field_it->isUnnamedBitField()) {
                        ++field_it;
                    }
                    const FieldDecl* field = (field_it != rd->field_end()) ? *field_it++ : nullptr;
                    if (!field) continue;
                    const Expr* elem = agg.inits[idx];
                    const size_t elem_prefix =
                        isa_and_nonnull<CXXDefaultInitExpr>(strip_wrappers(elem))
                            ? obj_prefix_len
                            : this_prefix_len;
                    cur_path.push_back(FieldStep{field, -1});
                    collect_param_paths_from_expr(elem, def, cur_path, out_paths, reset_paths,
                                                  consumed_params, opaque_params, narrowed_params,
                                                  cache, active_ctors, depth + 1, elem_prefix);
                    cur_path.pop_back();
                }
            }
        }
        return;
    }
    if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
        const CXXConstructorDecl* inner_decl = ctor->getConstructor();
        if (!inner_decl) return;
        if (is_raii_class(inner_decl->getParent())) {
            for (const Expr* arg : ctor->arguments()) {
                llvm::SmallVector<unsigned, 2> pidxs;
                collect_param_indices_in_init_expr(arg, def, pidxs);
                for (unsigned p : pidxs) consumed_params.insert(p);
            }
            return;
        }
        if (is_fieldwise_identity_copy_or_move_ctor(inner_decl) && ctor->getNumArgs() == 1) {
            collect_param_paths_from_expr(ctor->getArg(0), def, cur_path, out_paths, reset_paths,
                                          consumed_params, opaque_params, narrowed_params, cache,
                                          active_ctors, depth + 1, this_prefix_len);
            return;
        }
        const CtorParamSummary inner_sum =
            summarize_ctor_params_impl(inner_decl, cache, active_ctors, depth + 1);
        for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
            const bool annotated = !find_param_annotation(inner_decl, i, kReleasePrefix).empty() ||
                                   !find_param_annotation(inner_decl, i, kEscapePrefix).empty();
            if (annotated || inner_sum.is_param_consumed(i)) {
                llvm::SmallVector<unsigned, 2> pidxs;
                collect_param_indices_in_init_expr(ctor->getArg(i), def, pidxs);
                for (unsigned p : pidxs) consumed_params.insert(p);
            } else if (!inner_sum.has_definition || inner_sum.is_param_opaque(i)) {
                llvm::SmallVector<unsigned, 2> pidxs;
                collect_param_indices_in_init_expr(ctor->getArg(i), def, pidxs);
                for (unsigned p : pidxs) opaque_params.insert(p);
            } else if (inner_sum.is_param_narrowed(i)) {
                llvm::SmallVector<unsigned, 2> pidxs;
                collect_param_indices_in_init_expr(ctor->getArg(i), def, pidxs);
                for (unsigned p : pidxs) narrowed_params.insert(p);
            }
        }
        for (const CtorParamReset& rp : inner_sum.reset_param_paths) {
            if (rp.param_idx >= ctor->getNumArgs()) continue;
            unsigned outer_param = 0;
            llvm::SmallVector<FieldStep, 4> outer_src;
            if (extract_param_field_path(ctor->getArg(rp.param_idx), def, outer_param, outer_src)) {
                outer_src.append(rp.src_path.begin(), rp.src_path.end());
                CtorParamReset combined{outer_param, std::move(outer_src)};
                if (std::find(reset_paths.begin(), reset_paths.end(), combined) ==
                    reset_paths.end()) {
                    reset_paths.push_back(std::move(combined));
                }
            }
        }
        for (const CtorParamPath& entry : inner_sum.surviving_param_paths) {
            if (entry.param_idx >= ctor->getNumArgs()) continue;
            const size_t saved_len = cur_path.size();
            cur_path.append(entry.path.begin(), entry.path.end());
            if (entry.src_path.empty()) {
                collect_param_paths_from_expr(ctor->getArg(entry.param_idx), def, cur_path,
                                              out_paths, reset_paths, consumed_params,
                                              opaque_params, narrowed_params, cache, active_ctors,
                                              depth + 1, this_prefix_len);
            } else {
                unsigned outer_param = 0;
                llvm::SmallVector<FieldStep, 4> outer_src;
                if (extract_param_field_path(ctor->getArg(entry.param_idx), def, outer_param,
                                             outer_src)) {
                    outer_src.append(entry.src_path.begin(), entry.src_path.end());
                    out_paths.push_back(CtorParamPath{
                        outer_param, std::move(outer_src),
                        llvm::SmallVector<FieldStep, 4>(cur_path.begin(), cur_path.end())});
                }
            }
            cur_path.resize(saved_len);
        }
    }
}

enum class ConstBranch { Unknown, ThenOnly, ElseOnly };

bool eval_const_bool_cond(const Expr* cond,
                          const ASTContext& context,
                          bool& result,
                          unsigned depth) {
    if (!cond || depth > 16 || cond->isValueDependent() || cond->isTypeDependent()) return false;
    if (cond->EvaluateAsBooleanCondition(result, context)) return true;
    const Expr* stripped = cond;
    while (stripped) {
        const Expr* next = stripped->IgnoreParens()->IgnoreImplicit();
        if (const auto* ove = dyn_cast_or_null<OpaqueValueExpr>(next);
            ove && ove->getSourceExpr()) {
            next = ove->getSourceExpr();
        }
        if (next == stripped) break;
        stripped = next;
    }
    if (!stripped) return false;
    if (const auto* bin = dyn_cast<BinaryOperator>(stripped)) {
        if (bin->getOpcode() == BO_Comma) {
            return eval_const_bool_cond(bin->getRHS(), context, result, depth + 1);
        }
        if (bin->getOpcode() == BO_LAnd) {
            bool lhs_val = false;
            if (eval_const_bool_cond(bin->getLHS(), context, lhs_val, depth + 1)) {
                if (!lhs_val) {
                    result = false;
                    return true;
                }
                return eval_const_bool_cond(bin->getRHS(), context, result, depth + 1);
            }
            bool rhs_val = false;
            if (eval_const_bool_cond(bin->getRHS(), context, rhs_val, depth + 1) && !rhs_val) {
                result = false;
                return true;
            }
        } else if (bin->getOpcode() == BO_LOr) {
            bool lhs_val = false;
            if (eval_const_bool_cond(bin->getLHS(), context, lhs_val, depth + 1)) {
                if (lhs_val) {
                    result = true;
                    return true;
                }
                return eval_const_bool_cond(bin->getRHS(), context, result, depth + 1);
            }
            bool rhs_val = false;
            if (eval_const_bool_cond(bin->getRHS(), context, rhs_val, depth + 1) && rhs_val) {
                result = true;
                return true;
            }
        }
    } else if (const auto* un = dyn_cast<UnaryOperator>(stripped);
               un && un->getOpcode() == UO_LNot) {
        bool sub = false;
        if (eval_const_bool_cond(un->getSubExpr(), context, sub, depth + 1)) {
            result = !sub;
            return true;
        }
    } else if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(stripped);
               cast_expr && cast_expr->getType()->isBooleanType()) {
        return eval_const_bool_cond(cast_expr->getSubExpr(), context, result, depth + 1);
    } else if (const auto* cond_op = dyn_cast<ConditionalOperator>(stripped)) {
        bool cval = false;
        if (eval_const_bool_cond(cond_op->getCond(), context, cval, depth + 1)) {
            return eval_const_bool_cond(cval ? cond_op->getTrueExpr() : cond_op->getFalseExpr(),
                                        context, result, depth + 1);
        }
        bool tval = false;
        bool fval = false;
        if (eval_const_bool_cond(cond_op->getTrueExpr(), context, tval, depth + 1) &&
            eval_const_bool_cond(cond_op->getFalseExpr(), context, fval, depth + 1) &&
            tval == fval) {
            result = tval;
            return true;
        }
    } else if (const auto* bcond_op = dyn_cast<BinaryConditionalOperator>(stripped)) {
        bool cval = false;
        if (eval_const_bool_cond(bcond_op->getCommon(), context, cval, depth + 1)) {
            if (cval) {
                result = true;
                return true;
            }
            return eval_const_bool_cond(bcond_op->getFalseExpr(), context, result, depth + 1);
        }
        bool fval = false;
        if (eval_const_bool_cond(bcond_op->getFalseExpr(), context, fval, depth + 1) && fval) {
            result = true;
            return true;
        }
    }
    return false;
}

const Expr* resolve_const_conditional_branch(const Expr* expr, const ASTContext& context) {
    if (const auto* cond = dyn_cast_or_null<ConditionalOperator>(expr)) {
        bool cond_val = false;
        if (eval_const_bool_cond(cond->getCond(), context, cond_val)) {
            return cond_val ? cond->getTrueExpr() : cond->getFalseExpr();
        }
        return nullptr;
    }
    if (const auto* bcond = dyn_cast_or_null<BinaryConditionalOperator>(expr)) {
        bool cond_val = false;
        if (eval_const_bool_cond(bcond->getCommon(), context, cond_val)) {
            return cond_val ? bcond->getCommon() : bcond->getFalseExpr();
        }
        return nullptr;
    }
    return nullptr;
}

bool eval_const_int(const Expr* expr,
                    const ASTContext& context,
                    llvm::APSInt& result,
                    unsigned depth = 0) {
    if (!expr || depth > 16 || expr->isValueDependent() || expr->isTypeDependent()) return false;
    Expr::EvalResult res;
    if (expr->EvaluateAsInt(res, context)) {
        result = res.Val.getInt();
        return true;
    }
    const Expr* stripped = expr->IgnoreParens()->IgnoreImplicit();
    while (const auto* ove = dyn_cast_or_null<OpaqueValueExpr>(stripped)) {
        if (!ove->getSourceExpr()) break;
        stripped = ove->getSourceExpr()->IgnoreParens()->IgnoreImplicit();
    }
    if (const auto* bin = dyn_cast_or_null<BinaryOperator>(stripped);
        bin && bin->getOpcode() == BO_Comma) {
        return eval_const_int(bin->getRHS(), context, result, depth + 1);
    }
    return false;
}

ConstBranch classify_if_stmt(const IfStmt* s,
                             const FunctionDecl* current_fn,
                             const ASTContext& context) {
    if (!s) return ConstBranch::Unknown;
    if (s->isConsteval()) {
        const bool in_consteval_fn = current_fn && current_fn->isConsteval();
        const bool take_then = s->isNonNegatedConsteval() ? in_consteval_fn : !in_consteval_fn;
        return take_then ? ConstBranch::ThenOnly : ConstBranch::ElseOnly;
    }
    if (s->isConstexpr()) {
        if (std::optional<const Stmt*> active = s->getNondiscardedCase(context)) {
            return (*active == s->getThen()) ? ConstBranch::ThenOnly : ConstBranch::ElseOnly;
        }
        return ConstBranch::Unknown;
    }
    bool cond_val = false;
    if (eval_const_bool_cond(s->getCond(), context, cond_val)) {
        return cond_val ? ConstBranch::ThenOnly : ConstBranch::ElseOnly;
    }
    return ConstBranch::Unknown;
}

bool stmt_contains_label(const Stmt* s) {
    if (!s || isa<LambdaExpr>(s)) return false;
    if (isa<LabelStmt>(s)) return true;
    for (const Stmt* child : s->children()) {
        if (child && stmt_contains_label(child)) return true;
    }
    return false;
}

bool stmt_contains_jump_target(const Stmt* s) {
    if (!s || isa<LambdaExpr>(s)) return false;
    if (isa<LabelStmt>(s) || isa<SwitchCase>(s)) return true;
    for (const Stmt* child : s->children()) {
        if (child && stmt_contains_jump_target(child)) return true;
    }
    return false;
}

bool stmt_contains_direct_break(const Stmt* s,
                                const FunctionDecl* current_fn,
                                const ASTContext& context) {
    if (!s || isa<LambdaExpr>(s) || isa<WhileStmt>(s) || isa<ForStmt>(s) ||
        isa<CXXForRangeStmt>(s) || isa<DoStmt>(s) || isa<SwitchStmt>(s)) {
        return false;
    }
    if (isa<BreakStmt>(s)) return true;
    if (const auto* ifs = dyn_cast<IfStmt>(s)) {
        const ConstBranch branch = classify_if_stmt(ifs, current_fn, context);
        if (branch == ConstBranch::ThenOnly) {
            return stmt_contains_direct_break(ifs->getThen(), current_fn, context);
        }
        if (branch == ConstBranch::ElseOnly) {
            return stmt_contains_direct_break(ifs->getElse(), current_fn, context);
        }
    }
    for (const Stmt* child : s->children()) {
        if (child && stmt_contains_direct_break(child, current_fn, context)) return true;
    }
    return false;
}

bool stmt_contains_direct_continue(const Stmt* s,
                                   const FunctionDecl* current_fn,
                                   const ASTContext& context) {
    if (!s || isa<LambdaExpr>(s) || isa<WhileStmt>(s) || isa<ForStmt>(s) ||
        isa<CXXForRangeStmt>(s) || isa<DoStmt>(s)) {
        return false;
    }
    if (isa<ContinueStmt>(s)) return true;
    if (const auto* ifs = dyn_cast<IfStmt>(s)) {
        const ConstBranch branch = classify_if_stmt(ifs, current_fn, context);
        if (branch == ConstBranch::ThenOnly) {
            return stmt_contains_direct_continue(ifs->getThen(), current_fn, context);
        }
        if (branch == ConstBranch::ElseOnly) {
            return stmt_contains_direct_continue(ifs->getElse(), current_fn, context);
        }
    }
    for (const Stmt* child : s->children()) {
        if (child && stmt_contains_direct_continue(child, current_fn, context)) return true;
    }
    return false;
}

bool eval_switch_case_range(const CaseStmt* cs,
                            const ASTContext& context,
                            llvm::APSInt& lo,
                            llvm::APSInt& hi) {
    if (!cs || !cs->getLHS()) return false;
    if (!eval_const_int(cs->getLHS(), context, lo)) return false;
    if (const Expr* rhs = cs->getRHS()) {
        if (!eval_const_int(rhs, context, hi)) return false;
    } else {
        hi = lo;
    }
    return true;
}

const SwitchCase* find_switch_case_for_succ(const SwitchStmt* sw, const CFGBlock* succ_block) {
    if (!sw || !succ_block) return nullptr;
    const Stmt* label = succ_block->getLabel();
    if (!label || !isa<SwitchCase>(label)) return nullptr;
    for (const SwitchCase* sc = sw->getSwitchCaseList(); sc; sc = sc->getNextSwitchCase()) {
        if (sc == label) return sc;
    }
    return nullptr;
}

// If `cond` is a boolean expression (possibly promoted/cast to an integer type for `switch`),
// return the underlying `bool`-typed expression; otherwise return nullptr.
const Expr* unwrap_bool_switch_cond(const Expr* cond, const ASTContext& context) {
    unsigned depth = 0;
    while (cond && depth++ < 32) {
        cond = cond->IgnoreParens();
        if (const auto* clean = dyn_cast<ExprWithCleanups>(cond)) {
            cond = clean->getSubExpr();
            continue;
        }
        if (const auto* ove = dyn_cast<OpaqueValueExpr>(cond)) {
            if (const Expr* src = ove->getSourceExpr()) {
                cond = src;
                continue;
            }
            break;
        }
        if (!cond->getType().isNull() && cond->getType()->isBooleanType()) {
            return cond;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(cond);
            bin && bin->getOpcode() == BO_Comma) {
            cond = bin->getRHS();
            continue;
        }
        if (const Expr* sel = resolve_const_conditional_branch(cond, context)) {
            cond = sel;
            continue;
        }
        if (const auto* cast_expr = dyn_cast<CastExpr>(cond)) {
            const CastKind ck = cast_expr->getCastKind();
            if (ck == CK_IntegralCast || ck == CK_NoOp || ck == CK_LValueToRValue) {
                cond = cast_expr->getSubExpr();
                continue;
            }
        }
        break;
    }
    return nullptr;
}

// Check that any integral casts wrapping a switched integer handle preserve its exact value
// (no narrowing truncation, sign reinterpretation, or pointer-to-integer cast).
bool is_value_preserving_int_switch_expr(const Expr* expr, const ASTContext& context) {
    unsigned depth = 0;
    while (expr && depth++ < 32) {
        expr = strip_non_cast_wrappers(expr);
        if (!expr) return false;
        if (const auto* bin = dyn_cast<BinaryOperator>(expr);
            bin && bin->getOpcode() == BO_Comma) {
            expr = bin->getRHS();
            continue;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            expr = sel;
            continue;
        }
        if (const auto* cast_expr = dyn_cast<CastExpr>(expr)) {
            if (!is_value_preserving_int_cast(cast_expr, context)) {
                return false;
            }
            expr = cast_expr->getSubExpr();
            continue;
        }
        break;
    }
    return expr && !isa<CastExpr>(expr);
}

const SwitchCase* find_matching_switch_case(const SwitchStmt* s,
                                            const llvm::APSInt& cond_val,
                                            const ASTContext& context,
                                            bool& all_cases_evaluable) {
    all_cases_evaluable = true;
    const DefaultStmt* default_case = nullptr;
    for (const SwitchCase* sc = s->getSwitchCaseList(); sc; sc = sc->getNextSwitchCase()) {
        if (const auto* ds = dyn_cast<DefaultStmt>(sc)) {
            default_case = ds;
            continue;
        }
        const auto* cs = dyn_cast<CaseStmt>(sc);
        if (!cs || !cs->getLHS()) {
            all_cases_evaluable = false;
            return nullptr;
        }
        llvm::APSInt lhs_val;
        if (!eval_const_int(cs->getLHS(), context, lhs_val)) {
            all_cases_evaluable = false;
            return nullptr;
        }
        if (const Expr* rhs = cs->getRHS()) {
            llvm::APSInt rhs_val;
            if (!eval_const_int(rhs, context, rhs_val)) {
                all_cases_evaluable = false;
                return nullptr;
            }
            if (llvm::APSInt::compareValues(cond_val, lhs_val) >= 0 &&
                llvm::APSInt::compareValues(cond_val, rhs_val) <= 0) {
                return cs;
            }
        } else if (llvm::APSInt::compareValues(cond_val, lhs_val) == 0) {
            return cs;
        }
    }
    return default_case;
}

bool stmt_definitely_returns(const Stmt* s,
                             const FunctionDecl* current_fn,
                             const ASTContext& context);

bool stmt_definitely_exits(const Stmt* s,
                           const FunctionDecl* current_fn,
                           const ASTContext& context) {
    if (!s) return false;
    if (isa<ReturnStmt>(s) || isa<CXXThrowExpr>(s) || isa<BreakStmt>(s) ||
        isa<ContinueStmt>(s) || isa<GotoStmt>(s)) {
        return true;
    }
    if (const auto* expr = dyn_cast<Expr>(s)) {
        expr = expr->IgnoreImplicit()->IgnoreParens();
        if (isa<CXXThrowExpr>(expr)) return true;
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const FunctionDecl* callee = call->getDirectCallee();
                callee && callee->isNoReturn()) {
                return true;
            }
        }
        return false;
    }
    if (const auto* cs = dyn_cast<CompoundStmt>(s)) {
        bool reachable = true;
        for (const Stmt* child : cs->body()) {
            if (!child) continue;
            if (!reachable) {
                if (!stmt_contains_jump_target(child)) continue;
                reachable = true;
            }
            if (stmt_definitely_exits(child, current_fn, context)) {
                reachable = false;
            }
        }
        return !reachable;
    }
    if (const auto* ifs = dyn_cast<IfStmt>(s)) {
        const ConstBranch branch = classify_if_stmt(ifs, current_fn, context);
        if (branch == ConstBranch::ThenOnly) {
            return stmt_definitely_exits(ifs->getThen(), current_fn, context);
        }
        if (branch == ConstBranch::ElseOnly) {
            return ifs->getElse() && stmt_definitely_exits(ifs->getElse(), current_fn, context);
        }
        return ifs->getElse() && stmt_definitely_exits(ifs->getThen(), current_fn, context) &&
               stmt_definitely_exits(ifs->getElse(), current_fn, context);
    }
    if (const auto* ws = dyn_cast<WhileStmt>(s)) {
        bool cond_val = false;
        if (eval_const_bool_cond(ws->getCond(), context, cond_val) && cond_val &&
            !stmt_contains_direct_break(ws->getBody(), current_fn, context)) {
            return true;
        }
        return false;
    }
    if (const auto* fs = dyn_cast<ForStmt>(s)) {
        bool cond_val = false;
        const bool always_true =
            !fs->getCond() || (eval_const_bool_cond(fs->getCond(), context, cond_val) && cond_val);
        if (always_true && !stmt_contains_direct_break(fs->getBody(), current_fn, context)) {
            return true;
        }
        return false;
    }
    if (const auto* ds = dyn_cast<DoStmt>(s)) {
        bool cond_val = false;
        if (eval_const_bool_cond(ds->getCond(), context, cond_val) && cond_val &&
            !stmt_contains_direct_break(ds->getBody(), current_fn, context)) {
            return true;
        }
        if (stmt_definitely_exits(ds->getBody(), current_fn, context) &&
            !stmt_contains_direct_break(ds->getBody(), current_fn, context) &&
            !stmt_contains_direct_continue(ds->getBody(), current_fn, context)) {
            return true;
        }
        return false;
    }
    if (const auto* sw = dyn_cast<SwitchStmt>(s)) {
        llvm::APSInt cond_val;
        bool all_eval = false;
        if (eval_const_int(sw->getCond(), context, cond_val) &&
            !stmt_contains_label(sw->getBody())) {
            const SwitchCase* target =
                find_matching_switch_case(sw, cond_val, context, all_eval);
            if (all_eval && target) {
                if (const auto* cs = dyn_cast_or_null<CompoundStmt>(sw->getBody())) {
                    bool active = false;
                    for (const Stmt* child : cs->body()) {
                        if (!child) continue;
                        if (!active) {
                            const SwitchCase* cur = dyn_cast<SwitchCase>(child);
                            while (cur && cur != target) {
                                cur = dyn_cast_or_null<SwitchCase>(cur->getSubStmt());
                            }
                            if (cur != target) continue;
                            active = true;
                            const Stmt* sub = target->getSubStmt();
                            if (stmt_definitely_returns(sub, current_fn, context)) return true;
                            if (stmt_definitely_exits(sub, current_fn, context)) return false;
                            continue;
                        }
                        if (stmt_definitely_returns(child, current_fn, context)) return true;
                        if (stmt_definitely_exits(child, current_fn, context)) return false;
                    }
                }
            }
        }
        return false;
    }
    if (const auto* ts = dyn_cast<CXXTryStmt>(s)) {
        if (!stmt_definitely_exits(ts->getTryBlock(), current_fn, context)) return false;
        for (unsigned i = 0; i < ts->getNumHandlers(); ++i) {
            const CXXCatchStmt* h = ts->getHandler(i);
            if (!h || !stmt_definitely_exits(h->getHandlerBlock(), current_fn, context)) {
                return false;
            }
        }
        return true;
    }
    if (const auto* sc = dyn_cast<SwitchCase>(s)) {
        return stmt_definitely_exits(sc->getSubStmt(), current_fn, context);
    }
    if (const auto* ls = dyn_cast<LabelStmt>(s)) {
        return stmt_definitely_exits(ls->getSubStmt(), current_fn, context);
    }
    return false;
}

bool stmt_definitely_returns(const Stmt* s,
                             const FunctionDecl* current_fn,
                             const ASTContext& context) {
    if (!s) return false;
    if (isa<ReturnStmt>(s) || isa<CXXThrowExpr>(s)) return true;
    if (const auto* expr = dyn_cast<Expr>(s)) {
        expr = expr->IgnoreImplicit()->IgnoreParens();
        if (isa<CXXThrowExpr>(expr)) return true;
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const FunctionDecl* callee = call->getDirectCallee();
                callee && callee->isNoReturn()) {
                return true;
            }
        }
        return false;
    }
    if (const auto* cs = dyn_cast<CompoundStmt>(s)) {
        bool reachable = true;
        for (const Stmt* child : cs->body()) {
            if (!child) continue;
            if (!reachable) {
                if (!stmt_contains_jump_target(child)) continue;
                reachable = true;
            }
            if (stmt_definitely_returns(child, current_fn, context)) {
                reachable = false;
            } else if (stmt_definitely_exits(child, current_fn, context)) {
                return false;
            }
        }
        return !reachable;
    }
    if (const auto* ifs = dyn_cast<IfStmt>(s)) {
        const ConstBranch branch = classify_if_stmt(ifs, current_fn, context);
        if (branch == ConstBranch::ThenOnly) {
            return stmt_definitely_returns(ifs->getThen(), current_fn, context);
        }
        if (branch == ConstBranch::ElseOnly) {
            return ifs->getElse() && stmt_definitely_returns(ifs->getElse(), current_fn, context);
        }
        return ifs->getElse() && stmt_definitely_returns(ifs->getThen(), current_fn, context) &&
               stmt_definitely_returns(ifs->getElse(), current_fn, context);
    }
    if (const auto* sc = dyn_cast<SwitchCase>(s)) {
        return stmt_definitely_returns(sc->getSubStmt(), current_fn, context);
    }
    if (const auto* ls = dyn_cast<LabelStmt>(s)) {
        return stmt_definitely_returns(ls->getSubStmt(), current_fn, context);
    }
    return false;
}

// Analyze a non-empty non-RAII constructor body to determine which parameter-derived
// resources are released, escaped, or overwritten during construction.
class CtorBodyEffectAnalyzer : public RecursiveASTVisitor<CtorBodyEffectAnalyzer> {
    const CXXConstructorDecl* ctor_def;
    const FunctionDecl* current_fn;
    std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& cache;
    llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& active_ctors;
    unsigned depth;
    llvm::DenseMap<const ValueDecl*, llvm::SmallVector<unsigned, 2>> local_param_map;
    llvm::SmallVector<CtorParamPath, 4> field_paths;
    llvm::SmallVector<CtorParamPath, 4> body_assigned_paths;
    llvm::SmallVector<CtorParamPath, 4> overwritten_paths;
    llvm::SmallVector<CtorParamReset, 4> reset_param_paths;
    llvm::SmallDenseSet<unsigned, 4> consumed_params;
    llvm::SmallDenseSet<unsigned, 4> opaque_params;
    llvm::SmallDenseSet<unsigned, 4> narrowed_params;
    unsigned branch_depth = 0;

    static bool is_known_non_releasing_io(const FunctionDecl* callee) {
        if (!callee || !is_global_or_std_ns(callee) || !callee->getIdentifier()) return false;
        const llvm::StringRef name = callee->getName();
        return name == "read" || name == "write" || name == "pread" || name == "pwrite" ||
               name == "fgetc" || name == "fgets" || name == "fread" || name == "fwrite" ||
               name == "fflush" || name == "fseek" || name == "ftell" || name == "feof" ||
               name == "ferror" || name == "fileno" || name == "readdir" || name == "dlsym" ||
               name == "lseek" || name == "fstat" || name == "fsync" || name == "fdatasync" ||
               name == "fcntl" || name == "ioctl";
    }

    static void add_unique(llvm::SmallVectorImpl<unsigned>& vec, unsigned idx) {
        if (std::find(vec.begin(), vec.end(), idx) == vec.end()) {
            vec.push_back(idx);
        }
    }

    static void add_unique_path(llvm::SmallVectorImpl<CtorParamPath>& vec,
                                const CtorParamPath& entry) {
        if (std::find(vec.begin(), vec.end(), entry) == vec.end()) {
            vec.push_back(entry);
        }
    }

    static void add_unique_reset(llvm::SmallVectorImpl<CtorParamReset>& vec,
                                 const CtorParamReset& entry) {
        if (std::find(vec.begin(), vec.end(), entry) == vec.end()) {
            vec.push_back(entry);
        }
    }

    void collect_params_for_this_path(llvm::ArrayRef<FieldStep> this_path,
                                      llvm::SmallVectorImpl<unsigned>& out) const {
        for (const CtorParamPath& entry : field_paths) {
            if (field_path_has_prefix(entry.path, this_path) ||
                field_path_has_prefix(this_path, entry.path)) {
                add_unique(out, entry.param_idx);
            }
        }
    }

    void collect_expr_params(const Expr* expr,
                             llvm::SmallVectorImpl<unsigned>& out,
                             bool allow_addr_of = false) const {
        expr = strip_wrappers(expr);
        if (!expr) return;
        if (allow_addr_of) {
            if (const auto* un = dyn_cast<UnaryOperator>(expr);
                un && un->getOpcode() == UO_AddrOf) {
                collect_expr_params(un->getSubExpr(), out, false);
                return;
            }
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType() && !is_boolean_converting_cast(cast_expr)) {
                collect_expr_params(cast_expr->getSubExpr(), out, allow_addr_of);
            }
            return;
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const ValueDecl* vd = ref->getDecl()) {
                if (auto it = local_param_map.find(vd); it != local_param_map.end()) {
                    for (unsigned idx : it->second) add_unique(out, idx);
                    return;
                }
                if (const auto* bd = dyn_cast<BindingDecl>(vd)) {
                    if (const Expr* binding = bd->getBinding()) {
                        collect_expr_params(binding, out, allow_addr_of);
                    }
                }
            }
            return;
        }
        llvm::SmallVector<FieldStep, 4> this_path;
        if (extract_this_field_path(expr, this_path)) {
            collect_params_for_this_path(this_path, out);
            return;
        }
        {
            unsigned param_idx = 0;
            llvm::SmallVector<FieldStep, 4> param_path;
            if (extract_param_field_path(expr, ctor_def, param_idx, param_path)) {
                add_unique(out, param_idx);
                return;
            }
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                collect_expr_params(bin->getRHS(), out, allow_addr_of);
            } else if (bin->getOpcode() == BO_Assign) {
                collect_expr_params(bin->getLHS(), out, allow_addr_of);
            }
            return;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
            collect_expr_params(op->getArg(0), out, allow_addr_of);
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const FunctionDecl* callee = call->getDirectCallee();
                callee && is_global_or_std_ns(callee) && callee->getIdentifier() &&
                callee->getName() == "exchange" && call->getNumArgs() >= 1) {
                collect_expr_params(call->getArg(0), out, false);
            }
            return;
        }
        if (const Expr* sel =
                resolve_const_conditional_branch(expr, ctor_def->getASTContext())) {
            collect_expr_params(sel, out, allow_addr_of);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            collect_expr_params(cond->getTrueExpr(), out, allow_addr_of);
            collect_expr_params(cond->getFalseExpr(), out, allow_addr_of);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            collect_expr_params(bcond->getCommon(), out, allow_addr_of);
            collect_expr_params(bcond->getFalseExpr(), out, allow_addr_of);
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            for (const Expr* arg : ctor->arguments()) {
                collect_expr_params(arg, out, false);
            }
            return;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(expr, agg)) {
            for (const Expr* init : agg.inits) {
                collect_expr_params(init, out, false);
            }
            return;
        }
    }

    void mark_consumed_expr(const Expr* expr, bool allow_addr_of = false) {
        llvm::SmallVector<unsigned, 4> pidxs;
        collect_expr_params(expr, pidxs, allow_addr_of);
        for (unsigned idx : pidxs) consumed_params.insert(idx);
    }

    void handle_assign(const Expr* lhs, const Expr* rhs) {
        lhs = strip_wrappers(lhs);
        if (!lhs || !rhs) return;
        if (const auto* ref = dyn_cast<DeclRefExpr>(lhs)) {
            if (const auto* lhs_vd = dyn_cast<VarDecl>(ref->getDecl())) {
                if (current_fn && is_in_current_fn(lhs_vd, current_fn) &&
                    !isa<ParmVarDecl>(lhs_vd)) {
                    llvm::SmallVector<unsigned, 2> rhs_params;
                    collect_expr_params(rhs, rhs_params, false);
                    for (unsigned idx : rhs_params) add_unique(local_param_map[lhs_vd], idx);
                    return;
                }
                if (auto it = local_param_map.find(lhs_vd); it != local_param_map.end()) {
                    llvm::SmallVector<unsigned, 2> rhs_params;
                    collect_expr_params(rhs, rhs_params, false);
                    for (unsigned idx : rhs_params) {
                        if (std::find(it->second.begin(), it->second.end(), idx) ==
                            it->second.end()) {
                            consumed_params.insert(idx);
                        }
                    }
                    return;
                }
            }
        }
        llvm::SmallVector<FieldStep, 4> lhs_path;
        if (extract_this_field_path(lhs, lhs_path) && !lhs_path.empty()) {
            if (!is_expr_guard_preserving_for_lhs(rhs, lhs, ctor_def->getASTContext())) {
                llvm::SmallVector<unsigned, 2> rhs_params;
                collect_expr_params(rhs, rhs_params, false);
                for (unsigned idx : rhs_params) narrowed_params.insert(idx);
                for (const CtorParamPath& entry : field_paths) {
                    if (field_path_has_prefix(entry.path, lhs_path) ||
                        field_path_has_prefix(lhs_path, entry.path)) {
                        add_unique_path(overwritten_paths, entry);
                    }
                }
                return;
            }
            unsigned direct_param = 0;
            llvm::SmallVector<FieldStep, 4> direct_src;
            bool is_exchange_reset = false;
            const bool is_direct_param =
                extract_param_field_path(rhs, ctor_def, direct_param, direct_src) ||
                extract_std_exchange_param_path(rhs, ctor_def, direct_param, direct_src,
                                                is_exchange_reset);
            if (is_direct_param) {
                for (const CtorParamPath& entry : field_paths) {
                    if (field_path_has_prefix(entry.path, lhs_path) ||
                        field_path_has_prefix(lhs_path, entry.path)) {
                        if (entry.param_idx != direct_param || entry.src_path != direct_src) {
                            add_unique_path(overwritten_paths, entry);
                        }
                    }
                }
                if (is_exchange_reset && branch_depth == 0) {
                    add_unique_reset(reset_param_paths, CtorParamReset{direct_param, direct_src});
                }
                CtorParamPath assigned{direct_param, std::move(direct_src), lhs_path};
                add_unique_path(field_paths, assigned);
                add_unique_path(body_assigned_paths, assigned);
                return;
            }
            llvm::SmallVector<unsigned, 2> rhs_params;
            collect_expr_params(rhs, rhs_params, false);
            for (const CtorParamPath& entry : field_paths) {
                if (field_path_has_prefix(entry.path, lhs_path) ||
                    field_path_has_prefix(lhs_path, entry.path)) {
                    if (std::find(rhs_params.begin(), rhs_params.end(), entry.param_idx) ==
                        rhs_params.end()) {
                        add_unique_path(overwritten_paths, entry);
                    }
                }
            }
            for (unsigned idx : rhs_params) {
                CtorParamPath assigned{idx, {}, lhs_path};
                add_unique_path(field_paths, assigned);
                add_unique_path(body_assigned_paths, assigned);
            }
            return;
        }
        {
            unsigned lhs_param = 0;
            llvm::SmallVector<FieldStep, 4> lhs_param_path;
            if (extract_param_field_path(lhs, ctor_def, lhs_param, lhs_param_path)) {
                if (is_sentinel_reset_rhs(rhs)) {
                    if (branch_depth == 0) {
                        add_unique_reset(reset_param_paths,
                                         CtorParamReset{lhs_param, std::move(lhs_param_path)});
                    }
                    return;
                }
                if (is_expr_guard_preserving_for_lhs(rhs, lhs, ctor_def->getASTContext())) {
                    mark_consumed_expr(rhs, false);
                }
                return;
            }
        }
        // Assigning a parameter/field into external storage (global, *ptr, array, etc.) escapes it.
        if (is_expr_guard_preserving_for_lhs(rhs, lhs, ctor_def->getASTContext())) {
            mark_consumed_expr(rhs, false);
        }
    }

public:
    CtorBodyEffectAnalyzer(const CXXConstructorDecl* ctor_def,
                           const llvm::SmallVectorImpl<CtorParamPath>& init_paths,
                           std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& cache,
                           llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& active_ctors,
                           unsigned depth)
        : ctor_def(ctor_def),
          current_fn(ctor_def),
          cache(cache),
          active_ctors(active_ctors),
          depth(depth),
          field_paths(init_paths.begin(), init_paths.end()) {
        for (unsigned i = 0; i < ctor_def->getNumParams(); ++i) {
            if (const ParmVarDecl* pv = ctor_def->getParamDecl(i)) {
                local_param_map[pv].push_back(i);
            }
        }
    }

    const llvm::SmallDenseSet<unsigned, 4>& get_consumed_params() const { return consumed_params; }
    const llvm::SmallDenseSet<unsigned, 4>& get_opaque_params() const { return opaque_params; }
    const llvm::SmallDenseSet<unsigned, 4>& get_narrowed_params() const { return narrowed_params; }
    const llvm::SmallVectorImpl<CtorParamPath>& get_body_assigned_paths() const {
        return body_assigned_paths;
    }
    const llvm::SmallVectorImpl<CtorParamReset>& get_reset_param_paths() const {
        return reset_param_paths;
    }
    bool is_overwritten(const CtorParamPath& entry) const {
        return std::find(overwritten_paths.begin(), overwritten_paths.end(), entry) !=
               overwritten_paths.end();
    }

    bool traverse_compound_stmt_reachability(CompoundStmt* cs, bool initial_reachable) {
        if (!cs) return initial_reachable;
        const ASTContext& ctx = ctor_def->getASTContext();
        bool reachable = initial_reachable;
        for (Stmt* child : cs->body()) {
            if (!child) continue;
            if (!reachable) {
                if (!stmt_contains_jump_target(child)) continue;
                if (isa<LabelStmt>(child) || isa<SwitchCase>(child)) {
                    reachable = true;
                } else if (auto* inner_cs = dyn_cast<CompoundStmt>(child)) {
                    reachable = traverse_compound_stmt_reachability(inner_cs, false);
                    continue;
                } else {
                    reachable = true;
                }
            }
            TraverseStmt(child);
            if (stmt_definitely_exits(child, current_fn, ctx)) {
                reachable = false;
            }
        }
        return reachable;
    }

    void traverse_unreachable_stmt(Stmt* s) {
        if (!s || !stmt_contains_jump_target(s)) return;
        if (auto* cs = dyn_cast<CompoundStmt>(s)) {
            traverse_compound_stmt_reachability(cs, false);
            return;
        }
        TraverseStmt(s);
    }

    bool TraverseCompoundStmt(CompoundStmt* cs) {
        traverse_compound_stmt_reachability(cs, true);
        return true;
    }

    bool TraverseIfStmt(IfStmt* s) {
        if (!s) return true;
        const ASTContext& ctx = ctor_def->getASTContext();
        if (!s->isConsteval()) {
            if (Stmt* init = s->getInit()) TraverseStmt(init);
            if (VarDecl* cond_var = s->getConditionVariable()) TraverseDecl(cond_var);
            if (Expr* cond = s->getCond()) TraverseStmt(cond);
        }
        const ConstBranch branch = classify_if_stmt(s, current_fn, ctx);
        if (branch == ConstBranch::ThenOnly) {
            if (Stmt* th = s->getThen()) TraverseStmt(th);
            if (!s->isConstexpr() && !s->isConsteval()) {
                if (Stmt* el = s->getElse(); el && stmt_contains_jump_target(el)) {
                    ++branch_depth;
                    traverse_unreachable_stmt(el);
                    --branch_depth;
                }
            }
            return true;
        }
        if (branch == ConstBranch::ElseOnly) {
            if (!s->isConstexpr() && !s->isConsteval()) {
                if (Stmt* th = s->getThen(); th && stmt_contains_jump_target(th)) {
                    ++branch_depth;
                    traverse_unreachable_stmt(th);
                    --branch_depth;
                }
            }
            if (Stmt* el = s->getElse()) TraverseStmt(el);
            return true;
        }
        ++branch_depth;
        if (Stmt* th = s->getThen()) TraverseStmt(th);
        if (Stmt* el = s->getElse()) TraverseStmt(el);
        --branch_depth;
        return true;
    }
    bool TraverseConditionalOperator(ConditionalOperator* c) {
        if (!c) return true;
        const ASTContext& ctx = ctor_def->getASTContext();
        if (Expr* cond = c->getCond()) TraverseStmt(cond);
        bool cond_val = false;
        if (eval_const_bool_cond(c->getCond(), ctx, cond_val)) {
            if (Expr* taken = cond_val ? c->getTrueExpr() : c->getFalseExpr()) {
                TraverseStmt(taken);
            }
            return true;
        }
        ++branch_depth;
        if (Expr* t = c->getTrueExpr()) TraverseStmt(t);
        if (Expr* f = c->getFalseExpr()) TraverseStmt(f);
        --branch_depth;
        return true;
    }
    bool TraverseBinaryConditionalOperator(BinaryConditionalOperator* c) {
        if (!c) return true;
        const ASTContext& ctx = ctor_def->getASTContext();
        if (Expr* common = c->getCommon()) TraverseStmt(common);
        bool cond_val = false;
        if (eval_const_bool_cond(c->getCommon(), ctx, cond_val)) {
            if (!cond_val) {
                if (Expr* f = c->getFalseExpr()) TraverseStmt(f);
            }
            return true;
        }
        ++branch_depth;
        if (Expr* f = c->getFalseExpr()) TraverseStmt(f);
        --branch_depth;
        return true;
    }
    bool TraverseBinaryOperator(BinaryOperator* bin) {
        if (!bin) return true;
        if (bin->getOpcode() == BO_LAnd || bin->getOpcode() == BO_LOr) {
            const ASTContext& ctx = ctor_def->getASTContext();
            if (Expr* lhs = bin->getLHS()) TraverseStmt(lhs);
            bool lhs_val = false;
            if (eval_const_bool_cond(bin->getLHS(), ctx, lhs_val)) {
                const bool rhs_executed = (bin->getOpcode() == BO_LAnd) ? lhs_val : !lhs_val;
                if (rhs_executed) {
                    if (Expr* rhs = bin->getRHS()) TraverseStmt(rhs);
                }
                return true;
            }
            ++branch_depth;
            if (Expr* rhs = bin->getRHS()) TraverseStmt(rhs);
            --branch_depth;
            return true;
        }
        return RecursiveASTVisitor::TraverseBinaryOperator(bin);
    }
    bool TraverseWhileStmt(WhileStmt* s) {
        if (!s) return true;
        const ASTContext& ctx = ctor_def->getASTContext();
        if (VarDecl* cv = s->getConditionVariable()) TraverseDecl(cv);
        if (Expr* cond = s->getCond()) TraverseStmt(cond);
        bool cond_val = false;
        if (eval_const_bool_cond(s->getCond(), ctx, cond_val) && !cond_val) {
            if (Stmt* body = s->getBody(); body && stmt_contains_jump_target(body)) {
                ++branch_depth;
                traverse_unreachable_stmt(body);
                --branch_depth;
            }
            return true;
        }
        ++branch_depth;
        if (Stmt* body = s->getBody()) TraverseStmt(body);
        --branch_depth;
        return true;
    }
    bool TraverseForStmt(ForStmt* s) {
        if (!s) return true;
        const ASTContext& ctx = ctor_def->getASTContext();
        if (Stmt* init = s->getInit()) TraverseStmt(init);
        if (VarDecl* cv = s->getConditionVariable()) TraverseDecl(cv);
        if (Expr* cond = s->getCond()) TraverseStmt(cond);
        bool cond_val = false;
        if (s->getCond() && eval_const_bool_cond(s->getCond(), ctx, cond_val) && !cond_val) {
            if (Stmt* body = s->getBody(); body && stmt_contains_jump_target(body)) {
                ++branch_depth;
                traverse_unreachable_stmt(body);
                --branch_depth;
            }
            return true;
        }
        ++branch_depth;
        if (Stmt* body = s->getBody()) TraverseStmt(body);
        if (Expr* inc = s->getInc()) {
            if (!s->getBody() ||
                !(stmt_definitely_exits(s->getBody(), current_fn, ctx) &&
                  !stmt_contains_direct_continue(s->getBody(), current_fn, ctx))) {
                TraverseStmt(inc);
            }
        }
        --branch_depth;
        return true;
    }
    bool TraverseDoStmt(DoStmt* s) {
        if (!s) return true;
        const ASTContext& ctx = ctor_def->getASTContext();
        ++branch_depth;
        if (Stmt* body = s->getBody()) TraverseStmt(body);
        if (!s->getBody() ||
            !(stmt_definitely_exits(s->getBody(), current_fn, ctx) &&
              !stmt_contains_direct_continue(s->getBody(), current_fn, ctx))) {
            if (Expr* cond = s->getCond()) TraverseStmt(cond);
        }
        --branch_depth;
        return true;
    }
    bool TraverseSwitchStmt(SwitchStmt* s) {
        if (!s) return true;
        const ASTContext& ctx = ctor_def->getASTContext();
        if (Stmt* init = s->getInit()) TraverseStmt(init);
        if (VarDecl* cv = s->getConditionVariable()) TraverseDecl(cv);
        if (Expr* cond = s->getCond()) TraverseStmt(cond);
        llvm::APSInt cond_val;
        bool all_cases_eval = false;
        if (eval_const_int(s->getCond(), ctx, cond_val) && !stmt_contains_label(s->getBody())) {
            const SwitchCase* target =
                find_matching_switch_case(s, cond_val, ctx, all_cases_eval);
            if (all_cases_eval) {
                if (!target) return true;
                if (auto* cs = dyn_cast_or_null<CompoundStmt>(s->getBody())) {
                    bool found = false;
                    for (Stmt* child : cs->body()) {
                        const SwitchCase* cur = dyn_cast_or_null<SwitchCase>(child);
                        while (cur && cur != target) {
                            cur = dyn_cast_or_null<SwitchCase>(cur->getSubStmt());
                        }
                        if (cur == target) {
                            found = true;
                            break;
                        }
                    }
                    if (found) {
                        bool active = false;
                        bool bumped_branch = false;
                        for (Stmt* child : cs->body()) {
                            if (!child) continue;
                            if (!active) {
                                const SwitchCase* cur = dyn_cast<SwitchCase>(child);
                                while (cur && cur != target) {
                                    cur = dyn_cast_or_null<SwitchCase>(cur->getSubStmt());
                                }
                                if (cur != target) continue;
                                active = true;
                                if (Stmt* sub = const_cast<SwitchCase*>(target)->getSubStmt()) {
                                    TraverseStmt(sub);
                                    if (stmt_definitely_exits(sub, current_fn, ctx)) break;
                                    if (!bumped_branch &&
                                        stmt_contains_direct_break(sub, current_fn, ctx)) {
                                        ++branch_depth;
                                        bumped_branch = true;
                                    }
                                }
                                continue;
                            }
                            TraverseStmt(child);
                            if (stmt_definitely_exits(child, current_fn, ctx)) break;
                            if (!bumped_branch &&
                                stmt_contains_direct_break(child, current_fn, ctx)) {
                                ++branch_depth;
                                bumped_branch = true;
                            }
                        }
                        if (bumped_branch) --branch_depth;
                        return true;
                    }
                }
            }
        }
        ++branch_depth;
        if (auto* cs = dyn_cast_or_null<CompoundStmt>(s->getBody())) {
            traverse_compound_stmt_reachability(cs, false);
        } else if (Stmt* body = s->getBody()) {
            TraverseStmt(body);
        }
        --branch_depth;
        return true;
    }

    // Skip unevaluated operands (sizeof, decltype, noexcept, alignof, non-evaluated typeid).
    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
    bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
    bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
        if (e && !e->isPotentiallyEvaluated()) return true;
        return RecursiveASTVisitor::TraverseCXXTypeidExpr(e);
    }

    bool TraverseLambdaExpr(LambdaExpr* nested) {
        if (!nested) return true;
        auto cap_it = nested->capture_begin();
        auto init_it = nested->capture_init_begin();
        for (; cap_it != nested->capture_end() && init_it != nested->capture_init_end();
             ++cap_it, ++init_it) {
            const LambdaCapture& cap = *cap_it;
            const Expr* init = *init_it;
            if (!init) continue;
            if (cap.capturesVariable()) {
                llvm::SmallVector<unsigned, 2> pidxs;
                collect_expr_params(init, pidxs, false);
                if (!pidxs.empty()) {
                    if (cap.getCaptureKind() == LCK_ByCopy) {
                        for (unsigned idx : pidxs) consumed_params.insert(idx);
                    } else if (cap.getCaptureKind() == LCK_ByRef) {
                        if (const ValueDecl* inner_vd = cap.getCapturedVar()) {
                            for (unsigned idx : pidxs) add_unique(local_param_map[inner_vd], idx);
                        }
                    }
                    continue;
                }
            }
            TraverseStmt(const_cast<Expr*>(init));
        }
        const FunctionDecl* saved_fn = current_fn;
        current_fn = nested->getCallOperator();
        ++branch_depth;
        TraverseStmt(nested->getBody());
        --branch_depth;
        current_fn = saved_fn;
        return true;
    }

    bool VisitVarDecl(VarDecl* vd) {
        if (vd && vd->hasInit() && !isa<ParmVarDecl>(vd)) {
            llvm::SmallVector<unsigned, 2> pidxs;
            collect_expr_params(vd->getInit(), pidxs, false);
            for (unsigned idx : pidxs) add_unique(local_param_map[vd], idx);
        }
        return true;
    }

    bool VisitBinaryOperator(BinaryOperator* bin) {
        if (bin && bin->getOpcode() == BO_Assign) {
            handle_assign(bin->getLHS(), bin->getRHS());
        }
        return true;
    }

    bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr* op) {
        if (op && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            handle_assign(op->getArg(0), op->getArg(1));
        }
        return true;
    }

    bool VisitCallExpr(CallExpr* call) {
        if (!call || is_std_move_or_forward(call)) return true;
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
            llvm::SmallVector<FieldStep, 4> recv_path;
            if (extract_this_field_path(mcall->getImplicitObjectArgument(), recv_path)) {
                llvm::SmallVector<unsigned, 4> affected;
                collect_params_for_this_path(recv_path, affected);
                for (unsigned idx : affected) consumed_params.insert(idx);
            }
        }
        const FunctionDecl* callee = call->getDirectCallee();
        if (!callee) {
            for (const Expr* arg : call->arguments()) {
                mark_consumed_expr(arg, true);
            }
            return true;
        }
        if ((!builtin_release_kind(callee).empty() || is_fd_taking_wrapper(callee)) &&
            call->getNumArgs() >= 1) {
            mark_consumed_expr(call->getArg(0), false);
        }
        if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
            mark_consumed_expr(call->getArg(2), false);
        }
        if (is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
            mark_consumed_expr(call->getArg(1), false);
        }
        const unsigned offset = call_arg_offset(call, callee);
        for (unsigned p = 0; p < callee->getNumParams() && (p + offset) < call->getNumArgs(); ++p) {
            const Expr* arg = call->getArg(p + offset);
            const Expr* stripped = strip_wrappers(arg);
            if (!find_param_annotation(callee, p, kReleasePrefix).empty() ||
                !find_param_annotation(callee, p, kEscapePrefix).empty()) {
                mark_consumed_expr(arg, true);
                continue;
            }
            if (isa_and_nonnull<CXXThisExpr>(stripped)) {
                llvm::SmallVector<unsigned, 4> affected;
                collect_params_for_this_path({}, affected);
                for (unsigned idx : affected) consumed_params.insert(idx);
                continue;
            }
            if (const auto* un = dyn_cast_or_null<UnaryOperator>(stripped);
                un && un->getOpcode() == UO_AddrOf) {
                mark_consumed_expr(arg, true);
                continue;
            }
            const QualType pt = callee->getParamDecl(p)->getType();
            if ((pt->isLValueReferenceType() && !pt.getNonReferenceType().isConstQualified()) ||
                pt->isRValueReferenceType()) {
                mark_consumed_expr(arg, false);
                continue;
            }
            if (!is_known_non_releasing_io(callee)) {
                llvm::SmallVector<unsigned, 2> pidxs;
                collect_expr_params(arg, pidxs, false);
                for (unsigned idx : pidxs) opaque_params.insert(idx);
            }
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
            op && op->getOperator() == OO_Call) {
            for (unsigned a = 1; a < op->getNumArgs(); ++a) {
                mark_consumed_expr(op->getArg(a), true);
            }
        }
        return true;
    }

    bool VisitCXXConstructExpr(CXXConstructExpr* ctor) {
        if (!ctor) return true;
        const CXXConstructorDecl* decl = ctor->getConstructor();
        const bool raii = decl && is_raii_class(decl->getParent());
        const CtorParamSummary* inner_sum = nullptr;
        if (!raii && decl && !is_fieldwise_identity_copy_or_move_ctor(decl)) {
            inner_sum = &summarize_ctor_params_impl(decl, cache, active_ctors, depth + 1);
        }
        for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
            const bool annotated =
                decl && (!find_param_annotation(decl, i, kReleasePrefix).empty() ||
                         !find_param_annotation(decl, i, kEscapePrefix).empty());
            if (raii || annotated || (inner_sum && inner_sum->is_param_consumed(i))) {
                mark_consumed_expr(ctor->getArg(i), annotated);
            }
        }
        return true;
    }

    void visit_aggregate_init(const Expr* raw_expr) {
        AggregateInitInfo agg;
        if (!get_aggregate_init_info(raw_expr, agg)) return;
        const CXXRecordDecl* rec = !agg.type.isNull() ? agg.type->getAsCXXRecordDecl() : nullptr;
        if (is_raii_class(rec) || (!agg.type.isNull() && agg.type->isArrayType())) {
            for (const Expr* init : agg.inits) {
                mark_consumed_expr(init, false);
            }
        }
    }

    bool VisitInitListExpr(InitListExpr* init_list) {
        if (init_list) visit_aggregate_init(init_list);
        return true;
    }

    bool VisitCXXParenListInitExpr(CXXParenListInitExpr* paren_init) {
        if (paren_init) visit_aggregate_init(paren_init);
        return true;
    }
};

const CtorParamSummary& summarize_ctor_params_impl(
    const CXXConstructorDecl* decl,
    std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& cache,
    llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& active_ctors,
    unsigned depth) {
    static const CtorParamSummary kEmptySummary;
    if (!decl || is_raii_class(decl->getParent()) || depth > 6) return kEmptySummary;
    if (auto it = cache.find(decl); it != cache.end()) return it->second;
    if (!active_ctors.insert(decl).second) return kEmptySummary;

    CtorParamSummary summary;
    const auto* def = dyn_cast_or_null<CXXConstructorDecl>(decl->getDefinition());
    if (is_ctor_defaulted(decl) && (!def || def->inits().empty())) {
        summary.has_definition = true;
    } else if (def) {
        summary.has_definition = true;
        llvm::SmallVector<CtorParamPath, 4> raw_paths;
        llvm::SmallVector<CtorParamReset, 4> raw_resets;
        llvm::SmallDenseSet<unsigned, 4> consumed_params;
        llvm::SmallDenseSet<unsigned, 4> opaque_params;
        llvm::SmallDenseSet<unsigned, 4> narrowed_params;
        llvm::SmallVector<FieldStep, 4> cur_path;
        for (const CXXCtorInitializer* init : def->inits()) {
            if (!init) continue;
            if (init->isAnyMemberInitializer()) {
                if (const FieldDecl* field = init->getAnyMember()) {
                    cur_path.push_back(FieldStep{field, -1});
                    collect_param_paths_from_expr(init->getInit(), def, cur_path, raw_paths,
                                                  raw_resets, consumed_params, opaque_params,
                                                  narrowed_params, cache, active_ctors, depth + 1);
                    cur_path.pop_back();
                }
            } else if (init->isBaseInitializer() || init->isDelegatingInitializer()) {
                collect_param_paths_from_expr(init->getInit(), def, cur_path, raw_paths, raw_resets,
                                              consumed_params, opaque_params, narrowed_params,
                                              cache, active_ctors, depth + 1);
            }
        }

        if (!ctor_has_trivial_empty_body(def) && def->getBody()) {
            CtorBodyEffectAnalyzer analyzer(def, raw_paths, cache, active_ctors, depth);
            analyzer.TraverseStmt(def->getBody());
            for (unsigned idx : analyzer.get_consumed_params()) {
                consumed_params.insert(idx);
            }
            for (unsigned idx : analyzer.get_opaque_params()) {
                opaque_params.insert(idx);
            }
            for (unsigned idx : analyzer.get_narrowed_params()) {
                narrowed_params.insert(idx);
            }
            for (const CtorParamReset& r : analyzer.get_reset_param_paths()) {
                if (std::find(raw_resets.begin(), raw_resets.end(), r) == raw_resets.end()) {
                    raw_resets.push_back(r);
                }
            }
            for (const CtorParamPath& entry : raw_paths) {
                if (!consumed_params.count(entry.param_idx) &&
                    !opaque_params.count(entry.param_idx) && !analyzer.is_overwritten(entry)) {
                    if (std::find(summary.surviving_param_paths.begin(),
                                  summary.surviving_param_paths.end(),
                                  entry) == summary.surviving_param_paths.end()) {
                        summary.surviving_param_paths.push_back(entry);
                    }
                }
            }
            for (const CtorParamPath& entry : analyzer.get_body_assigned_paths()) {
                if (!consumed_params.count(entry.param_idx) &&
                    !opaque_params.count(entry.param_idx) && !analyzer.is_overwritten(entry)) {
                    if (std::find(summary.surviving_param_paths.begin(),
                                  summary.surviving_param_paths.end(),
                                  entry) == summary.surviving_param_paths.end()) {
                        summary.surviving_param_paths.push_back(entry);
                    }
                }
            }
        } else {
            for (const CtorParamPath& entry : raw_paths) {
                if (!consumed_params.count(entry.param_idx) &&
                    !opaque_params.count(entry.param_idx)) {
                    if (std::find(summary.surviving_param_paths.begin(),
                                  summary.surviving_param_paths.end(),
                                  entry) == summary.surviving_param_paths.end()) {
                        summary.surviving_param_paths.push_back(entry);
                    }
                }
            }
        }

        for (const CtorParamReset& r : raw_resets) {
            if (!consumed_params.count(r.param_idx) && !opaque_params.count(r.param_idx)) {
                summary.reset_param_paths.push_back(r);
            }
        }
        for (unsigned idx : consumed_params) summary.consumed_params.push_back(idx);
        for (unsigned idx : opaque_params) {
            if (!consumed_params.count(idx)) summary.opaque_params.push_back(idx);
        }
        for (unsigned idx : narrowed_params) {
            if (!consumed_params.count(idx) && !opaque_params.count(idx)) {
                summary.narrowed_params.push_back(idx);
            }
        }
    }

    active_ctors.erase(decl);
    auto [it, _] = cache.try_emplace(decl, std::move(summary));
    return it->second;
}

const CtorParamSummary& summarize_ctor_params(
    const CXXConstructorDecl* decl,
    std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& cache) {
    llvm::SmallPtrSet<const CXXConstructorDecl*, 8> active_ctors;
    return summarize_ctor_params_impl(decl, cache, active_ctors, 0);
}

// Pre-collect acquirer CallExprs whose return value is consumed (not discarded).
class ConsumedAcquirerCollector : public RecursiveASTVisitor<ConsumedAcquirerCollector> {
    ASTContext& context;
    const FunctionDecl* fn;
    SlotPool& slots;
    std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& ctor_param_cache;
    llvm::DenseSet<const CallExpr*>& consumed;
    llvm::DenseSet<const Stmt*>& consumed_inits;
    llvm::DenseMap<const CXXConstructExpr*, llvm::SmallVector<const FieldDecl*, 2>>&
        consumed_ctor_fields;
    llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>>& consumed_agg_fields;
    llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo>& dmi_parents;
    llvm::DenseSet<const Stmt*>& release_arg_commas;
    const llvm::DenseSet<const Stmt*>& unevaluated;

    void mark_release_arg_commas(const Expr* expr, bool allow_diff_cond_branches = false) {
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true);
        if (!expr || unevaluated.count(expr)) return;
        if (isa<DeclRefExpr>(expr)) {
            release_arg_commas.insert(expr);
            return;
        }
        if (const auto* un = dyn_cast<UnaryOperator>(expr); un && un->isPostfix()) {
            release_arg_commas.insert(un);
            mark_release_arg_commas(un->getSubExpr(), allow_diff_cond_branches);
            return;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && is_postfix_inc_dec_op(op)) {
            release_arg_commas.insert(op);
            mark_release_arg_commas(op->getArg(0), allow_diff_cond_branches);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr); bin && bin->getOpcode() == BO_Comma) {
            release_arg_commas.insert(bin);
            mark_release_arg_commas(bin->getRHS(), allow_diff_cond_branches);
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            mark_release_arg_commas(sel, allow_diff_cond_branches);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            if (allow_diff_cond_branches) {
                mark_release_arg_commas(cond->getTrueExpr(), true);
                mark_release_arg_commas(cond->getFalseExpr(), true);
                return;
            }
            const Slot* t = extract_result_slot(cond->getTrueExpr(), fn, slots);
            const Slot* f = extract_result_slot(cond->getFalseExpr(), fn, slots);
            if (t && t == f) {
                mark_release_arg_commas(cond->getTrueExpr());
                mark_release_arg_commas(cond->getFalseExpr());
            }
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            if (allow_diff_cond_branches) {
                mark_release_arg_commas(bcond->getCommon(), true);
                mark_release_arg_commas(bcond->getFalseExpr(), true);
                return;
            }
            const Slot* t = extract_result_slot(bcond->getCommon(), fn, slots);
            const Slot* f = extract_result_slot(bcond->getFalseExpr(), fn, slots);
            if (t && t == f) {
                mark_release_arg_commas(bcond->getCommon());
                mark_release_arg_commas(bcond->getFalseExpr());
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent()) && ctor->getNumArgs() == 1 &&
                is_fieldwise_identity_copy_or_move_ctor(decl)) {
                mark_release_arg_commas(ctor->getArg(0), allow_diff_cond_branches);
            }
            return;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
            if (!mem->isArrow()) {
                release_arg_commas.insert(mem);
                mark_release_arg_commas(mem->getBase(), allow_diff_cond_branches);
                return;
            }
            llvm::SmallVector<FieldStep, 4> this_path;
            if (extract_this_field_path(mem, this_path) && !this_path.empty()) {
                release_arg_commas.insert(mem);
                return;
            }
        }
    }

    void mark_iter_swap_arg_commas(const Expr* expr) {
        expr = strip_wrappers(expr);
        if (!expr || unevaluated.count(expr)) return;
        if (const auto* bin = dyn_cast<BinaryOperator>(expr); bin && bin->getOpcode() == BO_Comma) {
            release_arg_commas.insert(bin);
            mark_iter_swap_arg_commas(bin->getRHS());
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            mark_iter_swap_arg_commas(sel);
            return;
        }
        if (const auto* un = dyn_cast<UnaryOperator>(expr); un && un->getOpcode() == UO_AddrOf) {
            mark_release_arg_commas(un->getSubExpr(), /*allow_diff_cond_branches=*/true);
        }
    }

    // Mark bare handle-value leaves discarded directly by a void cast (including beneath
    // comma, ternary, or nested casts) so CFG evaluation does not emit false use-after-close
    // when Clang emits subexpressions as standalone CFGStmts before the enclosing void cast.
    void mark_void_discarded_leaves(const Expr* expr) {
        expr = strip_wrappers(expr);
        if (!expr || unevaluated.count(expr)) return;
        if (isa<DeclRefExpr>(expr)) {
            release_arg_commas.insert(expr);
            return;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
            if (!mem->isArrow() && extract_direct_slot(mem, fn, slots)) {
                release_arg_commas.insert(mem);
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr); bin && bin->getOpcode() == BO_Comma) {
            mark_void_discarded_leaves(bin->getLHS());
            mark_void_discarded_leaves(bin->getRHS());
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            mark_void_discarded_leaves(sel);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            mark_void_discarded_leaves(cond->getTrueExpr());
            mark_void_discarded_leaves(cond->getFalseExpr());
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            mark_void_discarded_leaves(bcond->getCommon());
            mark_void_discarded_leaves(bcond->getFalseExpr());
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            mark_void_discarded_leaves(cast_expr->getSubExpr());
            return;
        }
    }

    bool mark_consumed_temp_member(const Expr* base, const FieldDecl* field, unsigned depth = 0) {
        if (!base || !field || depth > 6) return false;
        base = unwrap_identity_preserving_casts(base, context, /*unwrap_explicit=*/true);
        if (!base) return false;
        if (const auto* bin = dyn_cast<BinaryOperator>(base); bin && bin->getOpcode() == BO_Comma) {
            return mark_consumed_temp_member(bin->getRHS(), field, depth + 1);
        }
        if (const Expr* sel = resolve_const_conditional_branch(base, context)) {
            return mark_consumed_temp_member(sel, field, depth + 1);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(base)) {
            const bool t = mark_consumed_temp_member(cond->getTrueExpr(), field, depth + 1);
            const bool f = mark_consumed_temp_member(cond->getFalseExpr(), field, depth + 1);
            return t || f;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(base)) {
            const bool t = mark_consumed_temp_member(bcond->getCommon(), field, depth + 1);
            const bool f = mark_consumed_temp_member(bcond->getFalseExpr(), field, depth + 1);
            return t || f;
        }
        if (const auto* call = dyn_cast<CallExpr>(base); call && is_std_exchange(call)) {
            consumed.insert(call);
            return true;
        }
        if (const auto* inner_mem = dyn_cast<MemberExpr>(base);
            inner_mem && !inner_mem->isArrow()) {
            const Expr* cur = inner_mem->getBase();
            unsigned d = depth;
            while (cur && d < 8) {
                cur = strip_wrappers(cur);
                if (const auto* c = dyn_cast_or_null<CallExpr>(cur); c && is_std_exchange(c)) {
                    consumed.insert(c);
                    return true;
                }
                if (const auto* m = dyn_cast_or_null<MemberExpr>(cur); m && !m->isArrow()) {
                    cur = m->getBase();
                    ++d;
                    continue;
                }
                break;
            }
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(base, agg)) {
            if (const RecordDecl* rd =
                    !agg.type.isNull() ? agg.type->getAsRecordDecl() : nullptr) {
                if (rd->isUnion()) {
                    if (resolve_union_init_field(rd, agg) == field && !agg.inits.empty()) {
                        consumed_agg_fields[agg.expr].push_back(field);
                        mark_consumed_expr(agg.inits[0]);
                        return true;
                    }
                    return false;
                }
                unsigned idx = 0;
                bool matched = false;
                if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
                    const unsigned num_bases = cxx->getNumBases();
                    for (; idx < num_bases && idx < agg.inits.size(); ++idx) {
                        if (mark_consumed_temp_member(agg.inits[idx], field, depth + 1)) {
                            consumed_agg_fields[agg.expr].push_back(field);
                            matched = true;
                        }
                    }
                }
                if (matched) return true;
                auto field_it = rd->field_begin();
                for (; idx < agg.inits.size(); ++idx) {
                    while (field_it != rd->field_end() && field_it->isUnnamedBitField()) {
                        ++field_it;
                    }
                    const FieldDecl* f = (field_it != rd->field_end()) ? *field_it++ : nullptr;
                    if (f == field) {
                        consumed_agg_fields[agg.expr].push_back(field);
                        mark_consumed_expr(agg.inits[idx]);
                        return true;
                    }
                }
            }
            return false;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(base)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent())) {
                if (is_fieldwise_identity_copy_or_move_ctor(decl) && ctor->getNumArgs() == 1) {
                    return mark_consumed_temp_member(ctor->getArg(0), field, depth + 1);
                }
                consumed_ctor_fields[ctor].push_back(field);
                return true;
            }
            return false;
        }
        return false;
    }

    void record_agg_dmi_parents(const Expr* raw_expr, unsigned depth = 0) {
        if (!raw_expr || depth > 8 || unevaluated.count(raw_expr)) return;
        AggregateInitInfo agg;
        if (!get_aggregate_init_info(raw_expr, agg)) return;
        const CXXRecordDecl* rec = !agg.type.isNull() ? agg.type->getAsCXXRecordDecl() : nullptr;
        const bool escapes = is_raii_class(rec) || (!agg.type.isNull() && agg.type->isArrayType());
        if (escapes) {
            consumed_inits.insert(agg.expr);
            for (const Expr* init : agg.inits) mark_consumed_expr(init);
            if (agg.array_filler) mark_consumed_expr(agg.array_filler);
        }
        bool has_direct_dmi = false;
        if (const RecordDecl* rd = !agg.type.isNull() ? agg.type->getAsRecordDecl() : nullptr) {
            if (rd->isUnion()) {
                if (const FieldDecl* uf = resolve_union_init_field(rd, agg);
                    uf && !agg.inits.empty()) {
                    if (const auto* die =
                            dyn_cast_or_null<CXXDefaultInitExpr>(strip_wrappers(agg.inits[0]))) {
                        dmi_parents[die] = DmiParentInfo{agg.expr, 0, uf};
                        has_direct_dmi = true;
                    }
                }
            } else {
                unsigned idx = 0;
                if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
                    const unsigned num_bases = cxx->getNumBases();
                    for (; idx < num_bases && idx < agg.inits.size(); ++idx) {
                        if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(
                                strip_wrappers(agg.inits[idx]))) {
                            dmi_parents[die] = DmiParentInfo{agg.expr, idx, nullptr};
                            has_direct_dmi = true;
                        }
                    }
                }
                auto field_it = rd->field_begin();
                for (; idx < agg.inits.size(); ++idx) {
                    while (field_it != rd->field_end() && field_it->isUnnamedBitField()) {
                        ++field_it;
                    }
                    const FieldDecl* field = (field_it != rd->field_end()) ? *field_it++ : nullptr;
                    if (!field) continue;
                    if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(
                            strip_wrappers(agg.inits[idx]))) {
                        dmi_parents[die] = DmiParentInfo{agg.expr, idx, field};
                        has_direct_dmi = true;
                    }
                }
            }
            if (has_direct_dmi && !escapes) {
                // Element values are consumed into `agg`'s temporary init object; if `agg` itself
                // is discarded, any still-open unextracted fields are diagnosed on retirement.
                for (unsigned i = 0; i < agg.inits.size(); ++i) {
                    if (const FieldDecl* field = resolve_agg_init_elem_field(agg, i)) {
                        mark_consumed_expr_for_field(agg.inits[i], field);
                    } else {
                        mark_consumed_expr(agg.inits[i]);
                    }
                }
            }
        }
        // Semantic InitListExpr children (implicit nested aggregate inits, array_filler) are not
        // always visited by RecursiveASTVisitor when a syntactic form exists.
        for (const Expr* init : agg.inits) {
            if (const Expr* stripped = strip_wrappers(init)) {
                if (isa<InitListExpr>(stripped) || isa<CXXParenListInitExpr>(stripped)) {
                    record_agg_dmi_parents(stripped, depth + 1);
                }
            }
        }
        if (agg.array_filler) {
            if (const Expr* stripped = strip_wrappers(agg.array_filler)) {
                if (isa<InitListExpr>(stripped) || isa<CXXParenListInitExpr>(stripped)) {
                    record_agg_dmi_parents(stripped, depth + 1);
                }
            }
        }
    }

    // Defer consumption checking of `std::exchange` / postfix inc/dec results across casts or
    // bit-field writes (e.g. `close(std::exchange(wide, -1))` or `h.fd = std::exchange(wide, -1)`)
    // to CFG analysis, which has `origin_type` and reports unretired open exchange slots at exit.
    void mark_deferred_exchange_expr(const Expr* raw) {
        const Expr* cur = raw;
        while (cur) {
            cur = strip_wrappers(cur);
            if (!cur) break;
            if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(cur);
                cast_expr && !cast_expr->getType()->isVoidType() &&
                !is_boolean_converting_cast(cast_expr)) {
                cur = cast_expr->getSubExpr();
                continue;
            }
            break;
        }
        if (const auto* call = dyn_cast_or_null<CallExpr>(cur); call && is_std_exchange(call)) {
            consumed.insert(call);
        } else if (is_postfix_inc_dec_op(cur)) {
            consumed_inits.insert(cur);
        }
    }

public:
    void mark_consumed_expr_for_field(const Expr* expr,
                                      const FieldDecl* dst_field,
                                      unsigned depth = 0) {
        if (!expr || depth > 8) return;
        if (!dst_field || !dst_field->isBitField()) {
            mark_consumed_expr(expr);
            return;
        }
        const Expr* unwrapped =
            unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true);
        if (!unwrapped) {
            mark_deferred_exchange_expr(expr);
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(unwrapped, context)) {
            mark_consumed_expr_for_field(sel, dst_field, depth + 1);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(unwrapped)) {
            mark_consumed_expr_for_field(cond->getTrueExpr(), dst_field, depth + 1);
            mark_consumed_expr_for_field(cond->getFalseExpr(), dst_field, depth + 1);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(unwrapped)) {
            mark_consumed_expr_for_field(bcond->getCommon(), dst_field, depth + 1);
            mark_consumed_expr_for_field(bcond->getFalseExpr(), dst_field, depth + 1);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(unwrapped);
            bin && bin->getOpcode() == BO_Comma) {
            mark_consumed_expr_for_field(bin->getRHS(), dst_field, depth + 1);
            return;
        }
        const FieldDecl* src_field = unwrapped->getSourceBitField();
        if (!is_guard_preserving_field_write(dst_field, unwrapped->getType(), context, src_field)) {
            mark_deferred_exchange_expr(expr);
            return;
        }
        mark_consumed_expr(unwrapped);
    }

    void mark_consumed_expr_for_lhs(const Expr* expr, const Expr* lhs, unsigned depth = 0) {
        if (!expr || depth > 8) return;
        if (!lhs) {
            mark_consumed_expr(expr);
            return;
        }
        const Expr* stripped_lhs = strip_wrappers(lhs);
        if (!stripped_lhs || !stripped_lhs->refersToBitField()) {
            mark_consumed_expr(expr);
            return;
        }
        const Expr* unwrapped =
            unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true);
        if (!unwrapped) {
            mark_deferred_exchange_expr(expr);
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(unwrapped, context)) {
            mark_consumed_expr_for_lhs(sel, lhs, depth + 1);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(unwrapped)) {
            mark_consumed_expr_for_lhs(cond->getTrueExpr(), lhs, depth + 1);
            mark_consumed_expr_for_lhs(cond->getFalseExpr(), lhs, depth + 1);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(unwrapped)) {
            mark_consumed_expr_for_lhs(bcond->getCommon(), lhs, depth + 1);
            mark_consumed_expr_for_lhs(bcond->getFalseExpr(), lhs, depth + 1);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(unwrapped);
            bin && bin->getOpcode() == BO_Comma) {
            mark_consumed_expr_for_lhs(bin->getRHS(), lhs, depth + 1);
            return;
        }
        const FieldDecl* src_field = unwrapped->getSourceBitField();
        if (!is_guard_preserving_lhs_write(lhs, unwrapped->getType(), context, src_field)) {
            mark_deferred_exchange_expr(expr);
            return;
        }
        mark_consumed_expr(unwrapped);
    }

    void mark_consumed_expr(const Expr* expr) {
        const Expr* raw = expr;
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true);
        if (!expr) {
            mark_deferred_exchange_expr(raw);
            return;
        }
        if (is_postfix_inc_dec_op(expr)) {
            consumed_inits.insert(expr);
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (!acquire_return_kind(call, context).empty() ||
                is_freopen_fn(call->getDirectCallee()) ||
                is_signalfd_fn(call->getDirectCallee()) ||
                is_std_exchange(call)) {
                consumed.insert(call);
            }
            return;
        }
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(expr)) {
            consumed_inits.insert(die);
            return;
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(expr)) {
            consumed_inits.insert(dae);
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            mark_consumed_expr(sel);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            mark_consumed_expr(cond->getTrueExpr());
            mark_consumed_expr(cond->getFalseExpr());
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            mark_consumed_expr(bcond->getCommon());
            mark_consumed_expr(bcond->getFalseExpr());
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                mark_consumed_expr(bin->getRHS());
            } else if (bin->getOpcode() == BO_Assign) {
                mark_consumed_expr_for_lhs(bin->getRHS(), bin->getLHS());
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            consumed_inits.insert(ctor);
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent()) &&
                !is_fieldwise_identity_copy_or_move_ctor(decl)) {
                const CtorParamSummary& summary = summarize_ctor_params(decl, ctor_param_cache);
                if (summary.has_definition) {
                    const bool allow_synthetic =
                        ctor_has_trivial_empty_body(decl) && !decl->isCopyOrMoveConstructor();
                    for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                        const Expr* arg = ctor->getArg(i);
                        const bool is_rel = !find_param_annotation(decl, i, kReleasePrefix).empty();
                        const bool is_esc = !find_param_annotation(decl, i, kEscapePrefix).empty();
                        bool mapped = is_rel || is_esc || summary.is_param_consumed(i) ||
                                      summary.is_param_opaque(i) || allow_synthetic;
                        if (!mapped) {
                            for (const CtorParamPath& entry : summary.surviving_param_paths) {
                                if (entry.param_idx == i) {
                                    mapped = true;
                                    break;
                                }
                            }
                        }
                        if (mapped || !summary.is_param_narrowed(i)) {
                            mark_consumed_expr(arg);
                        } else {
                            mark_deferred_exchange_expr(arg);
                        }
                    }
                    return;
                }
            }
            for (const Expr* arg : ctor->arguments()) mark_consumed_expr(arg);
            return;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(expr, agg)) {
            consumed_inits.insert(agg.expr);
            for (unsigned i = 0; i < agg.inits.size(); ++i) {
                if (const FieldDecl* field = resolve_agg_init_elem_field(agg, i)) {
                    mark_consumed_expr_for_field(agg.inits[i], field);
                } else {
                    mark_consumed_expr(agg.inits[i]);
                }
            }
            if (agg.array_filler) mark_consumed_expr(agg.array_filler);
            return;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
            if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
                mark_consumed_temp_member(mem->getBase(), field);
            }
            return;
        }
    }

    ConsumedAcquirerCollector(
        ASTContext& context,
        const FunctionDecl* fn,
        SlotPool& slots,
        std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& ctor_param_cache,
        llvm::DenseSet<const CallExpr*>& consumed,
        llvm::DenseSet<const Stmt*>& consumed_inits,
        llvm::DenseMap<const CXXConstructExpr*, llvm::SmallVector<const FieldDecl*, 2>>&
            consumed_ctor_fields,
        llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>>& consumed_agg_fields,
        llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo>& dmi_parents,
        llvm::DenseSet<const Stmt*>& release_arg_commas,
        const llvm::DenseSet<const Stmt*>& unevaluated)
        : context(context),
          fn(fn),
          slots(slots),
          ctor_param_cache(ctor_param_cache),
          consumed(consumed),
          consumed_inits(consumed_inits),
          consumed_ctor_fields(consumed_ctor_fields),
          consumed_agg_fields(consumed_agg_fields),
          dmi_parents(dmi_parents),
          release_arg_commas(release_arg_commas),
          unevaluated(unevaluated) {}

    bool VisitCXXNewExpr(CXXNewExpr* ne) {
        if (ne && !unevaluated.count(ne) && ne->hasInitializer()) {
            mark_consumed_expr(ne->getInitializer());
        }
        return true;
    }

    bool TraverseLambdaExpr(LambdaExpr* lam) {
        if (!lam) return true;
        for (Expr* init : lam->capture_inits()) {
            mark_consumed_expr(init);
        }
        return true;
    }

    bool VisitVarDecl(VarDecl* vd) {
        if (vd && vd->hasInit() && !unevaluated.count(vd->getInit())) {
            mark_consumed_expr(vd->getInit());
        }
        return true;
    }

    bool VisitBinaryOperator(BinaryOperator* op) {
        if (op && !unevaluated.count(op) && op->getOpcode() == BO_Assign) {
            mark_consumed_expr_for_lhs(op->getRHS(), op->getLHS());
        }
        return true;
    }

    bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr* op) {
        if (op && !unevaluated.count(op) && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            mark_consumed_expr(op->getArg(1));
        }
        return true;
    }

    bool VisitExplicitCastExpr(ExplicitCastExpr* cast_expr) {
        if (cast_expr && !unevaluated.count(cast_expr) && cast_expr->getType()->isVoidType()) {
            mark_void_discarded_leaves(cast_expr->getSubExpr());
        }
        return true;
    }

    bool VisitImplicitCastExpr(ImplicitCastExpr* cast_expr) {
        if (cast_expr && !unevaluated.count(cast_expr) &&
            (cast_expr->getCastKind() == CK_ToVoid || cast_expr->getType()->isVoidType())) {
            mark_void_discarded_leaves(cast_expr->getSubExpr());
        }
        return true;
    }

    bool VisitReturnStmt(ReturnStmt* ret) {
        if (ret && ret->getRetValue() && !unevaluated.count(ret)) {
            mark_consumed_expr(ret->getRetValue());
        }
        return true;
    }

    bool VisitCXXConstructExpr(CXXConstructExpr* ctor) {
        if (!ctor || unevaluated.count(ctor)) return true;
        const CXXConstructorDecl* decl = ctor->getConstructor();
        if (!decl) return true;
        if (is_raii_class(decl->getParent())) {
            for (const Expr* arg : ctor->arguments()) mark_consumed_expr(arg);
        } else {
            const CtorParamSummary* summary =
                is_fieldwise_identity_copy_or_move_ctor(decl)
                    ? nullptr
                    : &summarize_ctor_params(decl, ctor_param_cache);
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const bool is_rel = !find_param_annotation(decl, i, kReleasePrefix).empty();
                const bool is_esc = !find_param_annotation(decl, i, kEscapePrefix).empty();
                if (is_rel) mark_release_arg_commas(ctor->getArg(i));
                if (is_esc || is_rel || (summary && summary->is_param_consumed(i))) {
                    mark_consumed_expr(ctor->getArg(i));
                }
            }
        }
        return true;
    }

    bool VisitInitListExpr(InitListExpr* init_list) {
        if (init_list) record_agg_dmi_parents(init_list);
        return true;
    }

    bool VisitCXXParenListInitExpr(CXXParenListInitExpr* paren_init) {
        if (paren_init) record_agg_dmi_parents(paren_init);
        return true;
    }

    bool VisitCallExpr(CallExpr* call) {
        if (!call || unevaluated.count(call)) return true;
        if (is_std_exchange(call)) {
            const QualType dst_ty = call->getArg(0)->getType().getNonReferenceType();
            const QualType src_ty = call->getArg(1)->getType().getNonReferenceType();
            const bool scalar_narrow =
                !dst_ty.isNull() && !src_ty.isNull() &&
                (dst_ty->isArithmeticType() || dst_ty->isPointerType()) &&
                !is_guard_preserving_type_conversion(src_ty, dst_ty, context);
            if (!scalar_narrow) {
                mark_consumed_expr(call->getArg(1));
            }
            mark_release_arg_commas(call->getArg(0));
            return true;
        }
        SwapCallInfo swap_info;
        if (classify_swap_call(call, swap_info)) {
            if (swap_info.is_iter_swap) {
                mark_iter_swap_arg_commas(swap_info.arg0);
                mark_iter_swap_arg_commas(swap_info.arg1);
            } else {
                mark_release_arg_commas(swap_info.arg0, /*allow_diff_cond_branches=*/true);
                mark_release_arg_commas(swap_info.arg1, /*allow_diff_cond_branches=*/true);
            }
            return true;
        }
        const FunctionDecl* callee = call->getDirectCallee();
        if (!callee) return true;
        if (!builtin_release_kind(callee).empty() && call->getNumArgs() >= 1) {
            mark_consumed_expr(call->getArg(0));
            mark_release_arg_commas(call->getArg(0));
        }
        if (is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
            mark_release_arg_commas(call->getArg(1));
        }
        if (is_fd_taking_wrapper(callee) && call->getNumArgs() >= 1) {
            mark_consumed_expr(call->getArg(0));
        }
        if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
            mark_consumed_expr(call->getArg(2));
        }
        const unsigned offset = call_arg_offset(call, callee);
        for (unsigned p = 0; p < callee->getNumParams() && (p + offset) < call->getNumArgs(); ++p) {
            const bool is_rel = !find_param_annotation(callee, p, kReleasePrefix).empty();
            const bool is_esc = !find_param_annotation(callee, p, kEscapePrefix).empty();
            if (is_rel) mark_release_arg_commas(call->getArg(p + offset));
            if (is_rel || is_esc) {
                mark_consumed_expr(call->getArg(p + offset));
            }
        }
        return true;
    }
};

// Pre-collect branch expressions inside ConditionalOperators that feed an escaping context
// (ReturnStmt or assignment to an escaping LHS), so each branch escapes only its selected
// handle on its own CFG path before the branches merge at the join block.
class EscapedCondBranchCollector : public RecursiveASTVisitor<EscapedCondBranchCollector> {
    ASTContext& context;
    const FunctionDecl* fn;
    SlotPool& slots;
    std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& ctor_param_cache;
    llvm::DenseSet<const Stmt*>& escaped_exprs;
    const llvm::DenseSet<const Stmt*>& unevaluated;

    void collect_expr(const Expr* expr, bool in_cond) {
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true);
        if (!expr || unevaluated.count(expr)) return;
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            collect_expr(sel, in_cond);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            collect_expr(cond->getTrueExpr(), true);
            collect_expr(cond->getFalseExpr(), true);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            escaped_exprs.insert(bcond);
            collect_expr(bcond->getFalseExpr(), true);
            // `getCommon()` is evaluated before the BCO branch and is escaped on the true edge
            // in `refine_edge`. Only recurse into `getCommon()` if it wraps a nested conditional
            // whose own branches must escape per-branch.
            const Expr* common =
                unwrap_identity_preserving_casts(bcond->getCommon(), context,
                                                 /*unwrap_explicit=*/true);
            while (common) {
                if (const auto* bin = dyn_cast<BinaryOperator>(common);
                    bin && bin->getOpcode() == BO_Comma) {
                    common = unwrap_identity_preserving_casts(bin->getRHS(), context,
                                                              /*unwrap_explicit=*/true);
                    continue;
                }
                break;
            }
            if (common && !common->getType().isNull() && common->getType()->isPointerType() &&
                (isa<ConditionalOperator>(common) || isa<BinaryConditionalOperator>(common))) {
                collect_expr(common, true);
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !ctor->isElidable() && !is_raii_class(decl->getParent()) &&
                !is_fieldwise_identity_copy_or_move_ctor(decl)) {
                const CtorParamSummary& summary = summarize_ctor_params(decl, ctor_param_cache);
                if (summary.has_definition) {
                    const bool strict_summary =
                        decl->isCopyOrMoveConstructor() || ctor_has_trivial_empty_body(decl);
                    for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                        const Expr* arg = ctor->getArg(i);
                        bool has_surviving = false;
                        for (const CtorParamPath& entry : summary.surviving_param_paths) {
                            if (entry.param_idx == i) {
                                has_surviving = true;
                                break;
                            }
                        }
                        const bool escaped_by_ctor =
                            summary.is_param_consumed(i) || summary.is_param_opaque(i) ||
                            has_surviving || (!strict_summary && !summary.is_param_narrowed(i));
                        if (escaped_by_ctor) {
                            collect_expr(arg, in_cond);
                        }
                    }
                    return;
                }
            }
            for (const Expr* arg : ctor->arguments()) {
                collect_expr(arg, in_cond);
            }
            return;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(expr, agg)) {
            for (unsigned i = 0; i < agg.inits.size(); ++i) {
                const FieldDecl* field = resolve_agg_init_elem_field(agg, i);
                if (!field || !field->isBitField() ||
                    is_expr_guard_preserving_for_field(agg.inits[i], field, context)) {
                    collect_expr(agg.inits[i], in_cond);
                }
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                collect_expr(bin->getRHS(), in_cond);
                return;
            }
            if (bin->getOpcode() == BO_Assign && in_cond) {
                if (extract_result_slot(bin->getLHS(), fn, slots)) {
                    escaped_exprs.insert(bin);
                }
                return;
            }
            return;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            if (in_cond && extract_result_slot(op->getArg(0), fn, slots)) {
                escaped_exprs.insert(op);
            }
            return;
        }
        if (is_postfix_inc_dec_op(expr)) {
            if (in_cond) {
                escaped_exprs.insert(expr);
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (is_std_exchange(call)) {
                if (in_cond) {
                    escaped_exprs.insert(call);
                }
                return;
            }
            const FunctionDecl* callee = call->getDirectCallee();
            if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
                if (in_cond) {
                    escaped_exprs.insert(call);
                }
                collect_expr(call->getArg(2), false);
                return;
            }
            if (is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
                if (in_cond) {
                    escaped_exprs.insert(call);
                }
                return;
            }
        }
        if (in_cond) {
            if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
                if (extract_direct_slot(ref, fn, slots)) {
                    escaped_exprs.insert(ref);
                }
            } else if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
                if (extract_direct_slot(mem, fn, slots)) {
                    escaped_exprs.insert(mem);
                } else {
                    const Expr* base = mem->getBase();
                    unsigned d = 0;
                    while (base && d < 8) {
                        base = strip_wrappers(base);
                        if (const auto* c = dyn_cast_or_null<CallExpr>(base);
                            c && is_std_exchange(c)) {
                            escaped_exprs.insert(mem);
                            break;
                        }
                        if (const auto* m = dyn_cast_or_null<MemberExpr>(base);
                            m && !m->isArrow()) {
                            base = m->getBase();
                            ++d;
                            continue;
                        }
                        break;
                    }
                }
            } else if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
                       op && op->getOperator() == OO_Call) {
                escaped_exprs.insert(op);
            } else if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(expr);
                       mcall && mcall->getMethodDecl() &&
                       mcall->getMethodDecl()->getOverloadedOperator() == OO_Call) {
                escaped_exprs.insert(mcall);
            }
        }
    }

public:
    EscapedCondBranchCollector(
        ASTContext& context,
        const FunctionDecl* fn,
        SlotPool& slots,
        std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& ctor_param_cache,
        llvm::DenseSet<const Stmt*>& escaped_exprs,
        const llvm::DenseSet<const Stmt*>& unevaluated)
        : context(context),
          fn(fn),
          slots(slots),
          ctor_param_cache(ctor_param_cache),
          escaped_exprs(escaped_exprs),
          unevaluated(unevaluated) {}

    bool TraverseLambdaExpr(LambdaExpr*) {
        // Do not descend into nested lambda bodies when analyzing enclosing function.
        return true;
    }

    bool VisitReturnStmt(ReturnStmt* ret) {
        if (ret && ret->getRetValue() && !unevaluated.count(ret)) {
            collect_expr(ret->getRetValue(), false);
        }
        return true;
    }

    bool VisitBinaryOperator(BinaryOperator* op) {
        if (op && !unevaluated.count(op) && op->getOpcode() == BO_Assign &&
            is_escaping_lhs(op->getLHS(), fn, slots)) {
            if (is_expr_guard_preserving_for_lhs(op->getRHS(), op->getLHS(), context)) {
                collect_expr(op->getRHS(), false);
            }
        }
        return true;
    }

    bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr* op) {
        if (op && !unevaluated.count(op) && op->getOperator() == OO_Equal &&
            op->getNumArgs() >= 2 && is_escaping_lhs(op->getArg(0), fn, slots)) {
            collect_expr(op->getArg(1), false);
        }
        return true;
    }
};

// Pre-collect `std::move` / `std::forward` / `std::forward_like` / `std::move_if_noexcept` /
// `std::as_const` wrapper calls whose wrapped glvalue is consumed by an enclosing value read
// or ordinary call/operator context, while keeping bare reference bindings, validity
// comparisons, discarded expressions, and release/rebind/out-param targets exempt.
class ConsumedMoveWrapperCollector {
    ASTContext& context;
    const FunctionDecl* fn;
    SlotPool& slots;
    std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& ctor_param_cache;
    llvm::DenseSet<const CallExpr*>& consumed_wrappers;
    const llvm::DenseSet<const Stmt*>& unevaluated;

    static bool is_exchange_or_postfix_inc_dec(const Expr* expr) {
        const Expr* s = strip_wrappers(expr);
        return (isa_and_nonnull<CallExpr>(s) && is_std_exchange(cast<CallExpr>(s))) ||
               is_postfix_inc_dec_op(s);
    }

    bool is_direct_slot_for_assign(const Expr* expr) const {
        if (!expr) return false;
        if (extract_direct_slot(expr, fn, slots)) return true;
        if (fn) {
            const Expr* unwrapped =
                unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true, fn,
                                                 &slots);
            if (unwrapped && extract_direct_slot_no_casts(unwrapped, fn, slots)) {
                return true;
            }
        }
        return false;
    }

    void visit_release_arg(const Expr* expr) {
        if (!expr || unevaluated.count(expr)) return;
        expr = expr->IgnoreParens();
        if (const auto* clean = dyn_cast<ExprWithCleanups>(expr)) {
            visit_release_arg(clean->getSubExpr());
            return;
        }
        if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(expr)) {
            visit_release_arg(mat->getSubExpr());
            return;
        }
        if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(expr)) {
            visit_release_arg(bind->getSubExpr());
            return;
        }
        if (const auto* imp = dyn_cast<ImplicitCastExpr>(expr)) {
            if (is_boolean_converting_cast(imp) || imp->getCastKind() == CK_ToVoid ||
                imp->getType()->isVoidType()) {
                collect(imp->getSubExpr(), false);
            } else {
                visit_release_arg(imp->getSubExpr());
            }
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (cast_expr->getType()->isVoidType() || is_boolean_converting_cast(cast_expr)) {
                collect(cast_expr->getSubExpr(), false);
            } else {
                visit_release_arg(cast_expr->getSubExpr());
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr); call && is_std_move_or_forward(call)) {
            visit_release_arg(call->getArg(0));
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr); bin && bin->getOpcode() == BO_Comma) {
            collect(bin->getLHS(), false);
            visit_release_arg(bin->getRHS());
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            collect(cond->getCond(), false);
            bool cond_val = false;
            if (eval_const_bool_cond(cond->getCond(), context, cond_val)) {
                visit_release_arg(cond_val ? cond->getTrueExpr() : cond->getFalseExpr());
                return;
            }
            const Slot* t = extract_result_slot(cond->getTrueExpr(), fn, slots);
            const Slot* f = extract_result_slot(cond->getFalseExpr(), fn, slots);
            const bool both_ex = is_exchange_or_postfix_inc_dec(cond->getTrueExpr()) &&
                                 is_exchange_or_postfix_inc_dec(cond->getFalseExpr());
            if ((t && t == f) || both_ex) {
                visit_release_arg(cond->getTrueExpr());
                visit_release_arg(cond->getFalseExpr());
            } else {
                collect(cond->getTrueExpr(), true);
                collect(cond->getFalseExpr(), true);
            }
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            bool cond_val = false;
            if (eval_const_bool_cond(bcond->getCommon(), context, cond_val)) {
                if (cond_val) {
                    visit_release_arg(bcond->getCommon());
                } else {
                    collect(bcond->getCommon(), false);
                    visit_release_arg(bcond->getFalseExpr());
                }
                return;
            }
            const Slot* t = extract_result_slot(bcond->getCommon(), fn, slots);
            const Slot* f = extract_result_slot(bcond->getFalseExpr(), fn, slots);
            const bool both_ex = is_exchange_or_postfix_inc_dec(bcond->getCommon()) &&
                                 is_exchange_or_postfix_inc_dec(bcond->getFalseExpr());
            if ((t && t == f) || both_ex) {
                visit_release_arg(bcond->getCommon());
                visit_release_arg(bcond->getFalseExpr());
            } else {
                collect(bcond->getCommon(), true);
                collect(bcond->getFalseExpr(), true);
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent()) && ctor->getNumArgs() == 1 &&
                is_fieldwise_identity_copy_or_move_ctor(decl)) {
                visit_release_arg(ctor->getArg(0));
                return;
            }
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
            visit_release_arg(mem->getBase());
            return;
        }
        collect(expr, false);
    }

public:
    ConsumedMoveWrapperCollector(
        ASTContext& context,
        const FunctionDecl* fn,
        SlotPool& slots,
        std::unordered_map<const CXXConstructorDecl*, CtorParamSummary>& ctor_param_cache,
        llvm::DenseSet<const CallExpr*>& consumed_wrappers,
        const llvm::DenseSet<const Stmt*>& unevaluated)
        : context(context),
          fn(fn),
          slots(slots),
          ctor_param_cache(ctor_param_cache),
          consumed_wrappers(consumed_wrappers),
          unevaluated(unevaluated) {}

    void collect(const Stmt* s, bool consumed) {
        if (!s || unevaluated.count(s)) return;

        if (const auto* lam = dyn_cast<LambdaExpr>(s)) {
            auto cap_it = lam->capture_begin();
            auto init_it = lam->capture_init_begin();
            for (; cap_it != lam->capture_end() && init_it != lam->capture_init_end();
                 ++cap_it, ++init_it) {
                const Expr* init = *init_it;
                if (!init) continue;
                if (cap_it->capturesVariable() && cap_it->getCaptureKind() == LCK_ByRef) {
                    collect(init, false);
                } else {
                    visit_release_arg(init);
                }
            }
            return;
        }

        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
            for (const Decl* d : ds->decls()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd || !vd->hasInit()) continue;
                const Expr* init = vd->getInit();
                if (vd->getType()->isReferenceType() ||
                    (is_local_tracked_var(vd, fn) && is_direct_slot_for_assign(init))) {
                    collect(init, false);
                } else {
                    collect(init, true);
                }
            }
            return;
        }

        if (const auto* ret = dyn_cast<ReturnStmt>(s)) {
            if (const Expr* rv = ret->getRetValue()) {
                collect(rv, true);
            }
            return;
        }

        if (const auto* ne = dyn_cast<CXXNewExpr>(s)) {
            if (const Expr* init = ne->getInitializer()) collect(init, true);
            for (const Expr* arg : ne->placement_arguments()) collect(arg, true);
            if (const Expr* arr_sz = ne->getArraySize().value_or(nullptr)) collect(arr_sz, true);
            return;
        }

        if (const auto* del = dyn_cast<CXXDeleteExpr>(s)) {
            collect(del->getArgument(), true);
            return;
        }

        if (const auto* thr = dyn_cast<CXXThrowExpr>(s)) {
            if (const Expr* sub = thr->getSubExpr()) collect(sub, true);
            return;
        }

        if (const auto* bin = dyn_cast<BinaryOperator>(s)) {
            if (bin->getOpcode() == BO_Assign) {
                const Expr* lhs = bin->getLHS();
                const Expr* rhs = bin->getRHS();
                collect(lhs, false);
                const bool tracked_dst = extract_result_slot(lhs, fn, slots) != nullptr;
                const bool suppress_rhs =
                    extract_direct_slot(rhs, fn, slots) != nullptr ||
                    (tracked_dst && is_direct_slot_for_assign(rhs)) ||
                    (!tracked_dst && is_escaping_lhs(lhs, fn, slots) &&
                     is_expr_guard_preserving_for_lhs(rhs, lhs, context) &&
                     is_direct_slot_for_assign(rhs));
                collect(rhs, !suppress_rhs);
                return;
            }
            if (bin->isCompoundAssignmentOp()) {
                collect(bin->getLHS(), true);
                collect(bin->getRHS(), true);
                return;
            }
            if (bin->getOpcode() == BO_Comma) {
                collect(bin->getLHS(), false);
                collect(bin->getRHS(), consumed);
                return;
            }
            const bool is_cmp = bin->isComparisonOp() || bin->isLogicalOp();
            collect(bin->getLHS(), !is_cmp);
            collect(bin->getRHS(), !is_cmp);
            return;
        }

        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(s);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            const Expr* lhs = op->getArg(0);
            const Expr* rhs = op->getArg(1);
            collect(lhs, false);
            const bool tracked_dst = extract_result_slot(lhs, fn, slots) != nullptr;
            const bool suppress_rhs =
                extract_direct_slot(rhs, fn, slots) != nullptr ||
                ((tracked_dst || is_escaping_lhs(lhs, fn, slots)) &&
                 is_direct_slot_for_assign(rhs));
            collect(rhs, !suppress_rhs);
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(s)) {
            if (is_std_move_or_forward(call)) {
                if (consumed) {
                    consumed_wrappers.insert(call);
                }
                collect(call->getArg(0), consumed);
                return;
            }
            if (is_std_exchange(call)) {
                const Expr* arg0 = call->getArg(0);
                const Expr* arg1 = call->getArg(1);
                collect(arg0, false);
                const bool tracked_dst = extract_result_slot(arg0, fn, slots) != nullptr;
                const bool suppress_rhs =
                    extract_direct_slot(arg1, fn, slots) != nullptr ||
                    (tracked_dst && is_direct_slot_for_assign(arg1));
                collect(arg1, !suppress_rhs);
                return;
            }
            if (is_std_addressof(call)) {
                collect(call->getArg(0), false);
                return;
            }
            SwapCallInfo swap_info;
            if (classify_swap_call(call, swap_info)) {
                collect(swap_info.arg0, false);
                collect(swap_info.arg1, false);
                return;
            }

            const FunctionDecl* callee = call->getDirectCallee();
            const unsigned offset = callee ? call_arg_offset(call, callee) : 0;

            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                collect(mcall->getImplicitObjectArgument(), true);
            } else if (!callee) {
                collect(call->getCallee(), true);
            }

            for (unsigned a = 0; a < call->getNumArgs(); ++a) {
                const Expr* arg = call->getArg(a);
                if (callee && a == 0 && !builtin_release_kind(callee).empty()) {
                    visit_release_arg(arg);
                    continue;
                }
                if (callee && a == 0 && is_fd_taking_wrapper(callee)) {
                    visit_release_arg(arg);
                    continue;
                }
                if (callee && is_dup_replace_fn(callee)) {
                    if (a == 0) {
                        collect(arg, true);
                        continue;
                    }
                    if (a == 1) {
                        collect(arg, false);
                        continue;
                    }
                }
                if (callee && a == 0 && is_signalfd_fn(callee)) {
                    visit_release_arg(arg);
                    continue;
                }
                if (callee && a == 2 && is_freopen_fn(callee)) {
                    visit_release_arg(arg);
                    continue;
                }
                if (callee && a >= offset && (a - offset) < callee->getNumParams()) {
                    const unsigned p = a - offset;
                    if (!find_param_annotation(callee, p, kReleasePrefix).empty() ||
                        !find_param_annotation(callee, p, kEscapePrefix).empty()) {
                        visit_release_arg(arg);
                        continue;
                    }
                    if (!find_param_annotation(callee, p, kAcquirePrefix).empty() &&
                        extract_out_param_slot_basic(arg, callee->getParamDecl(p))) {
                        collect(arg, false);
                        continue;
                    }
                }
                if (const auto* un = dyn_cast<UnaryOperator>(strip_wrappers(arg));
                    un && un->getOpcode() == UO_AddrOf &&
                    extract_direct_slot(un->getSubExpr(), fn, slots)) {
                    collect(arg, false);
                    continue;
                }
                collect(arg, true);
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            const bool raii = decl && is_raii_class(decl->getParent());
            const bool is_identity_copy_or_move =
                decl && !raii && is_fieldwise_identity_copy_or_move_ctor(decl);
            const CtorParamSummary* ctor_summary =
                (!raii && decl && !is_identity_copy_or_move)
                    ? &summarize_ctor_params(decl, ctor_param_cache)
                    : nullptr;
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const Expr* arg = ctor->getArg(i);
                if (decl && (!find_param_annotation(decl, i, kReleasePrefix).empty() ||
                             !find_param_annotation(decl, i, kEscapePrefix).empty())) {
                    visit_release_arg(arg);
                    continue;
                }
                if (raii || (ctor_summary && ctor_summary->is_param_consumed(i))) {
                    visit_release_arg(arg);
                    continue;
                }
                if (is_identity_copy_or_move && ctor->getNumArgs() == 1) {
                    collect(arg, extract_direct_slot(arg, fn, slots) ? false : consumed);
                    continue;
                }
                collect(arg, true);
            }
            return;
        }

        if (isa<InitListExpr>(s) || isa<CXXParenListInitExpr>(s)) {
            AggregateInitInfo agg;
            if (get_aggregate_init_info(cast<Expr>(s), agg)) {
                if (!agg.type.isNull() && !agg.type->isRecordType() && !agg.type->isArrayType() &&
                    agg.inits.size() == 1) {
                    collect(agg.inits[0], consumed);
                    return;
                }
                const CXXRecordDecl* rec =
                    !agg.type.isNull() ? agg.type->getAsCXXRecordDecl() : nullptr;
                const bool escapes =
                    is_raii_class(rec) || (!agg.type.isNull() && agg.type->isArrayType());
                for (unsigned i = 0; i < agg.inits.size(); ++i) {
                    const Expr* init = agg.inits[i];
                    const FieldDecl* field = resolve_agg_init_elem_field(agg, i);
                    if (field && field->getType()->isReferenceType()) {
                        collect(init, false);
                    } else if (escapes && (!field || !field->isBitField())) {
                        visit_release_arg(init);
                    } else {
                        collect(init, true);
                    }
                }
                if (agg.array_filler) collect(agg.array_filler, true);
                return;
            }
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(s)) {
            collect(cond->getCond(), false);
            collect(cond->getTrueExpr(), consumed);
            collect(cond->getFalseExpr(), consumed);
            return;
        }

        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(s)) {
            collect(bcond->getCommon(), consumed);
            collect(bcond->getFalseExpr(), consumed);
            return;
        }

        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(s)) {
            if (cast_expr->getType()->isVoidType() || is_boolean_converting_cast(cast_expr)) {
                collect(cast_expr->getSubExpr(), false);
            } else {
                collect(cast_expr->getSubExpr(), consumed);
            }
            return;
        }

        if (const auto* imp = dyn_cast<ImplicitCastExpr>(s)) {
            if (is_boolean_converting_cast(imp) || imp->getCastKind() == CK_ToVoid ||
                imp->getType()->isVoidType()) {
                collect(imp->getSubExpr(), false);
            } else {
                collect(imp->getSubExpr(), consumed);
            }
            return;
        }

        if (const auto* un = dyn_cast<UnaryOperator>(s)) {
            if (un->getOpcode() == UO_LNot || un->getOpcode() == UO_AddrOf) {
                collect(un->getSubExpr(), false);
            } else if (un->getOpcode() == UO_Deref) {
                collect(un->getSubExpr(),
                        extract_direct_slot(un->getSubExpr(), fn, slots) == nullptr);
            } else {
                collect(un->getSubExpr(), true);
            }
            return;
        }

        if (const auto* mem = dyn_cast<MemberExpr>(s)) {
            if (mem->isArrow()) {
                collect(mem->getBase(), extract_direct_slot(mem->getBase(), fn, slots) == nullptr);
            } else if (extract_direct_slot(mem, fn, slots)) {
                collect(mem->getBase(), false);
            } else {
                collect(mem->getBase(), consumed);
            }
            return;
        }

        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(s)) {
            collect(sub->getBase(), extract_direct_slot(sub->getBase(), fn, slots) == nullptr);
            collect(sub->getIdx(), true);
            return;
        }

        if (const auto* se = dyn_cast<StmtExpr>(s)) {
            if (const CompoundStmt* cs = se->getSubStmt()) {
                const Stmt* last = cs->body_empty() ? nullptr : cs->body_back();
                for (const Stmt* child : cs->body()) {
                    collect(child, (child == last) ? consumed : false);
                }
            }
            return;
        }

        const bool child_consumed = isa<Expr>(s) ? consumed : false;
        for (const Stmt* child : s->children()) {
            collect(child, child_consumed);
        }
    }

private:
    bool extract_out_param_slot_basic(const Expr* arg, const ParmVarDecl* param) const {
        arg = strip_wrappers(arg);
        if (!arg || !param) return false;
        if (const Expr* sel = resolve_const_conditional_branch(arg, context)) {
            return extract_out_param_slot_basic(sel, param);
        }
        if (param->getType()->isReferenceType()) {
            return extract_direct_slot(arg, fn, slots) != nullptr;
        }
        if (param->getType()->isPointerType()) {
            if (const auto* un = dyn_cast<UnaryOperator>(arg);
                un && un->getOpcode() == UO_AddrOf) {
                return extract_direct_slot(un->getSubExpr(), fn, slots) != nullptr;
            }
        }
        return false;
    }
};

// Analyze a lambda body to determine which by-reference captured slots (variables or nested
// aggregate fields) of the enclosing function may be released, escaped, or directly returned
// by invoking the lambda.
class LambdaBodyEffectAnalyzer : public RecursiveASTVisitor<LambdaBodyEffectAnalyzer> {
    using TrackedMap = llvm::DenseMap<const Slot*, const Slot*>;
    using RefMap = llvm::DenseMap<const ValueDecl*, const Slot*>;

    struct TrackedSubtree {
        const Slot* root_value = nullptr;
        llvm::SmallVector<std::pair<llvm::SmallVector<FieldStep, 4>, const Slot*>, 4> overrides;

        bool empty() const { return !root_value && overrides.empty(); }
    };

    ASTContext& context;
    const FunctionDecl* current_op;
    const LambdaExpr* root_lam;
    SlotPool& slots;
    llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& known_summaries;
    // Maps local/captured slots (e.g. `fd`, `copy`, `local`, `local.a`, `p.a`) to the outer
    // captured slot they currently hold, or `nullptr` as an explicit invalidation tombstone
    // when a sub-field of an otherwise tracked aggregate has been overwritten.
    TrackedMap tracked_slots;
    // Maps local reference variables (and captured structured bindings) to their referent slot.
    RefMap ref_targets;
    // Maps local reference variables bound to temporary tracked results (e.g.
    // `const int& r = std::exchange(fd, -1);`) to their tracked outer slot.
    llvm::DenseMap<const ValueDecl*, const Slot*> temp_ref_tracked;
    // Maps local pointer variables (e.g. `int* p = &copy;`) to the target slot they point to.
    RefMap ptr_targets;
    // Pre-overwrite snapshot returned by `std::exchange(target, new_val)`, captured during
    // post-order traversal before mutating `target`.
    llvm::DenseMap<const CallExpr*, TrackedSubtree> exchange_old_subtrees;
    // Outer captured declarations (variables/bindings) from the enclosing scope.
    llvm::SmallPtrSet<const ValueDecl*, 4> captured_vars;
    llvm::SmallPtrSet<const Slot*, 4> releasing;
    llvm::SmallPtrSet<const Slot*, 4> returned;
    llvm::SmallPtrSet<const Slot*, 4> direct_returned;
    bool has_non_direct_ret = false;

    const LambdaCaptureSummary* lookup_lambda_call_summary(const CallExpr* call) const {
        return lookup_lambda_call_summary_in_map(call, known_summaries);
    }

    bool is_lambda_local_slot(const Slot* local) const {
        return local && local->var && !captured_vars.count(local->var) && current_op &&
               is_in_current_fn(local->var, current_op);
    }

    const Slot* lookup_exact_or_ancestor_in(const TrackedMap& map, const Slot* local) const {
        if (!local || !local->var) return nullptr;
        for (size_t len = local->path.size() + 1; len > 0; --len) {
            const size_t plen = len - 1;
            const Slot* prefix =
                (plen == local->path.size())
                    ? local
                    : slots.get_slot(local->var,
                                     llvm::ArrayRef<FieldStep>(local->path).take_front(plen));
            if (auto it = map.find(prefix); it != map.end()) {
                if (!it->second) return nullptr;
                if (plen == local->path.size()) return it->second;
                if (is_trackable_aggregate_type(it->second->type)) {
                    return slots.get_subpath(
                        it->second, llvm::ArrayRef<FieldStep>(local->path).drop_front(plen),
                        local->type);
                }
                return it->second;
            }
        }
        return nullptr;
    }

    bool has_live_ancestor(const Slot* local) const {
        if (!local || !local->var || local->path.empty()) return false;
        for (size_t len = local->path.size(); len > 0; --len) {
            const size_t plen = len - 1;
            const Slot* prefix =
                slots.get_slot(local->var, llvm::ArrayRef<FieldStep>(local->path).take_front(plen));
            if (auto it = tracked_slots.find(prefix); it != tracked_slots.end()) {
                return it->second != nullptr;
            }
        }
        return false;
    }

    bool has_strict_descendant_entry(const Slot* local) const {
        if (!local) return false;
        for (const auto& [k, _] : tracked_slots) {
            if (k != local && k->has_prefix(local)) return true;
        }
        return false;
    }

    const Slot* lookup_whole_slot(const Slot* local) const {
        if (!local || has_strict_descendant_entry(local)) return nullptr;
        return lookup_exact_or_ancestor_in(tracked_slots, local);
    }

    void erase_subtree(const Slot* local) {
        if (!local) return;
        llvm::SmallVector<const Slot*, 4> to_erase;
        for (const auto& [k, _] : tracked_slots) {
            if (k->has_prefix(local)) to_erase.push_back(k);
        }
        for (const Slot* k : to_erase) {
            tracked_slots.erase(k);
        }
    }

    void invalidate_local_slot(const Slot* local) {
        if (!local) return;
        erase_subtree(local);
        if (has_live_ancestor(local)) {
            tracked_slots[local] = nullptr;
        }
    }

    TrackedMap intersect_tracked(const TrackedMap& a, const TrackedMap& b) const {
        llvm::SmallVector<const Slot*, 8> keys;
        llvm::SmallPtrSet<const Slot*, 8> seen;
        for (const auto& [k, _] : a) {
            if (seen.insert(k).second) keys.push_back(k);
        }
        for (const auto& [k, _] : b) {
            if (seen.insert(k).second) keys.push_back(k);
        }
        std::sort(keys.begin(), keys.end(), [](const Slot* x, const Slot* y) {
            if (x->path.size() != y->path.size()) return x->path.size() < y->path.size();
            return x->id < y->id;
        });
        TrackedMap result;
        for (const Slot* k : keys) {
            const Slot* va = lookup_exact_or_ancestor_in(a, k);
            const Slot* vb = lookup_exact_or_ancestor_in(b, k);
            const Slot* vr = (va && va == vb) ? va : nullptr;
            const Slot* cur = lookup_exact_or_ancestor_in(result, k);
            if (vr != cur) {
                result[k] = vr;
            }
        }
        return result;
    }

    static void intersect_ref_map(RefMap& dst, const RefMap& other) {
        llvm::SmallVector<const ValueDecl*, 4> to_erase;
        for (const auto& [k, v] : dst) {
            auto it = other.find(k);
            if (it == other.end() || it->second != v) {
                to_erase.push_back(k);
            }
        }
        for (const ValueDecl* k : to_erase) {
            dst.erase(k);
        }
    }

    const Slot* resolve_local_slot(const Expr* expr, unsigned depth = 0) const {
        if (!expr || depth > 16) return nullptr;
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/false);
        if (!expr) return nullptr;
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            const ValueDecl* vd = ref->getDecl();
            if (!vd) return nullptr;
            if (auto it = ref_targets.find(vd); it != ref_targets.end()) {
                return it->second;
            }
            if (const auto* bd = dyn_cast<BindingDecl>(vd)) {
                if (const Expr* binding = bd->getBinding()) {
                    return resolve_local_slot(binding, depth + 1);
                }
                return nullptr;
            }
            if (const auto* var = dyn_cast<VarDecl>(vd)) {
                if (captured_vars.count(var) ||
                    (current_op && is_in_current_fn(var, current_op) &&
                     !var->getType()->isReferenceType())) {
                    return slots.get_root(var);
                }
            }
            return nullptr;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
            if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
                const Slot* base = nullptr;
                if (!mem->isArrow()) {
                    base = resolve_local_slot(mem->getBase(), depth + 1);
                } else {
                    const Expr* sub = strip_wrappers(mem->getBase());
                    if (const auto* ref = dyn_cast_or_null<DeclRefExpr>(sub)) {
                        if (auto it = ptr_targets.find(ref->getDecl()); it != ptr_targets.end()) {
                            base = it->second;
                        }
                    }
                }
                if (base && is_trackable_aggregate_type(base->type)) {
                    return slots.get_field(base, field);
                }
            }
            return nullptr;
        }
        if (const auto* un = dyn_cast<UnaryOperator>(expr); un && un->getOpcode() == UO_Deref) {
            const Expr* sub = strip_wrappers(un->getSubExpr());
            if (const auto* ref = dyn_cast_or_null<DeclRefExpr>(sub)) {
                if (auto it = ptr_targets.find(ref->getDecl()); it != ptr_targets.end()) {
                    return it->second;
                }
            }
            return nullptr;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) return resolve_local_slot(bin->getRHS(), depth + 1);
            if (bin->getOpcode() == BO_Assign) return resolve_local_slot(bin->getLHS(), depth + 1);
            return nullptr;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
            return resolve_local_slot(op->getArg(0), depth + 1);
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            return resolve_local_slot(sel, depth + 1);
        }
        if (isa<ConditionalOperator>(expr) || isa<BinaryConditionalOperator>(expr)) {
            return nullptr;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && is_global_or_std_ns(callee) && callee->getIdentifier() &&
                callee->getName() == "get" && call->getNumArgs() == 1) {
                if (const auto* targs = callee->getTemplateSpecializationArgs();
                    targs && targs->size() >= 1 &&
                    targs->get(0).getKind() == TemplateArgument::Integral) {
                    const llvm::APSInt idx = targs->get(0).getAsIntegral();
                    if (const Slot* base = resolve_local_slot(call->getArg(0), depth + 1)) {
                        if (is_trackable_aggregate_type(base->type)) {
                            if (const CXXRecordDecl* rec = base->type->getAsCXXRecordDecl();
                                rec && is_global_or_std_ns(rec) && rec->getIdentifier() &&
                                rec->getName() == "pair") {
                                unsigned fi = 0;
                                for (const FieldDecl* field : rec->fields()) {
                                    if (field->isUnnamedBitField()) continue;
                                    if (idx == fi) return slots.get_field(base, field);
                                    ++fi;
                                }
                            }
                        }
                    }
                }
            }
        }
        return nullptr;
    }

    TrackedSubtree snapshot_local_slot(const Slot* src) const {
        TrackedSubtree snap;
        if (!src) return snap;
        snap.root_value = lookup_exact_or_ancestor_in(tracked_slots, src);
        for (const auto& [k, v] : tracked_slots) {
            if (k != src && k->has_prefix(src)) {
                llvm::SmallVector<FieldStep, 4> rel(k->path.begin() + src->path.size(),
                                                    k->path.end());
                snap.overrides.push_back({std::move(rel), v});
            }
        }
        return snap;
    }

    void append_prefixed_subtree(TrackedSubtree& dst,
                                 const FieldDecl* field,
                                 const TrackedSubtree& sub) const {
        if (!field) return;
        if (sub.root_value) {
            llvm::SmallVector<FieldStep, 4> path;
            path.push_back(FieldStep{field, -1});
            dst.overrides.push_back({std::move(path), sub.root_value});
        }
        for (const auto& [rel, val] : sub.overrides) {
            llvm::SmallVector<FieldStep, 4> path;
            path.push_back(FieldStep{field, -1});
            path.append(rel.begin(), rel.end());
            dst.overrides.push_back({std::move(path), val});
        }
    }

    TrackedSubtree snapshot_expr(const Expr* expr, unsigned depth = 0) const {
        TrackedSubtree snap;
        if (!expr || depth > 8) return snap;
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true);
        if (!expr) return snap;
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) return snapshot_expr(bin->getRHS(), depth + 1);
            if (bin->getOpcode() == BO_Assign) return snapshot_expr(bin->getLHS(), depth + 1);
            return snap;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
            return snapshot_expr(op->getArg(0), depth + 1);
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            return snapshot_expr(sel, depth + 1);
        }
        if (isa<ConditionalOperator>(expr) || isa<BinaryConditionalOperator>(expr)) {
            return snap;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && is_global_or_std_ns(callee) && callee->getIdentifier() &&
                callee->getName() == "exchange" && call->getNumArgs() >= 1) {
                if (auto it = exchange_old_subtrees.find(call); it != exchange_old_subtrees.end()) {
                    return it->second;
                }
            }
        }
        if (const Slot* src_local = resolve_local_slot(expr)) {
            return snapshot_local_slot(src_local);
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent())) {
                if (ctor->getNumArgs() == 1 && is_fieldwise_identity_copy_or_move_ctor(decl)) {
                    return snapshot_expr(ctor->getArg(0), depth + 1);
                }
                const CXXRecordDecl* rec = decl->getParent();
                if (rec && is_global_or_std_ns(rec) && rec->getIdentifier() &&
                    rec->getName() == "pair" && ctor->getNumArgs() == 2 &&
                    is_trackable_aggregate_type(ctor->getType())) {
                    unsigned fi = 0;
                    for (const FieldDecl* field : rec->fields()) {
                        if (field->isUnnamedBitField()) continue;
                        if (fi >= 2) break;
                        append_prefixed_subtree(snap, field,
                                                snapshot_expr(ctor->getArg(fi), depth + 1));
                        ++fi;
                    }
                    return snap;
                }
            }
            return snap;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(expr, agg)) {
            if (is_trackable_aggregate_type(agg.type)) {
                if (const CXXRecordDecl* rec = agg.type->getAsCXXRecordDecl();
                    rec && rec->getNumBases() == 0) {
                    unsigned fi = 0;
                    for (const FieldDecl* field : rec->fields()) {
                        if (field->isUnnamedBitField()) continue;
                        if (fi >= agg.inits.size()) break;
                        if (!field->isBitField() ||
                            is_expr_guard_preserving_for_field(agg.inits[fi], field, context)) {
                            append_prefixed_subtree(snap, field,
                                                    snapshot_expr(agg.inits[fi], depth + 1));
                        }
                        ++fi;
                    }
                    return snap;
                }
            }
            return snap;
        }
        if (const Slot* outer = resolve_tracked(expr)) {
            snap.root_value = outer;
        }
        return snap;
    }

    void install_subtree(const Slot* dst, const TrackedSubtree& snap) {
        if (!dst) return;
        invalidate_local_slot(dst);
        if (snap.root_value) {
            tracked_slots[dst] = snap.root_value;
        }
        for (const auto& [rel, val] : snap.overrides) {
            const Slot* sub = slots.get_subpath(dst, rel);
            if (!sub) continue;
            if (val) {
                tracked_slots[sub] = val;
            } else if (has_live_ancestor(sub)) {
                tracked_slots[sub] = nullptr;
            }
        }
    }

    const Slot* lookup_in_subtree(const TrackedSubtree& snap,
                                  llvm::ArrayRef<FieldStep> rel,
                                  QualType field_ty) const {
        for (size_t len = rel.size(); len > 0; --len) {
            llvm::ArrayRef<FieldStep> prefix = rel.take_front(len);
            for (const auto& [k, v] : snap.overrides) {
                if (k.size() == prefix.size() &&
                    std::equal(k.begin(), k.end(), prefix.begin())) {
                    if (!v) return nullptr;
                    if (len == rel.size()) return v;
                    if (is_trackable_aggregate_type(v->type)) {
                        return slots.get_subpath(v, rel.drop_front(len), field_ty);
                    }
                    return v;
                }
            }
        }
        if (!snap.root_value) return nullptr;
        if (rel.empty()) return snap.root_value;
        if (is_trackable_aggregate_type(snap.root_value->type)) {
            return slots.get_subpath(snap.root_value, rel, field_ty);
        }
        return snap.root_value;
    }

    void collect_tracked_in_subtree(const TrackedSubtree& snap,
                                    QualType cur_ty,
                                    llvm::SmallVectorImpl<FieldStep>& rel_prefix,
                                    llvm::SmallVectorImpl<const Slot*>& out,
                                    unsigned depth = 0) const {
        if (depth > 8) return;
        bool has_strict_override = false;
        for (const auto& [k, _] : snap.overrides) {
            if (k.size() > rel_prefix.size() &&
                std::equal(rel_prefix.begin(), rel_prefix.end(), k.begin())) {
                has_strict_override = true;
                break;
            }
        }
        if (!has_strict_override) {
            if (const Slot* s = lookup_in_subtree(snap, rel_prefix, cur_ty)) {
                out.push_back(s);
            }
            return;
        }
        if (!is_trackable_aggregate_type(cur_ty)) return;
        const CXXRecordDecl* rec = cur_ty->getAsCXXRecordDecl();
        if (!rec) return;
        for (const FieldDecl* field : rec->fields()) {
            if (field->isUnnamedBitField()) continue;
            rel_prefix.push_back(FieldStep{field, -1});
            collect_tracked_in_subtree(snap, field->getType(), rel_prefix, out, depth + 1);
            rel_prefix.pop_back();
        }
    }

    void collect_tracked_in_local_slot(const Slot* local,
                                       llvm::SmallVectorImpl<const Slot*>& out,
                                       unsigned depth = 0) const {
        if (!local || depth > 8) return;
        if (!has_strict_descendant_entry(local)) {
            if (const Slot* s = lookup_exact_or_ancestor_in(tracked_slots, local)) {
                out.push_back(s);
            }
            return;
        }
        if (!is_trackable_aggregate_type(local->type)) return;
        const CXXRecordDecl* rec = local->type->getAsCXXRecordDecl();
        if (!rec) return;
        for (const FieldDecl* field : rec->fields()) {
            if (field->isUnnamedBitField()) continue;
            collect_tracked_in_local_slot(slots.get_field(local, field), out, depth + 1);
        }
    }

    void mark_releasing_lambda_type(QualType qt) {
        if (qt.isNull()) return;
        qt = qt.getNonReferenceType();
        if (qt->isPointerType()) qt = qt->getPointeeType();
        if (const CXXRecordDecl* rec = qt->getAsCXXRecordDecl()) {
            llvm::SmallVector<const Slot*, 4> lam_slots;
            collect_lambda_releases_in_record_in_map(rec, known_summaries, lam_slots);
            for (const Slot* s : lam_slots) {
                releasing.insert(s);
            }
        }
    }

    void mark_releasing_lambda_expr(const Expr* expr) {
        if (!expr) return;
        mark_releasing_lambda_type(expr->getType());
        expr = strip_wrappers(expr);
        if (!expr) return;
        mark_releasing_lambda_type(expr->getType());
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            mark_releasing_lambda_expr(sel);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            mark_releasing_lambda_expr(cond->getTrueExpr());
            mark_releasing_lambda_expr(cond->getFalseExpr());
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            mark_releasing_lambda_expr(bcond->getCommon());
            mark_releasing_lambda_expr(bcond->getFalseExpr());
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr); bin && bin->getOpcode() == BO_Comma) {
            mark_releasing_lambda_expr(bin->getRHS());
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr);
            cast_expr && !cast_expr->getType()->isVoidType() &&
            !is_boolean_converting_cast(cast_expr)) {
            mark_releasing_lambda_expr(cast_expr->getSubExpr());
            return;
        }
        if (const auto* un = dyn_cast<UnaryOperator>(expr); un && un->getOpcode() == UO_AddrOf) {
            mark_releasing_lambda_expr(un->getSubExpr());
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            for (const Expr* arg : ctor->arguments()) {
                mark_releasing_lambda_expr(arg);
            }
            return;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(expr, agg)) {
            for (const Expr* init : agg.inits) {
                mark_releasing_lambda_expr(init);
            }
            return;
        }
    }

    const Slot* resolve_tracked(const Expr* expr) const {
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true);
        if (!expr) return nullptr;
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) return resolve_tracked(bin->getRHS());
            if (bin->getOpcode() == BO_Assign) return resolve_tracked(bin->getLHS());
            return nullptr;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
            return resolve_tracked(op->getArg(0));
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            return resolve_tracked(sel);
        }
        if (isa<ConditionalOperator>(expr) || isa<BinaryConditionalOperator>(expr)) {
            return nullptr;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent()) && ctor->getNumArgs() == 1 &&
                is_fieldwise_identity_copy_or_move_ctor(decl)) {
                return resolve_tracked(ctor->getArg(0));
            }
            return nullptr;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const LambdaCaptureSummary* sum = lookup_lambda_call_summary(call);
                sum && !sum->has_non_direct_return && sum->direct_returned_slots.size() == 1) {
                return sum->direct_returned_slots[0];
            }
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && is_global_or_std_ns(callee) && callee->getIdentifier()) {
                if (callee->getName() == "exchange" && call->getNumArgs() >= 1) {
                    if (auto it = exchange_old_subtrees.find(call);
                        it != exchange_old_subtrees.end()) {
                        return it->second.overrides.empty() ? it->second.root_value : nullptr;
                    }
                    return resolve_tracked(call->getArg(0));
                }
            }
        }
        if (const Slot* local = resolve_local_slot(expr)) {
            return lookup_whole_slot(local);
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const ValueDecl* vd = ref->getDecl()) {
                if (auto it = temp_ref_tracked.find(vd); it != temp_ref_tracked.end()) {
                    return it->second;
                }
                if (const auto* bd = dyn_cast<BindingDecl>(vd)) {
                    if (const Expr* binding = bd->getBinding()) {
                        return resolve_tracked(binding);
                    }
                }
            }
            return nullptr;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
            if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
                if (const Slot* base = resolve_tracked(mem->getBase())) {
                    if (is_trackable_aggregate_type(base->type)) {
                        return slots.get_field(base, field);
                    }
                    return base;
                }
            }
            return nullptr;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && is_global_or_std_ns(callee) && callee->getIdentifier() &&
                callee->getName() == "get" && call->getNumArgs() == 1) {
                if (const auto* targs = callee->getTemplateSpecializationArgs();
                    targs && targs->size() >= 1 &&
                    targs->get(0).getKind() == TemplateArgument::Integral) {
                    const llvm::APSInt idx = targs->get(0).getAsIntegral();
                    if (const Slot* base = resolve_tracked(call->getArg(0))) {
                        if (is_trackable_aggregate_type(base->type)) {
                            if (const CXXRecordDecl* rec = base->type->getAsCXXRecordDecl();
                                rec && is_global_or_std_ns(rec) && rec->getIdentifier() &&
                                rec->getName() == "pair") {
                                unsigned fi = 0;
                                for (const FieldDecl* field : rec->fields()) {
                                    if (field->isUnnamedBitField()) continue;
                                    if (idx == fi) return slots.get_field(base, field);
                                    ++fi;
                                }
                            }
                        }
                    }
                }
            }
        }
        return nullptr;
    }

    void collect_tracked_in_expr(const Expr* expr,
                                 llvm::SmallVectorImpl<const Slot*>& out,
                                 bool allow_addr_of = false) const {
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true);
        if (!expr) return;
        if (const Slot* s = resolve_tracked(expr)) {
            out.push_back(s);
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (auto it = exchange_old_subtrees.find(call); it != exchange_old_subtrees.end()) {
                llvm::SmallVector<FieldStep, 4> rel_prefix;
                collect_tracked_in_subtree(it->second, call->getType().getNonReferenceType(),
                                           rel_prefix, out);
                return;
            }
            if (const LambdaCaptureSummary* sum = lookup_lambda_call_summary(call)) {
                for (const Slot* s : sum->ref_returned_slots) {
                    out.push_back(s);
                }
                return;
            }
        }
        if (const Slot* local = resolve_local_slot(expr)) {
            collect_tracked_in_local_slot(local, out);
            return;
        }
        if (allow_addr_of) {
            if (const auto* un = dyn_cast<UnaryOperator>(expr);
                un && un->getOpcode() == UO_AddrOf) {
                collect_tracked_in_expr(un->getSubExpr(), out, false);
                return;
            }
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            collect_tracked_in_expr(sel, out, allow_addr_of);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            collect_tracked_in_expr(cond->getTrueExpr(), out, allow_addr_of);
            collect_tracked_in_expr(cond->getFalseExpr(), out, allow_addr_of);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            collect_tracked_in_expr(bcond->getCommon(), out, allow_addr_of);
            collect_tracked_in_expr(bcond->getFalseExpr(), out, allow_addr_of);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                collect_tracked_in_expr(bin->getRHS(), out, allow_addr_of);
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            for (const Expr* arg : ctor->arguments()) {
                collect_tracked_in_expr(arg, out, false);
            }
            return;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(expr, agg)) {
            for (unsigned i = 0; i < agg.inits.size(); ++i) {
                const FieldDecl* field = resolve_agg_init_elem_field(agg, i);
                if (!field || !field->isBitField() ||
                    is_expr_guard_preserving_for_field(agg.inits[i], field, context)) {
                    collect_tracked_in_expr(agg.inits[i], out, false);
                }
            }
            return;
        }
    }

    bool collect_direct_return_slots(const Expr* expr,
                                     llvm::SmallPtrSetImpl<const Slot*>& out) const {
        unsigned depth = 0;
        while (expr && depth++ < 32) {
            expr = strip_non_cast_wrappers(expr);
            if (!expr) return false;
            if (const auto* cast_expr = dyn_cast<CastExpr>(expr)) {
                if (!is_guard_preserving_cast(cast_expr, context)) {
                    return false;
                }
                expr = cast_expr->getSubExpr();
                continue;
            }
            break;
        }
        if (!expr || isa<CastExpr>(expr)) return false;
        if (const Slot* s = resolve_tracked(expr)) {
            out.insert(s);
            return true;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const LambdaCaptureSummary* sum = lookup_lambda_call_summary(call);
                sum && !sum->direct_returned_slots.empty()) {
                for (const Slot* s : sum->direct_returned_slots) {
                    out.insert(s);
                }
                return !sum->has_non_direct_return;
            }
            return false;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            return collect_direct_return_slots(sel, out);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            const bool t_ok = collect_direct_return_slots(cond->getTrueExpr(), out);
            const bool f_ok = collect_direct_return_slots(cond->getFalseExpr(), out);
            return t_ok && f_ok;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            const bool t_ok = collect_direct_return_slots(bcond->getCommon(), out);
            const bool f_ok = collect_direct_return_slots(bcond->getFalseExpr(), out);
            return t_ok && f_ok;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                return collect_direct_return_slots(bin->getRHS(), out);
            }
            return false;
        }
        return false;
    }

    void mark_releasing_expr(const Expr* expr, bool allow_addr_of = false) {
        llvm::SmallVector<const Slot*, 4> target_slots;
        collect_tracked_in_expr(expr, target_slots, allow_addr_of);
        for (const Slot* s : target_slots) {
            releasing.insert(s);
        }
    }

    void invalidate_mutated_arg(const ParmVarDecl* param, const Expr* raw_arg) {
        if (!param || !raw_arg) return;
        const QualType pty = param->getType();
        const Expr* arg = strip_wrappers(raw_arg);
        if (!arg) return;
        if (pty->isLValueReferenceType() && !pty.getNonReferenceType().isConstQualified()) {
            if (const Slot* arg_slot = resolve_local_slot(arg)) {
                invalidate_local_slot(arg_slot);
            }
        } else if (pty->isPointerType() && !pty->getPointeeType().isConstQualified()) {
            if (const auto* un = dyn_cast<UnaryOperator>(arg);
                un && un->getOpcode() == UO_AddrOf) {
                if (const Slot* arg_slot = resolve_local_slot(un->getSubExpr())) {
                    invalidate_local_slot(arg_slot);
                }
            } else if (const auto* ref = dyn_cast<DeclRefExpr>(arg)) {
                if (auto it = ptr_targets.find(ref->getDecl()); it != ptr_targets.end()) {
                    invalidate_local_slot(it->second);
                }
            }
        }
    }

    void handle_assign(const Expr* lhs, const Expr* rhs) {
        lhs = strip_wrappers(lhs);
        if (!lhs || !rhs) return;

        // Update local pointer alias tracking when reassigning a local pointer variable.
        if (const auto* ref = dyn_cast<DeclRefExpr>(lhs)) {
            if (const auto* lhs_vd = dyn_cast<VarDecl>(ref->getDecl());
                lhs_vd && current_op && is_in_current_fn(lhs_vd, current_op) &&
                lhs_vd->getType()->isPointerType()) {
                const Expr* stripped_rhs = strip_wrappers(rhs);
                if (const auto* un = dyn_cast_or_null<UnaryOperator>(stripped_rhs);
                    un && un->getOpcode() == UO_AddrOf) {
                    if (const Slot* target = resolve_local_slot(un->getSubExpr())) {
                        ptr_targets[lhs_vd] = target;
                        invalidate_local_slot(slots.get_root(lhs_vd));
                        return;
                    }
                } else if (const auto* rhs_ref = dyn_cast_or_null<DeclRefExpr>(stripped_rhs)) {
                    if (auto it = ptr_targets.find(rhs_ref->getDecl()); it != ptr_targets.end()) {
                        ptr_targets[lhs_vd] = it->second;
                        invalidate_local_slot(slots.get_root(lhs_vd));
                        return;
                    }
                }
                ptr_targets.erase(lhs_vd);
            }
        }

        if (const Slot* lhs_local = resolve_local_slot(lhs)) {
            if (!is_expr_guard_preserving_for_lhs(rhs, lhs, context)) {
                invalidate_local_slot(lhs_local);
                return;
            }
            TrackedSubtree rhs_snap = snapshot_expr(rhs);
            if (!is_lambda_local_slot(lhs_local)) {
                // Assigning a different tracked handle into an outer captured by-ref slot
                // transfers/escapes the RHS handle back to the enclosing scope.
                llvm::SmallVector<const Slot*, 4> lhs_cur_slots;
                collect_tracked_in_local_slot(lhs_local, lhs_cur_slots);
                llvm::SmallVector<const Slot*, 4> rhs_slots;
                collect_tracked_in_expr(rhs, rhs_slots, false);
                for (const Slot* s : rhs_slots) {
                    bool already_in_lhs = false;
                    for (const Slot* cur : lhs_cur_slots) {
                        if (s == cur || s->has_prefix(cur)) {
                            already_in_lhs = true;
                            break;
                        }
                    }
                    if (!already_in_lhs) releasing.insert(s);
                }
            }
            install_subtree(lhs_local, rhs_snap);
            return;
        }

        // Assigning a captured handle into a global, member, array, dereferenced pointer,
        // or another outer captured reference transfers/escapes it.
        if (is_expr_guard_preserving_for_lhs(rhs, lhs, context)) {
            mark_releasing_expr(rhs, false);
        }
        mark_releasing_lambda_expr(rhs);
    }

    void handle_swap(const Expr* a, const Expr* b) {
        const Slot* la = resolve_local_slot(a);
        const Slot* lb = resolve_local_slot(b);
        if (la && lb) {
            TrackedSubtree sa = snapshot_local_slot(la);
            TrackedSubtree sb = snapshot_local_slot(lb);
            install_subtree(la, sb);
            install_subtree(lb, sa);
            return;
        }
        if (la) {
            mark_releasing_expr(a, false);
            invalidate_local_slot(la);
            return;
        }
        if (lb) {
            mark_releasing_expr(b, false);
            invalidate_local_slot(lb);
            return;
        }
    }

    void summarize_nested_lambda(const LambdaExpr* nested) {
        if (!nested) return;
        const CXXRecordDecl* cls = nested->getLambdaClass();
        if (!cls) return;

        llvm::DenseMap<const ValueDecl*, const Slot*> inner_tracked;
        bool captures_tracked_lambda = false;
        auto cap_it = nested->capture_begin();
        auto init_it = nested->capture_init_begin();
        for (; cap_it != nested->capture_end() && init_it != nested->capture_init_end();
             ++cap_it, ++init_it) {
            const LambdaCapture& cap = *cap_it;
            const Expr* init = *init_it;
            if (!init) continue;
            // Evaluate capture initializers in the enclosing lambda's context first so any
            // nested lambdas constructed inside init-captures are summarized before use.
            TraverseStmt(const_cast<Expr*>(init));
            if (cap.capturesVariable()) {
                if (type_has_known_lambda_summary_in_map(init->getType(), known_summaries)) {
                    captures_tracked_lambda = true;
                }
                if (cap.getCaptureKind() == LCK_ByCopy) {
                    mark_releasing_expr(init, false);
                } else if (cap.getCaptureKind() == LCK_ByRef) {
                    if (const Slot* outer = resolve_tracked(init)) {
                        if (const ValueDecl* inner_vd = cap.getCapturedVar()) {
                            inner_tracked[inner_vd] = outer;
                        }
                    }
                }
            }
        }
        if (inner_tracked.empty() && !captures_tracked_lambda) return;
        if (known_summaries.count(cls)) return;

        LambdaCaptureSummary summary;
        const CXXMethodDecl* op = nested->getCallOperator();
        bool analyzed_spec = false;
        if (op) {
            if (const FunctionTemplateDecl* tmpl = op->getDescribedFunctionTemplate()) {
                for (const FunctionDecl* spec : tmpl->specializations()) {
                    if (!spec || !spec->hasBody() || spec->isDependentContext()) continue;
                    LambdaBodyEffectAnalyzer analyzer(context, spec, nested, slots,
                                                      known_summaries, inner_tracked);
                    analyzer.TraverseStmt(spec->getBody());
                    analyzer.collect_into(summary);
                    auto spec_sum = std::make_unique<LambdaCaptureSummary>();
                    analyzer.collect_into(*spec_sum);
                    summary.spec_summaries[spec->getCanonicalDecl()] = std::move(spec_sum);
                    analyzed_spec = true;
                }
            }
        }
        if (!analyzed_spec && nested->getBody()) {
            LambdaBodyEffectAnalyzer analyzer(context, op, nested, slots, known_summaries,
                                              inner_tracked);
            analyzer.TraverseStmt(nested->getBody());
            analyzer.collect_into(summary);
        }
        known_summaries[cls] = std::move(summary);
    }

    bool traverse_compound_stmt_reachability(CompoundStmt* cs, bool initial_reachable) {
        if (!cs) return initial_reachable;
        bool reachable = initial_reachable;
        for (Stmt* child : cs->body()) {
            if (!child) continue;
            if (!reachable) {
                if (!stmt_contains_jump_target(child)) continue;
                if (isa<LabelStmt>(child) || isa<SwitchCase>(child)) {
                    reachable = true;
                } else if (auto* inner_cs = dyn_cast<CompoundStmt>(child)) {
                    reachable = traverse_compound_stmt_reachability(inner_cs, false);
                    continue;
                } else {
                    reachable = true;
                }
            }
            TraverseStmt(child);
            if (stmt_definitely_exits(child, current_op, context)) {
                reachable = false;
            }
        }
        return reachable;
    }

    void traverse_unreachable_stmt(Stmt* s) {
        if (!s || !stmt_contains_jump_target(s)) return;
        if (auto* cs = dyn_cast<CompoundStmt>(s)) {
            traverse_compound_stmt_reachability(cs, false);
            return;
        }
        TraverseStmt(s);
    }

public:
    LambdaBodyEffectAnalyzer(
        ASTContext& context,
        const FunctionDecl* current_op,
        const LambdaExpr* root_lam,
        SlotPool& slots,
        llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& known_summaries,
        const llvm::DenseMap<const ValueDecl*, const Slot*>& initial_tracked)
        : context(context),
          current_op(current_op),
          root_lam(root_lam),
          slots(slots),
          known_summaries(known_summaries) {
        for (const auto& [vd, outer] : initial_tracked) {
            if (!vd || !outer) continue;
            captured_vars.insert(vd);
            if (const auto* var = dyn_cast<VarDecl>(vd)) {
                tracked_slots[slots.get_root(var)] = outer;
            }
        }
        for (const auto& [vd, outer] : initial_tracked) {
            if (!vd || !outer) continue;
            if (const auto* bd = dyn_cast<BindingDecl>(vd)) {
                ref_targets[bd] = outer;
                if (outer->var) captured_vars.insert(outer->var);
                if (lookup_exact_or_ancestor_in(tracked_slots, outer) != outer) {
                    tracked_slots[outer] = outer;
                }
            }
        }
    }

    // Traverse children before visiting parent expressions so inline nested lambdas
    // (e.g., immediately-invoked `[&]{...}()`, `return [&]{...};`, `ScopeGuard([&]{...})`)
    // are summarized into `known_summaries` before their consuming/escaping parent is visited.
    bool shouldTraversePostOrder() const { return true; }

    void collect_into(LambdaCaptureSummary& summary) const {
        for (const Slot* s : releasing) {
            if (std::find(summary.ref_releasing_slots.begin(), summary.ref_releasing_slots.end(),
                          s) == summary.ref_releasing_slots.end()) {
                summary.ref_releasing_slots.push_back(s);
            }
        }
        for (const Slot* s : returned) {
            if (std::find(summary.ref_returned_slots.begin(), summary.ref_returned_slots.end(),
                          s) == summary.ref_returned_slots.end()) {
                summary.ref_returned_slots.push_back(s);
            }
        }
        for (const Slot* s : direct_returned) {
            if (std::find(summary.direct_returned_slots.begin(),
                          summary.direct_returned_slots.end(),
                          s) == summary.direct_returned_slots.end()) {
                summary.direct_returned_slots.push_back(s);
            }
        }
        if (has_non_direct_ret) {
            summary.has_non_direct_return = true;
        }
    }

    // Skip unevaluated operands (sizeof, decltype, noexcept, alignof, non-evaluated typeid).
    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
    bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
    bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
        if (e && !e->isPotentiallyEvaluated()) return true;
        return RecursiveASTVisitor::TraverseCXXTypeidExpr(e);
    }

    bool TraverseLambdaExpr(LambdaExpr* nested) {
        if (!nested) return true;
        if (nested == root_lam) {
            return TraverseStmt(nested->getBody());
        }
        // Constructing a nested lambda does not execute its body. Summarize it separately
        // so its release/return effects apply only if it is invoked or escapes.
        summarize_nested_lambda(nested);
        return true;
    }

    bool TraverseCompoundStmt(CompoundStmt* cs) {
        traverse_compound_stmt_reachability(cs, true);
        return true;
    }

    bool TraverseIfStmt(IfStmt* s) {
        if (!s) return true;
        if (!s->isConsteval()) {
            if (Stmt* init = s->getInit()) TraverseStmt(init);
            if (VarDecl* cond_var = s->getConditionVariable()) TraverseDecl(cond_var);
            if (Expr* cond = s->getCond()) TraverseStmt(cond);
        }
        const ConstBranch branch = classify_if_stmt(s, current_op, context);
        if (branch == ConstBranch::ThenOnly) {
            if (Stmt* th = s->getThen()) TraverseStmt(th);
            if (!s->isConstexpr() && !s->isConsteval()) {
                if (Stmt* el = s->getElse(); el && stmt_contains_jump_target(el)) {
                    auto then_tracked = tracked_slots;
                    auto then_ptrs = ptr_targets;
                    traverse_unreachable_stmt(el);
                    tracked_slots = intersect_tracked(then_tracked, tracked_slots);
                    intersect_ref_map(ptr_targets, then_ptrs);
                }
            }
            return true;
        }
        if (branch == ConstBranch::ElseOnly) {
            if (!s->isConstexpr() && !s->isConsteval()) {
                if (Stmt* th = s->getThen(); th && stmt_contains_jump_target(th)) {
                    auto saved_tracked = tracked_slots;
                    auto saved_ptrs = ptr_targets;
                    traverse_unreachable_stmt(th);
                    auto dead_tracked = std::move(tracked_slots);
                    auto dead_ptrs = std::move(ptr_targets);
                    tracked_slots = std::move(saved_tracked);
                    ptr_targets = std::move(saved_ptrs);
                    if (Stmt* el = s->getElse()) TraverseStmt(el);
                    tracked_slots = intersect_tracked(dead_tracked, tracked_slots);
                    intersect_ref_map(ptr_targets, dead_ptrs);
                    return true;
                }
            }
            if (Stmt* el = s->getElse()) TraverseStmt(el);
            return true;
        }

        auto saved_tracked = tracked_slots;
        auto saved_ptrs = ptr_targets;
        bool then_exits = false;
        if (Stmt* th = s->getThen()) {
            TraverseStmt(th);
            then_exits = stmt_definitely_exits(th, current_op, context);
        }
        auto then_tracked = std::move(tracked_slots);
        auto then_ptrs = std::move(ptr_targets);

        tracked_slots = std::move(saved_tracked);
        ptr_targets = std::move(saved_ptrs);
        bool else_exits = false;
        if (Stmt* el = s->getElse()) {
            TraverseStmt(el);
            else_exits = stmt_definitely_exits(el, current_op, context);
        }
        if (then_exits && else_exits) {
            tracked_slots = intersect_tracked(then_tracked, tracked_slots);
            intersect_ref_map(ptr_targets, then_ptrs);
        } else if (then_exits) {
            // Only the else branch falls through; keep current state.
        } else if (else_exits) {
            tracked_slots = std::move(then_tracked);
            ptr_targets = std::move(then_ptrs);
        } else {
            tracked_slots = intersect_tracked(then_tracked, tracked_slots);
            intersect_ref_map(ptr_targets, then_ptrs);
        }
        return true;
    }

    bool TraverseConditionalOperator(ConditionalOperator* op) {
        if (!op) return true;
        if (Expr* cond = op->getCond()) TraverseStmt(cond);
        bool cond_val = false;
        if (eval_const_bool_cond(op->getCond(), context, cond_val)) {
            if (Expr* taken = cond_val ? op->getTrueExpr() : op->getFalseExpr()) {
                TraverseStmt(taken);
            }
            return true;
        }
        auto saved_tracked = tracked_slots;
        auto saved_ptrs = ptr_targets;
        if (Expr* t = op->getTrueExpr()) TraverseStmt(t);
        auto then_tracked = std::move(tracked_slots);
        auto then_ptrs = std::move(ptr_targets);
        tracked_slots = std::move(saved_tracked);
        ptr_targets = std::move(saved_ptrs);
        if (Expr* f = op->getFalseExpr()) TraverseStmt(f);
        tracked_slots = intersect_tracked(then_tracked, tracked_slots);
        intersect_ref_map(ptr_targets, then_ptrs);
        return true;
    }

    bool TraverseBinaryConditionalOperator(BinaryConditionalOperator* op) {
        if (!op) return true;
        if (Expr* common = op->getCommon()) TraverseStmt(common);
        bool cond_val = false;
        if (eval_const_bool_cond(op->getCommon(), context, cond_val)) {
            if (!cond_val) {
                if (Expr* f = op->getFalseExpr()) TraverseStmt(f);
            }
            return true;
        }
        auto saved_tracked = tracked_slots;
        auto saved_ptrs = ptr_targets;
        if (Expr* f = op->getFalseExpr()) TraverseStmt(f);
        tracked_slots = intersect_tracked(saved_tracked, tracked_slots);
        intersect_ref_map(ptr_targets, saved_ptrs);
        return true;
    }

    bool TraverseBinaryOperator(BinaryOperator* bin) {
        if (!bin) return true;
        if (bin->getOpcode() == BO_LAnd || bin->getOpcode() == BO_LOr) {
            if (Expr* lhs = bin->getLHS()) TraverseStmt(lhs);
            bool lhs_val = false;
            if (eval_const_bool_cond(bin->getLHS(), context, lhs_val)) {
                const bool rhs_executed = (bin->getOpcode() == BO_LAnd) ? lhs_val : !lhs_val;
                if (rhs_executed) {
                    if (Expr* rhs = bin->getRHS()) TraverseStmt(rhs);
                }
                return true;
            }
            auto saved_tracked = tracked_slots;
            auto saved_ptrs = ptr_targets;
            if (Expr* rhs = bin->getRHS()) TraverseStmt(rhs);
            tracked_slots = intersect_tracked(saved_tracked, tracked_slots);
            intersect_ref_map(ptr_targets, saved_ptrs);
            return true;
        }
        return RecursiveASTVisitor::TraverseBinaryOperator(bin);
    }

    bool TraverseWhileStmt(WhileStmt* s) {
        if (!s) return true;
        if (VarDecl* cv = s->getConditionVariable()) TraverseDecl(cv);
        if (Expr* cond = s->getCond()) TraverseStmt(cond);
        bool cond_val = false;
        if (eval_const_bool_cond(s->getCond(), context, cond_val) && !cond_val) {
            if (Stmt* body = s->getBody(); body && stmt_contains_jump_target(body)) {
                auto saved_tracked = tracked_slots;
                auto saved_ptrs = ptr_targets;
                traverse_unreachable_stmt(body);
                tracked_slots = intersect_tracked(saved_tracked, tracked_slots);
                intersect_ref_map(ptr_targets, saved_ptrs);
            }
            return true;
        }
        auto pre_tracked = tracked_slots;
        auto pre_ptrs = ptr_targets;
        if (Stmt* body = s->getBody()) TraverseStmt(body);
        tracked_slots = intersect_tracked(pre_tracked, tracked_slots);
        intersect_ref_map(ptr_targets, pre_ptrs);
        return true;
    }

    bool TraverseForStmt(ForStmt* s) {
        if (!s) return true;
        if (Stmt* init = s->getInit()) TraverseStmt(init);
        if (VarDecl* cv = s->getConditionVariable()) TraverseDecl(cv);
        if (Expr* cond = s->getCond()) TraverseStmt(cond);
        bool cond_val = false;
        if (s->getCond() && eval_const_bool_cond(s->getCond(), context, cond_val) && !cond_val) {
            if (Stmt* body = s->getBody(); body && stmt_contains_jump_target(body)) {
                auto saved_tracked = tracked_slots;
                auto saved_ptrs = ptr_targets;
                traverse_unreachable_stmt(body);
                tracked_slots = intersect_tracked(saved_tracked, tracked_slots);
                intersect_ref_map(ptr_targets, saved_ptrs);
            }
            return true;
        }
        auto pre_tracked = tracked_slots;
        auto pre_ptrs = ptr_targets;
        if (Stmt* body = s->getBody()) TraverseStmt(body);
        if (Expr* inc = s->getInc()) {
            if (!s->getBody() ||
                !(stmt_definitely_exits(s->getBody(), current_op, context) &&
                  !stmt_contains_direct_continue(s->getBody(), current_op, context))) {
                TraverseStmt(inc);
            }
        }
        tracked_slots = intersect_tracked(pre_tracked, tracked_slots);
        intersect_ref_map(ptr_targets, pre_ptrs);
        return true;
    }

    bool TraverseDoStmt(DoStmt* s) {
        if (!s) return true;
        if (Stmt* body = s->getBody()) TraverseStmt(body);
        if (!s->getBody() ||
            !(stmt_definitely_exits(s->getBody(), current_op, context) &&
              !stmt_contains_direct_continue(s->getBody(), current_op, context))) {
            if (Expr* cond = s->getCond()) TraverseStmt(cond);
        }
        return true;
    }

    bool TraverseCXXForRangeStmt(CXXForRangeStmt* s) {
        if (!s) return true;
        if (Stmt* init = s->getInit()) TraverseStmt(init);
        if (Stmt* range = s->getRangeStmt()) TraverseStmt(range);
        if (Stmt* begin = s->getBeginStmt()) TraverseStmt(begin);
        if (Stmt* end = s->getEndStmt()) TraverseStmt(end);
        if (Expr* cond = s->getCond()) TraverseStmt(cond);
        auto pre_tracked = tracked_slots;
        auto pre_ptrs = ptr_targets;
        if (Stmt* loop_var = s->getLoopVarStmt()) TraverseStmt(loop_var);
        if (Stmt* body = s->getBody()) TraverseStmt(body);
        if (Expr* inc = s->getInc()) TraverseStmt(inc);
        tracked_slots = intersect_tracked(pre_tracked, tracked_slots);
        intersect_ref_map(ptr_targets, pre_ptrs);
        return true;
    }

    bool TraverseSwitchStmt(SwitchStmt* s) {
        if (!s) return true;
        if (Stmt* init = s->getInit()) TraverseStmt(init);
        if (VarDecl* cv = s->getConditionVariable()) TraverseDecl(cv);
        if (Expr* cond = s->getCond()) TraverseStmt(cond);
        llvm::APSInt cond_val;
        bool all_cases_eval = false;
        if (eval_const_int(s->getCond(), context, cond_val) && !stmt_contains_label(s->getBody())) {
            const SwitchCase* target =
                find_matching_switch_case(s, cond_val, context, all_cases_eval);
            if (all_cases_eval) {
                if (!target) return true;
                if (auto* cs = dyn_cast_or_null<CompoundStmt>(s->getBody())) {
                    bool found = false;
                    for (Stmt* child : cs->body()) {
                        const SwitchCase* cur = dyn_cast_or_null<SwitchCase>(child);
                        while (cur && cur != target) {
                            cur = dyn_cast_or_null<SwitchCase>(cur->getSubStmt());
                        }
                        if (cur == target) {
                            found = true;
                            break;
                        }
                    }
                    if (found) {
                        bool active = false;
                        bool has_early_break = false;
                        bool exited_via_return = false;
                        TrackedMap early_break_tracked;
                        RefMap early_break_ptrs;
                        auto record_early_break = [&](const TrackedMap& t, const RefMap& p) {
                            if (!has_early_break) {
                                early_break_tracked = t;
                                early_break_ptrs = p;
                                has_early_break = true;
                            } else {
                                early_break_tracked = intersect_tracked(early_break_tracked, t);
                                intersect_ref_map(early_break_ptrs, p);
                            }
                        };
                        for (Stmt* child : cs->body()) {
                            if (!child) continue;
                            Stmt* to_visit = nullptr;
                            if (!active) {
                                const SwitchCase* cur = dyn_cast<SwitchCase>(child);
                                while (cur && cur != target) {
                                    cur = dyn_cast_or_null<SwitchCase>(cur->getSubStmt());
                                }
                                if (cur != target) continue;
                                active = true;
                                to_visit = const_cast<SwitchCase*>(target)->getSubStmt();
                                if (!to_visit) continue;
                            } else {
                                to_visit = child;
                            }
                            auto pre_st_tracked = tracked_slots;
                            auto pre_st_ptrs = ptr_targets;
                            TraverseStmt(to_visit);
                            if (stmt_definitely_returns(to_visit, current_op, context)) {
                                exited_via_return = true;
                                break;
                            }
                            if (stmt_definitely_exits(to_visit, current_op, context)) {
                                break;
                            }
                            if (stmt_contains_direct_break(to_visit, current_op, context)) {
                                record_early_break(pre_st_tracked, pre_st_ptrs);
                            }
                        }
                        if (has_early_break) {
                            if (exited_via_return) {
                                tracked_slots = std::move(early_break_tracked);
                                ptr_targets = std::move(early_break_ptrs);
                            } else {
                                tracked_slots = intersect_tracked(tracked_slots, early_break_tracked);
                                intersect_ref_map(ptr_targets, early_break_ptrs);
                            }
                        }
                        return true;
                    }
                }
            }
        }
        auto pre_tracked = tracked_slots;
        auto pre_ptrs = ptr_targets;
        if (auto* cs = dyn_cast_or_null<CompoundStmt>(s->getBody())) {
            auto exit_tracked = pre_tracked;
            auto exit_ptrs = pre_ptrs;
            bool prev_exited = true;
            for (Stmt* child : cs->body()) {
                if (!child) continue;
                if (isa<SwitchCase>(child)) {
                    if (prev_exited) {
                        tracked_slots = pre_tracked;
                        ptr_targets = pre_ptrs;
                    } else {
                        tracked_slots = intersect_tracked(tracked_slots, pre_tracked);
                        intersect_ref_map(ptr_targets, pre_ptrs);
                    }
                } else if (prev_exited) {
                    if (!stmt_contains_jump_target(child)) continue;
                    tracked_slots = pre_tracked;
                    ptr_targets = pre_ptrs;
                    if (auto* inner_cs = dyn_cast<CompoundStmt>(child)) {
                        const bool fell_through =
                            traverse_compound_stmt_reachability(inner_cs, false);
                        prev_exited = !fell_through;
                        continue;
                    }
                }
                TraverseStmt(child);
                if (stmt_definitely_returns(child, current_op, context)) {
                    prev_exited = true;
                } else if (stmt_definitely_exits(child, current_op, context)) {
                    exit_tracked = intersect_tracked(exit_tracked, tracked_slots);
                    intersect_ref_map(exit_ptrs, ptr_targets);
                    prev_exited = true;
                } else {
                    prev_exited = false;
                }
            }
            if (!prev_exited) {
                exit_tracked = intersect_tracked(exit_tracked, tracked_slots);
                intersect_ref_map(exit_ptrs, ptr_targets);
            }
            tracked_slots = std::move(exit_tracked);
            ptr_targets = std::move(exit_ptrs);
        } else if (Stmt* body = s->getBody()) {
            TraverseStmt(body);
            tracked_slots = intersect_tracked(pre_tracked, tracked_slots);
            intersect_ref_map(ptr_targets, pre_ptrs);
        }
        return true;
    }

    bool VisitVarDecl(VarDecl* vd) {
        if (!vd || !vd->hasInit()) return true;
        if (!vd->hasLocalStorage()) {
            mark_releasing_expr(vd->getInit(), false);
            mark_releasing_lambda_expr(vd->getInit());
            return true;
        }
        const Expr* init = strip_wrappers(vd->getInit());
        if (vd->getType()->isReferenceType()) {
            if (const Slot* target = resolve_local_slot(init)) {
                ref_targets[vd] = target;
            } else if (const Slot* outer = resolve_tracked(init)) {
                temp_ref_tracked[vd] = outer;
            }
            return true;
        }
        if (vd->getType()->isPointerType()) {
            if (const auto* un = dyn_cast_or_null<UnaryOperator>(init);
                un && un->getOpcode() == UO_AddrOf) {
                if (const Slot* target = resolve_local_slot(un->getSubExpr())) {
                    ptr_targets[vd] = target;
                    return true;
                }
            } else if (const auto* ref = dyn_cast_or_null<DeclRefExpr>(init)) {
                if (auto it = ptr_targets.find(ref->getDecl()); it != ptr_targets.end()) {
                    ptr_targets[vd] = it->second;
                    return true;
                }
            }
        }
        if (current_op && is_in_current_fn(vd, current_op)) {
            TrackedSubtree snap = snapshot_expr(vd->getInit());
            if (!snap.empty()) {
                install_subtree(slots.get_root(vd), snap);
            }
        }
        return true;
    }

    bool VisitBinaryOperator(BinaryOperator* bin) {
        if (!bin) return true;
        if (bin->getOpcode() == BO_Assign) {
            handle_assign(bin->getLHS(), bin->getRHS());
        } else if (bin->isCompoundAssignmentOp()) {
            const Expr* lhs = strip_wrappers(bin->getLHS());
            if (const auto* ref = dyn_cast_or_null<DeclRefExpr>(lhs)) {
                ptr_targets.erase(ref->getDecl());
            }
            if (const Slot* lhs_local = resolve_local_slot(lhs)) {
                invalidate_local_slot(lhs_local);
            }
        }
        return true;
    }

    bool VisitUnaryOperator(UnaryOperator* un) {
        if (un && un->isIncrementDecrementOp()) {
            const Expr* sub = strip_wrappers(un->getSubExpr());
            if (const auto* ref = dyn_cast_or_null<DeclRefExpr>(sub)) {
                ptr_targets.erase(ref->getDecl());
            }
            if (const Slot* sub_local = resolve_local_slot(sub)) {
                invalidate_local_slot(sub_local);
            }
        }
        return true;
    }

    bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr* op) {
        if (!op) return true;
        if (op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            handle_assign(op->getArg(0), op->getArg(1));
        } else if ((op->isAssignmentOp() || op->getOperator() == OO_PlusPlus ||
                    op->getOperator() == OO_MinusMinus) &&
                   op->getNumArgs() >= 1) {
            if (const Slot* lhs_local = resolve_local_slot(op->getArg(0))) {
                invalidate_local_slot(lhs_local);
            }
        }
        return true;
    }

    bool VisitCallExpr(CallExpr* call) {
        if (!call || is_std_move_or_forward(call)) return true;
        const bool is_local_identity_assign = [&]() -> bool {
            const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
            if (!op || op->getOperator() != OO_Equal || op->getNumArgs() < 2) return false;
            const auto* md = dyn_cast_or_null<CXXMethodDecl>(op->getDirectCallee());
            if (!md || is_raii_class(md->getParent()) ||
                !is_fieldwise_identity_copy_or_move_assign(md)) {
                return false;
            }
            const Expr* lhs = strip_wrappers(op->getArg(0));
            const auto* ref = dyn_cast_or_null<DeclRefExpr>(lhs);
            const auto* vd = ref ? dyn_cast_or_null<VarDecl>(ref->getDecl()) : nullptr;
            return vd && current_op && is_in_current_fn(vd, current_op) &&
                   !vd->getType()->isReferenceType();
        }();
        if (!is_local_identity_assign) {
            const LambdaCaptureSummary* direct_lam_call_sum = lookup_lambda_call_summary(call);
            const bool is_direct_lam_mcall =
                direct_lam_call_sum && isa<CXXMemberCallExpr>(call);
            const bool is_direct_lam_opcall =
                direct_lam_call_sum && isa<CXXOperatorCallExpr>(call);
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                if (is_direct_lam_mcall) {
                    for (const Slot* s : direct_lam_call_sum->ref_releasing_slots) {
                        releasing.insert(s);
                    }
                } else {
                    mark_releasing_lambda_expr(mcall->getImplicitObjectArgument());
                }
            }
            for (unsigned a = 0; a < call->getNumArgs(); ++a) {
                if (a == 0 && is_direct_lam_opcall) {
                    for (const Slot* s : direct_lam_call_sum->ref_releasing_slots) {
                        releasing.insert(s);
                    }
                } else {
                    mark_releasing_lambda_expr(call->getArg(a));
                }
            }
        }
        const FunctionDecl* callee = call->getDirectCallee();
        if (!callee) {
            // Indirect or unresolved/dependent call (e.g., function pointer or generic callable).
            for (const Expr* arg : call->arguments()) {
                mark_releasing_expr(arg, true);
            }
            return true;
        }

        SwapCallInfo swap_info;
        if (classify_swap_call(call, swap_info)) {
            auto unwrap_swap_arg = [&](const Expr* arg) -> const Expr* {
                if (!swap_info.is_iter_swap) return arg;
                const Expr* cur = strip_wrappers(arg);
                while (const auto* bin = dyn_cast_or_null<BinaryOperator>(cur)) {
                    if (bin->getOpcode() == BO_Comma) {
                        cur = strip_wrappers(bin->getRHS());
                        continue;
                    }
                    break;
                }
                if (const auto* un = dyn_cast_or_null<UnaryOperator>(cur);
                    un && un->getOpcode() == UO_AddrOf) {
                    return un->getSubExpr();
                }
                return arg;
            };
            handle_swap(unwrap_swap_arg(swap_info.arg0), unwrap_swap_arg(swap_info.arg1));
            return true;
        }

        if (is_global_or_std_ns(callee) && callee->getIdentifier()) {
            if (callee->getName() == "exchange" && call->getNumArgs() >= 2) {
                exchange_old_subtrees[call] = snapshot_expr(call->getArg(0));
                handle_assign(call->getArg(0), call->getArg(1));
                return true;
            }
            if (callee->getName() == "get" && call->getNumArgs() == 1) {
                return true;
            }
        }

        if (!builtin_release_kind(callee).empty() && call->getNumArgs() >= 1) {
            mark_releasing_expr(call->getArg(0), false);
        }
        if (is_fd_taking_wrapper(callee) && call->getNumArgs() >= 1) {
            mark_releasing_expr(call->getArg(0), false);
        }
        if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
            mark_releasing_expr(call->getArg(2), false);
        }

        const unsigned offset = call_arg_offset(call, callee);
        for (unsigned p = 0; p < callee->getNumParams() && (p + offset) < call->getNumArgs(); ++p) {
            if (!find_param_annotation(callee, p, kReleasePrefix).empty() ||
                !find_param_annotation(callee, p, kEscapePrefix).empty()) {
                mark_releasing_expr(call->getArg(p + offset), true);
            }
        }

        // Invoking an opaque callable object (e.g., std::function or custom functor) with a
        // captured handle may release or escape it.
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
            op && op->getOperator() == OO_Call) {
            for (unsigned a = 1; a < op->getNumArgs(); ++a) {
                mark_releasing_expr(op->getArg(a), true);
            }
            return true;
        }

        // VisitCXXOperatorCallExpr handles operator=, compound assignments, and ++/-- right
        // after VisitCallExpr; do not pre-invalidate their operands here.
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call)) {
            if (op->isAssignmentOp() || op->getOperator() == OO_PlusPlus ||
                op->getOperator() == OO_MinusMinus) {
                return true;
            }
        }

        // Handle explicit `obj.operator=(rhs)` member calls just like `obj = rhs`.
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            if (md && !md->isStatic() && md->getOverloadedOperator() == OO_Equal &&
                mcall->getNumArgs() >= 1) {
                handle_assign(mcall->getImplicitObjectArgument(), mcall->getArg(0));
                return true;
            }
            if (md && !md->isConst() && !md->isStatic() &&
                md->getOverloadedOperator() != OO_Call) {
                if (const Slot* obj_slot =
                        resolve_local_slot(mcall->getImplicitObjectArgument())) {
                    invalidate_local_slot(obj_slot);
                }
            }
        }

        // Passing a tracked local/captured slot by non-const lvalue reference or via `&slot` to
        // a non-const pointer parameter may overwrite its value.
        if (!lookup_lambda_call_summary(call)) {
            for (unsigned p = 0; p < callee->getNumParams() && (p + offset) < call->getNumArgs();
                 ++p) {
                invalidate_mutated_arg(callee->getParamDecl(p), call->getArg(p + offset));
            }
        }
        return true;
    }

    bool VisitCXXConstructExpr(CXXConstructExpr* ctor) {
        if (!ctor) return true;
        const CXXConstructorDecl* decl = ctor->getConstructor();
        const bool raii = decl && is_raii_class(decl->getParent());
        const bool is_lambda_copy_or_move = decl && decl->getParent() &&
                                            decl->getParent()->isLambda() &&
                                            decl->isCopyOrMoveConstructor();
        const bool is_identity_copy_or_move =
            decl && !raii && is_fieldwise_identity_copy_or_move_ctor(decl);
        for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
            if (!is_lambda_copy_or_move && !is_identity_copy_or_move) {
                mark_releasing_lambda_expr(ctor->getArg(i));
            }
            const bool annotated =
                decl && (!find_param_annotation(decl, i, kReleasePrefix).empty() ||
                         !find_param_annotation(decl, i, kEscapePrefix).empty());
            if (raii || annotated) {
                mark_releasing_expr(ctor->getArg(i), annotated);
            }
            if (decl && !is_lambda_copy_or_move && !is_identity_copy_or_move &&
                i < decl->getNumParams()) {
                invalidate_mutated_arg(decl->getParamDecl(i), ctor->getArg(i));
            }
        }
        return true;
    }

    void visit_aggregate_init(const Expr* raw_expr) {
        AggregateInitInfo agg;
        if (!get_aggregate_init_info(raw_expr, agg)) return;
        const CXXRecordDecl* rec = !agg.type.isNull() ? agg.type->getAsCXXRecordDecl() : nullptr;
        if (is_raii_class(rec) || (!agg.type.isNull() && agg.type->isArrayType())) {
            for (const Expr* init : agg.inits) {
                mark_releasing_expr(init, false);
                mark_releasing_lambda_expr(init);
            }
        }
    }

    bool VisitInitListExpr(InitListExpr* init_list) {
        if (init_list) visit_aggregate_init(init_list);
        return true;
    }

    bool VisitCXXParenListInitExpr(CXXParenListInitExpr* paren_init) {
        if (paren_init) visit_aggregate_init(paren_init);
        return true;
    }

    bool VisitCXXNewExpr(CXXNewExpr* ne) {
        if (ne && ne->hasInitializer()) {
            mark_releasing_expr(ne->getInitializer(), false);
            mark_releasing_lambda_expr(ne->getInitializer());
        }
        return true;
    }

    bool VisitReturnStmt(ReturnStmt* ret) {
        if (ret && ret->getRetValue()) {
            mark_releasing_lambda_expr(ret->getRetValue());
            if (!collect_direct_return_slots(ret->getRetValue(), direct_returned)) {
                has_non_direct_ret = true;
            }
            llvm::SmallVector<const Slot*, 4> ret_slots;
            collect_tracked_in_expr(ret->getRetValue(), ret_slots, false);
            for (const Slot* s : ret_slots) {
                returned.insert(s);
            }
        }
        return true;
    }
};

// Pre-collect summaries for all lambdas constructed directly inside `fn`.
class LambdaSummaryCollector : public RecursiveASTVisitor<LambdaSummaryCollector> {
    ASTContext& context;
    const FunctionDecl* fn;
    SlotPool& slots;
    llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& summaries;
    const llvm::DenseSet<const Stmt*>& unevaluated;

    bool has_known_lambda_summary(QualType qt) const {
        return type_has_known_lambda_summary_in_map(qt, summaries);
    }

    void summarize_lambda(const LambdaExpr* lam) {
        if (!lam || unevaluated.count(lam)) return;
        const CXXRecordDecl* cls = lam->getLambdaClass();
        if (!cls) return;

        llvm::DenseMap<const ValueDecl*, const Slot*> tracked;
        bool captures_tracked_lambda = false;
        auto cap_it = lam->capture_begin();
        auto init_it = lam->capture_init_begin();
        for (; cap_it != lam->capture_end() && init_it != lam->capture_init_end();
             ++cap_it, ++init_it) {
            const LambdaCapture& cap = *cap_it;
            const Expr* init = *init_it;
            if (!init || !cap.capturesVariable()) continue;
            if (has_known_lambda_summary(init->getType())) {
                captures_tracked_lambda = true;
            }
            if (cap.getCaptureKind() != LCK_ByRef) continue;
            const Slot* outer_slot = extract_direct_slot(init, fn, slots);
            if (!outer_slot) continue;
            if (const ValueDecl* inner_vd = cap.getCapturedVar()) {
                tracked[inner_vd] = outer_slot;
            }
        }
        if (tracked.empty() && !captures_tracked_lambda) return;

        LambdaCaptureSummary summary;
        const CXXMethodDecl* op = lam->getCallOperator();
        bool analyzed_spec = false;
        if (op) {
            if (const FunctionTemplateDecl* tmpl = op->getDescribedFunctionTemplate()) {
                for (const FunctionDecl* spec : tmpl->specializations()) {
                    if (!spec || !spec->hasBody() || spec->isDependentContext()) continue;
                    LambdaBodyEffectAnalyzer analyzer(context, spec, lam, slots, summaries,
                                                      tracked);
                    analyzer.TraverseStmt(spec->getBody());
                    analyzer.collect_into(summary);
                    auto spec_sum = std::make_unique<LambdaCaptureSummary>();
                    analyzer.collect_into(*spec_sum);
                    summary.spec_summaries[spec->getCanonicalDecl()] = std::move(spec_sum);
                    analyzed_spec = true;
                }
            }
        }
        if (!analyzed_spec && lam->getBody()) {
            LambdaBodyEffectAnalyzer analyzer(context, op, lam, slots, summaries, tracked);
            analyzer.TraverseStmt(lam->getBody());
            analyzer.collect_into(summary);
        }
        summaries[cls] = std::move(summary);
    }

public:
    LambdaSummaryCollector(ASTContext& context,
                           const FunctionDecl* fn,
                           SlotPool& slots,
                           llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& summaries,
                           const llvm::DenseSet<const Stmt*>& unevaluated)
        : context(context),
          fn(fn),
          slots(slots),
          summaries(summaries),
          unevaluated(unevaluated) {}

    bool TraverseLambdaExpr(LambdaExpr* lam) {
        if (!lam) return true;
        for (Expr* init : lam->capture_inits()) {
            if (init) TraverseStmt(init);
        }
        summarize_lambda(lam);
        return true;
    }
};

class ResourceLeakGateVisitor : public RecursiveASTVisitor<ResourceLeakGateVisitor> {
    ASTContext& context;
    std::string checkout;
    llvm::DenseSet<const FunctionDecl*> analyzed_fns;
    llvm::DenseSet<std::tuple<unsigned, uint8_t, uint64_t>> reported;
    SlotPool* current_slots = nullptr;
    const llvm::DenseSet<const Stmt*>* current_escaped_cond_exprs = nullptr;
    const llvm::DenseSet<const Stmt*>* current_release_arg_commas = nullptr;
    const llvm::DenseSet<const Stmt*>* current_consumed_inits = nullptr;
    const llvm::DenseSet<const CallExpr*>* current_consumed_move_wrappers = nullptr;
    const llvm::DenseMap<const CXXConstructExpr*, llvm::SmallVector<const FieldDecl*, 2>>*
        current_consumed_ctor_fields = nullptr;
    const llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>>*
        current_consumed_agg_fields = nullptr;
    const llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo>* current_dmi_parents = nullptr;
    const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>* current_lambda_summaries =
        nullptr;
    const Slot* current_dmi_this_slot = nullptr;
    SourceLocation current_inline_eval_loc;
    const Expr* current_inline_eval_expr = nullptr;
    bool in_inline_eval = false;
    llvm::SmallPtrSet<const Expr*, 4> active_inline_exprs;
    mutable std::unordered_map<const CXXConstructorDecl*, CtorParamSummary> ctor_param_cache;

public:
    static constexpr llvm::StringLiteral gate_name = "resource";
    safecpp_plugin::GateWarnings warnings;

    ResourceLeakGateVisitor(ASTContext& context, llvm::StringRef checkout)
        : context(context), checkout(checkout.str()) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    bool VisitFunctionDecl(FunctionDecl* fn) {
        if (!fn || !fn->hasBody() || fn->isDependentContext() ||
            fn->getDescribedFunctionTemplate() || fn->isDefaulted() || fn->isDeleted()) {
            return true;
        }
        if (!analyzed_fns.insert(fn).second) return true;
        if (!safecpp_plugin::is_in_scope(context, checkout, fn->getLocation())) return true;
        analyze_function(fn);
        return true;
    }

    bool VisitLambdaExpr(LambdaExpr* lam) {
        if (!lam) return true;
        CXXMethodDecl* op = lam->getCallOperator();
        if (!op) return true;
        if (FunctionTemplateDecl* tmpl = op->getDescribedFunctionTemplate()) {
            for (FunctionDecl* spec : tmpl->specializations()) {
                if (!spec || !spec->hasBody() || spec->isDependentContext()) continue;
                if (!analyzed_fns.insert(spec).second) continue;
                if (!safecpp_plugin::is_in_scope(context, checkout, lam->getBeginLoc())) continue;
                analyze_function(spec);
            }
            return true;
        }
        if (!op->hasBody() || op->isDependentContext()) return true;
        if (!analyzed_fns.insert(op).second) return true;
        if (!safecpp_plugin::is_in_scope(context, checkout, lam->getBeginLoc())) return true;
        analyze_function(op);
        return true;
    }

private:
    uint64_t slot_diag_key(const Slot* slot) const {
        if (!slot) return 0;
        if (slot->is_const_fd()) {
            return (1ULL << 63) ^
                   (static_cast<uint64_t>(slot->const_fd) * 0x9e3779b97f4a7c15ULL);
        }
        if (slot->is_temp_fd()) {
            const auto& sm = context.getSourceManager();
            const uint64_t loc_raw =
                sm.getExpansionLoc(slot->temp_expr->getBeginLoc()).getRawEncoding();
            return (1ULL << 62) ^ (loc_raw * 0x9e3779b97f4a7c15ULL);
        }
        if (slot->is_exchange_result()) {
            const auto& sm = context.getSourceManager();
            uint64_t h = (1ULL << 61) ^
                         (sm.getExpansionLoc(slot->exchange_expr->getBeginLoc()).getRawEncoding() *
                          0x9e3779b97f4a7c15ULL);
            for (const FieldStep& step : slot->path) {
                const uint64_t step_val =
                    step.field ? sm.getExpansionLoc(step.field->getLocation()).getRawEncoding()
                               : static_cast<uint64_t>(step.synthetic_index + 1);
                h = h * 0x9e3779b97f4a7c15ULL ^
                    (step_val + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
            }
            return h;
        }
        if (slot->is_init_obj()) {
            const auto& sm = context.getSourceManager();
            uint64_t h = (1ULL << 60) ^
                         (sm.getExpansionLoc(slot->init_obj_expr->getBeginLoc()).getRawEncoding() *
                          0x9e3779b97f4a7c15ULL);
            for (const FieldStep& step : slot->path) {
                const uint64_t step_val =
                    step.field ? sm.getExpansionLoc(step.field->getLocation()).getRawEncoding()
                               : static_cast<uint64_t>(step.synthetic_index + 1);
                h = h * 0x9e3779b97f4a7c15ULL ^
                    (step_val + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
            }
            return h;
        }
        if (!slot->var) return 0;
        const auto& sm = context.getSourceManager();
        uint64_t h = sm.getExpansionLoc(slot->var->getLocation()).getRawEncoding();
        for (const FieldStep& step : slot->path) {
            const uint64_t step_val =
                step.field ? sm.getExpansionLoc(step.field->getLocation()).getRawEncoding()
                           : static_cast<uint64_t>(step.synthetic_index + 1);
            h = h * 0x9e3779b97f4a7c15ULL ^
                (step_val + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
        }
        return h;
    }

    SourceLocation default_arg_loc(const CXXDefaultArgExpr* dae) const {
        if (!dae) return SourceLocation();
        return dae->getUsedLocation().isValid() ? dae->getUsedLocation() : dae->getBeginLoc();
    }

    SourceLocation default_init_loc(const CXXDefaultInitExpr* die) const {
        if (!die) return SourceLocation();
        return die->getUsedLocation().isValid() ? die->getUsedLocation() : die->getBeginLoc();
    }

    void emit_key(SourceLocation loc,
                  DiagKind kind,
                  llvm::StringRef message,
                  uint64_t key_id,
                  SourceRange range = SourceRange()) {
        if (current_inline_eval_loc.isValid()) {
            loc = current_inline_eval_loc;
            range = SourceRange();
        }
        if (!safecpp_plugin::is_in_scope(context, checkout, loc)) return;
        const auto& sm = context.getSourceManager();
        const SourceLocation exp = sm.getExpansionLoc(loc);
        if (!reported.insert({exp.getRawEncoding(), static_cast<uint8_t>(kind), key_id}).second) {
            return;
        }
        warnings.report(context, exp, message, range);
    }

    const Slot* resolve_direct_slot(const Expr* expr,
                                    const FunctionDecl* fn,
                                    const CfgState* state = nullptr) const {
        return extract_direct_slot(expr, fn, *current_slots, current_dmi_this_slot, state);
    }

    void emit(SourceLocation loc,
              DiagKind kind,
              llvm::StringRef message,
              SourceLocation key_loc = SourceLocation(),
              SourceRange range = SourceRange()) {
        const auto& sm = context.getSourceManager();
        const SourceLocation key_exp =
            key_loc.isValid() ? sm.getExpansionLoc(key_loc) : SourceLocation();
        emit_key(loc, kind, message, key_exp.getRawEncoding(), range);
    }

    void emit_slot(SourceLocation loc,
                   DiagKind kind,
                   llvm::StringRef message,
                   const Slot* key_slot,
                   SourceRange range = SourceRange()) {
        emit_key(loc, kind, message, slot_diag_key(key_slot), range);
    }

    // Extract out-param target slot from `&v` / `&h.fd` or `v` / `h.fd` (for pointer or ref out-param).
    const Slot* extract_out_param_slot(const Expr* arg,
                                       const ParmVarDecl* param,
                                       const FunctionDecl* fn) const {
        arg = strip_wrappers(arg);
        if (!arg || !param) return nullptr;
        if (const Expr* sel = resolve_const_conditional_branch(arg, context)) {
            return extract_out_param_slot(sel, param, fn);
        }
        if (param->getType()->isReferenceType()) {
            return resolve_direct_slot(arg, fn);
        }
        if (param->getType()->isPointerType()) {
            if (const auto* un = dyn_cast<UnaryOperator>(arg);
                un && un->getOpcode() == UO_AddrOf) {
                return resolve_direct_slot(un->getSubExpr(), fn);
            }
        }
        return nullptr;
    }

    enum class SignalfdMode : uint8_t {
        None,
        Acquire,
        ReconfigConst,
        ReconfigSlot,
        MaybeAcquireReconfigSlot,
    };

    bool is_borrowed_param_slot(const Slot* slot, const CfgState& state) const {
        if (!slot) return false;
        for (const Slot* m : state.alias_group(slot)) {
            if (m->has_param_root()) return true;
        }
        return false;
    }

    bool is_same_dup_target(const CallExpr* call,
                            const FunctionDecl* fn,
                            const CfgState& state,
                            const Slot* dst_slot) const {
        if (!call || call->getNumArgs() < 2) return false;
        const Expr* arg0 = call->getArg(0);
        const Expr* arg1 = call->getArg(1);
        int64_t src_cval = 0, dst_cval = 0;
        if (eval_int_const(arg0, src_cval) && eval_int_const(arg1, dst_cval)) {
            return src_cval == dst_cval;
        }
        if (!dst_slot) return false;
        const Slot* src_slot = find_const_fd_slot_for_expr(arg0);
        if (!src_slot) {
            src_slot = resolve_result_slot(arg0, fn, &state);
        }
        if (!src_slot) return false;
        return src_slot == dst_slot || state.are_aliased(src_slot, dst_slot);
    }

    bool signalfd_arg_may_acquire(const Expr* expr,
                                  const FunctionDecl* fn,
                                  const CfgState& state,
                                  unsigned depth = 0) const {
        if (!expr || depth > 8) return false;
        expr = strip_wrappers(expr);
        if (!expr) return false;
        int64_t cval = 0;
        if (eval_int_const(expr, cval)) {
            return cval == -1;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType() && !is_boolean_converting_cast(cast_expr)) {
                return signalfd_arg_may_acquire(cast_expr->getSubExpr(), fn, state, depth + 1);
            }
            return false;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr); bin && bin->getOpcode() == BO_Comma) {
            return signalfd_arg_may_acquire(bin->getRHS(), fn, state, depth + 1);
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            return signalfd_arg_may_acquire(sel, fn, state, depth + 1);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            return signalfd_arg_may_acquire(cond->getTrueExpr(), fn, state, depth + 1) ||
                   signalfd_arg_may_acquire(cond->getFalseExpr(), fn, state, depth + 1);
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            return signalfd_arg_may_acquire(bcond->getCommon(), fn, state, depth + 1) ||
                   signalfd_arg_may_acquire(bcond->getFalseExpr(), fn, state, depth + 1);
        }
        if (const Slot* s = resolve_result_slot(expr, fn, &state)) {
            if (is_borrowed_param_slot(s, state)) return false;
            return state.get_slot(s).has(ResourceValue::BitUnowned);
        }
        return false;
    }

    SignalfdMode classify_signalfd_call(const CallExpr* call,
                                        const FunctionDecl* fn,
                                        const CfgState& state,
                                        const Slot*& out_slot) const {
        out_slot = nullptr;
        if (!call || call->getNumArgs() < 1 || !is_signalfd_fn(call->getDirectCallee())) {
            return SignalfdMode::None;
        }
        const Expr* arg0 = call->getArg(0);
        int64_t cval = 0;
        if (eval_int_const(arg0, cval)) {
            return (cval == -1) ? SignalfdMode::Acquire : SignalfdMode::ReconfigConst;
        }
        if (const Slot* fd_slot = resolve_result_slot(arg0, fn, &state)) {
            out_slot = fd_slot;
            if (is_borrowed_param_slot(fd_slot, state)) {
                return SignalfdMode::ReconfigSlot;
            }
            const ResourceValue rv = state.get_slot(fd_slot);
            if (rv.bits == ResourceValue::BitClosed || !rv.has(ResourceValue::BitUnowned)) {
                return SignalfdMode::ReconfigSlot;
            }
            bool has_tracked_resource =
                (rv.bits & (ResourceValue::BitOpen | ResourceValue::BitEscaped |
                            ResourceValue::BitClosed)) != 0;
            if (!has_tracked_resource) {
                for (const Slot* m : state.alias_group(fd_slot)) {
                    if (m == fd_slot) continue;
                    const ResourceValue mrv = state.get_slot(m);
                    if (mrv.bits & (ResourceValue::BitOpen | ResourceValue::BitEscaped)) {
                        has_tracked_resource = true;
                        break;
                    }
                }
            }
            if (has_tracked_resource) {
                return SignalfdMode::MaybeAcquireReconfigSlot;
            }
            out_slot = nullptr;
            return SignalfdMode::Acquire;
        }
        if (signalfd_arg_may_acquire(arg0, fn, state)) {
            return SignalfdMode::Acquire;
        }
        return SignalfdMode::ReconfigConst;
    }

    const Slot* find_const_fd_slot_for_expr(const Expr* expr) const {
        int64_t cval = 0;
        if (eval_int_const(expr, cval) && cval >= 3) {
            return current_slots->find_const_fd(cval);
        }
        return nullptr;
    }

    // Extract a slot being checked in a condition, including `h.fd`, `(fd = open(...))`,
    // `(h.fd = open(...))`, `(do_log(), h.fd)`, `dup2(src, dst)` / `dup3(src, dst, flags)`,
    // `signalfd(fd, ...)`, and `freopen(..., f)`.
    // Only unwraps casts that preserve validity-guard semantics (sentinel/sign for integer
    // handles, nullness for pointer handles).
    const Slot* extract_checked_slot(const Expr* expr,
                                     const FunctionDecl* fn,
                                     const CfgState* state = nullptr,
                                     bool* from_direct_call = nullptr) const {
        unsigned depth = 0;
        while (expr && depth++ < 32) {
            expr = strip_non_cast_wrappers(expr);
            if (!expr) return nullptr;
            if (const auto* cast_expr = dyn_cast<CastExpr>(expr)) {
                if (!is_guard_preserving_cast(cast_expr, context)) {
                    return nullptr;
                }
                expr = cast_expr->getSubExpr();
                continue;
            }
            if (const auto* bin = dyn_cast<BinaryOperator>(expr);
                bin && bin->getOpcode() == BO_Comma) {
                expr = bin->getRHS();
                continue;
            }
            if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
                expr = sel;
                continue;
            }
            break;
        }
        if (!expr || isa<CastExpr>(expr)) return nullptr;
        if (const Slot* s = resolve_direct_slot(expr, fn)) return s;
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Assign) {
                const Slot* s = resolve_result_slot(bin->getLHS(), fn, state);
                if (s && is_guard_preserving_type_conversion(s->type, bin->getType(), context,
                                                             s->terminal_field())) {
                    return s;
                }
                return nullptr;
            }
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
            const Slot* s = resolve_result_slot(op->getArg(0), fn, state, op->getArg(0)->isLValue());
            if (s && is_guard_preserving_type_conversion(s->type, op->getType(), context,
                                                         s->terminal_field())) {
                return s;
            }
            return nullptr;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const Slot* lam_slot = resolve_result_slot(call, fn, state)) {
                if (is_guard_preserving_type_conversion(lam_slot->type, call->getType(), context,
                                                        lam_slot->terminal_field())) {
                    return lam_slot;
                }
                return nullptr;
            }
            const FunctionDecl* callee = call->getDirectCallee();
            if (is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
                const bool is_dup3 = callee && callee->getName() == "dup3";
                int64_t cval = 0;
                if (eval_int_const(call->getArg(1), cval)) {
                    if (cval >= 3) {
                        if (const Slot* cslot = current_slots->find_const_fd(cval)) {
                            if (is_dup3 && state &&
                                is_same_dup_target(call, fn, *state, cslot)) {
                                return nullptr;
                            }
                            if (from_direct_call) *from_direct_call = true;
                            return cslot;
                        }
                    }
                } else if (const Slot* dst_slot =
                               resolve_result_slot(call->getArg(1), fn, state)) {
                    if (is_dup3 && state &&
                        is_same_dup_target(call, fn, *state, dst_slot)) {
                        return nullptr;
                    }
                    if (from_direct_call) *from_direct_call = true;
                    return dst_slot;
                }
            }
            if (is_signalfd_fn(callee) && call->getNumArgs() >= 1) {
                if (state) {
                    const Slot* fd_slot = nullptr;
                    const SignalfdMode mode =
                        classify_signalfd_call(call, fn, *state, fd_slot);
                    if ((mode == SignalfdMode::ReconfigSlot ||
                         mode == SignalfdMode::MaybeAcquireReconfigSlot) &&
                        fd_slot) {
                        if (from_direct_call) *from_direct_call = true;
                        return fd_slot;
                    }
                } else if (is_signalfd_reconfig_call(call, context)) {
                    if (from_direct_call) *from_direct_call = true;
                    return resolve_result_slot(call->getArg(0), fn, state);
                }
            }
            if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
                if (from_direct_call) *from_direct_call = true;
                return resolve_result_slot(call->getArg(2), fn, state);
            }
        }
        return nullptr;
    }

    bool is_null_literal(const Expr* expr) const {
        if (!expr) return false;
        expr = expr->IgnoreParenImpCasts();
        if (isa<CXXNullPtrLiteralExpr>(expr) || isa<GNUNullExpr>(expr)) return true;
        return expr->isNullPointerConstant(context, Expr::NPC_ValueDependentIsNotNull) !=
               Expr::NPCK_NotNull;
    }

    bool eval_int_const(const Expr* expr, int64_t& out) const {
        return eval_int_const_expr(expr, context, out);
    }

    bool is_fd_kind(const Slot* slot, const CfgState& state) const {
        const ResourceValue rv = state.get_slot(slot);
        return rv.kind == "fd";
    }

    // Extract a validity guard from a boolean condition expression.
    // Returns true if `cond` tests whether `out.target` is valid (true_means_valid = true)
    // or invalid (true_means_valid = false).
    bool extract_guard(const Expr* cond,
                       const FunctionDecl* fn,
                       const CfgState& state,
                       GuardInfo& out) const {
        if (!cond) return false;
        bool negate = false;
        while (cond) {
            cond = strip_non_cast_wrappers(cond);
            if (!cond) break;
            if (const auto* bin = dyn_cast<BinaryOperator>(cond);
                bin && bin->getOpcode() == BO_Comma) {
                cond = bin->getRHS();
                continue;
            }
            if (const auto* un = dyn_cast<UnaryOperator>(cond); un && un->getOpcode() == UO_LNot) {
                negate = !negate;
                cond = un->getSubExpr();
                continue;
            }
            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(cond);
                op && op->getOperator() == OO_Exclaim && op->getNumArgs() == 1) {
                negate = !negate;
                cond = op->getArg(0);
                continue;
            }
            if (const auto* cast_expr = dyn_cast<CastExpr>(cond)) {
                const CastKind ck = cast_expr->getCastKind();
                const Expr* sub = cast_expr->getSubExpr();
                const bool bool_to_int =
                    ck == CK_IntegralCast && sub && !sub->getType().isNull() &&
                    sub->getType()->isBooleanType() && !cast_expr->getType().isNull() &&
                    cast_expr->getType()->isIntegerType();
                if (ck == CK_LValueToRValue || ck == CK_NoOp ||
                    ck == CK_PointerToBoolean || ck == CK_IntegralToBoolean || bool_to_int) {
                    cond = sub;
                    continue;
                }
            }
            break;
        }
        if (!cond) return false;

        // Direct slot: `if (f)` / `if (!f)` / `if (!p.file)` or `if (ok)` (bool guard var).
        bool direct_call = false;
        if (const Slot* slot = extract_checked_slot(cond, fn, &state, &direct_call)) {
            if (!direct_call) {
                if (auto it = state.bool_guards.find(slot); it != state.bool_guards.end()) {
                    out = it->second;
                    if (negate) out.true_means_valid = !out.true_means_valid;
                    return true;
                }
            }
            if (slot->type.isNull()) return false;
            // Pointer types (or non-fd custom handles) use truthiness for validity.
            if (slot->type->isPointerType() ||
                (!is_fd_kind(slot, state) && !slot->type->isBooleanType())) {
                // For `int` fd, `if (fd)` is NOT a valid failure check because 0 (stdin) is valid.
                if (slot->type->isIntegerType() && !state.vars.count(slot)) return false;
                if (is_fd_kind(slot, state)) return false;
                out = GuardInfo{slot, !negate, direct_call};
                return true;
            }
            return false;
        }

        // Direct bool-returning out-param acquirer call: `if (try_acquire(&h))` /
        // `if (!try_acquire(&h.fd))` or multi-output `if (!acquire_pair(&a, &b))`
        if (const auto* call = dyn_cast<CallExpr>(cond)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && call->getType()->isBooleanType()) {
                const unsigned offset = call_arg_offset(call, callee);
                llvm::SmallVector<const Slot*, 2> acq_targets;
                for (unsigned p = 0; p < callee->getNumParams() && (p + offset) < call->getNumArgs();
                     ++p) {
                    if (!find_param_annotation(callee, p, kAcquirePrefix).empty()) {
                        if (const Slot* slot = extract_out_param_slot(
                                call->getArg(p + offset), callee->getParamDecl(p), fn)) {
                            acq_targets.push_back(slot);
                        }
                    }
                }
                if (!acq_targets.empty()) {
                    out = GuardInfo(std::move(acq_targets), !negate, false);
                    return true;
                }
            }
            return false;
        }

        // Binary comparison: `fd < 0`, `h.fd >= 0`, `fd == -1`, `f == nullptr`, `p.file != nullptr`, etc.
        if (const auto* bin = dyn_cast<BinaryOperator>(cond); bin && bin->isComparisonOp()) {
            const BinaryOperatorKind op = bin->getOpcode();
            const Expr* lhs = bin->getLHS();
            const Expr* rhs = bin->getRHS();

            // Compose equality/inequality comparisons of a boolean guard expression against a
            // boolean/0/1 literal (e.g., `ok == false`, `ok != true`, `false == ok`, `(!ok) == 1`).
            if (op == BO_EQ || op == BO_NE) {
                auto try_bool_guard_cmp = [&](const Expr* guard_expr,
                                              const Expr* const_expr) -> bool {
                    if (!guard_expr || !const_expr || guard_expr->getType().isNull() ||
                        const_expr->getType().isNull() ||
                        !guard_expr->getType()->isIntegerType() ||
                        !const_expr->getType()->isIntegerType()) {
                        return false;
                    }
                    const Expr* stripped = strip_wrappers(guard_expr);
                    if (!stripped || stripped->getType().isNull() ||
                        !stripped->getType()->isBooleanType()) {
                        return false;
                    }
                    llvm::APSInt cval_aps;
                    if (!eval_const_int(const_expr, context, cval_aps)) {
                        return false;
                    }
                    const bool is_zero =
                        llvm::APSInt::compareValues(cval_aps, llvm::APSInt::get(0)) == 0;
                    const bool is_one =
                        llvm::APSInt::compareValues(cval_aps, llvm::APSInt::get(1)) == 0;
                    if (!is_zero && !is_one) {
                        return false;
                    }
                    GuardInfo inner;
                    if (!extract_guard(stripped, fn, state, inner)) {
                        return false;
                    }
                    const bool cmp_true = is_one;
                    const bool flip = (op == BO_EQ) ? !cmp_true : cmp_true;
                    out = inner;
                    if (flip != negate) {
                        out.true_means_valid = !out.true_means_valid;
                    }
                    return true;
                };
                if (try_bool_guard_cmp(lhs, rhs) || try_bool_guard_cmp(rhs, lhs)) {
                    return true;
                }
            }

            bool cmp_direct_call = false;
            const Slot* slot = extract_checked_slot(lhs, fn, &state, &cmp_direct_call);
            const Expr* other = rhs;
            BinaryOperatorKind norm_op = op;
            if (!slot) {
                cmp_direct_call = false;
                slot = extract_checked_slot(rhs, fn, &state, &cmp_direct_call);
                other = lhs;
                switch (op) {
                    case BO_LT: norm_op = BO_GT; break;
                    case BO_LE: norm_op = BO_GE; break;
                    case BO_GT: norm_op = BO_LT; break;
                    case BO_GE: norm_op = BO_LE; break;
                    default: norm_op = op; break;
                }
            }
            if (!slot || slot->type.isNull()) return false;

            const QualType slot_ty = slot->type.getNonReferenceType();
            bool matched = false;
            bool true_is_valid = true;

            if (slot_ty->isPointerType()) {
                if (is_null_literal(other)) {
                    if (norm_op == BO_EQ) {
                        matched = true;
                        true_is_valid = false;
                    } else if (norm_op == BO_NE) {
                        matched = true;
                        true_is_valid = true;
                    }
                }
            } else if (slot_ty->isIntegerType() && !slot_ty->isBooleanType()) {
                const QualType other_ty =
                    other ? other->getType().getNonReferenceType() : QualType();
                llvm::APSInt cval_aps;
                if (!other_ty.isNull() && other_ty->isIntegerType() &&
                    !other_ty->isBooleanType() && eval_const_int(other, context, cval_aps)) {
                    const llvm::APSInt zero = llvm::APSInt::get(0);
                    const llvm::APSInt neg_one = llvm::APSInt::get(-1);
                    const bool signed_cmp =
                        slot_ty->isSignedIntegerType() && other_ty->isSignedIntegerType();
                    if (llvm::APSInt::compareValues(cval_aps, zero) == 0) {
                        if (signed_cmp && norm_op == BO_LT) {
                            matched = true;
                            true_is_valid = false;
                        } else if (signed_cmp && norm_op == BO_GE) {
                            matched = true;
                            true_is_valid = true;
                        } else if (!is_fd_kind(slot, state)) {
                            if (norm_op == BO_EQ) {
                                matched = true;
                                true_is_valid = false;
                            } else if (norm_op == BO_NE) {
                                matched = true;
                                true_is_valid = true;
                            }
                        }
                    } else if (signed_cmp &&
                               llvm::APSInt::compareValues(cval_aps, neg_one) == 0) {
                        if (norm_op == BO_EQ || norm_op == BO_LE) {
                            matched = true;
                            true_is_valid = false;
                        } else if (norm_op == BO_NE || norm_op == BO_GT) {
                            matched = true;
                            true_is_valid = true;
                        }
                    }
                }
            }

            if (matched) {
                out = GuardInfo{slot, negate ? !true_is_valid : true_is_valid, cmp_direct_call};
                return true;
            }
        }

        return false;
    }

    void check_use_after_close(const Slot* slot,
                               SourceLocation loc,
                               const CfgState& state,
                               bool diagnose) {
        if (!diagnose || !slot) return;
        if (state.get_slot(slot).may_be_closed()) {
            emit_slot(loc, DiagKind::UseAfterClose, kDiagUseAfterClose, slot);
        }
    }

    bool is_exchange_slot_referenced(const Slot* slot, const CfgState& state) const {
        if (!slot || !slot->is_exchange_result()) return false;
        for (const auto& [k, info] : state.pending_rebinds) {
            if (k == slot || info.target == slot || info.has_saved_slot(slot)) {
                return true;
            }
        }
        // Keep the exchange slot alive if an adopted wrapper (e.g. fdopen/fdopendir)
        // references it as `src_fd` and no surviving non-exchange alias can take over.
        for (const auto& [wrapper, info] : state.adopted_from) {
            if (info.src_fd == slot && !info.src_closed) {
                bool has_other_alias = false;
                for (const Slot* m : state.alias_group(slot)) {
                    if (m != slot && !m->is_exchange_result() && state.vars.count(m)) {
                        has_other_alias = true;
                        break;
                    }
                }
                if (!has_other_alias) return true;
            }
        }
        return false;
    }

    void retire_exchange_subtree(const Slot* root, CfgState& state) const {
        if (!root || !root->is_exchange_result()) return;
        llvm::SmallVector<const Slot*, 4> to_retire = state.slots_with_prefix(root);
        if (std::find(to_retire.begin(), to_retire.end(), root) == to_retire.end()) {
            to_retire.push_back(root);
        }
        for (const Slot* s : to_retire) {
            if (is_exchange_slot_referenced(s, state)) continue;
            state.invalidate_adoptions_for(s);
            state.invalidate_pending_rebinds_for(s);
            state.break_aliases_for(s);
            state.invalidate_guards_for(s);
            state.bool_guards.erase(s);
            state.vars.erase(s);
        }
    }

    void clear_exchange_slot(const Expr* expr, CfgState& state) const {
        const Slot* ex_root = current_slots->find_exchange_slot(expr);
        if (!ex_root) return;
        llvm::SmallVector<const Slot*, 4> ex_slots;
        llvm::SmallPtrSet<const Slot*, 8> seen;
        auto collect = [&](const Slot* s) {
            if (s && s->exchange_expr == expr && seen.insert(s).second) {
                ex_slots.push_back(s);
            }
        };
        for (const auto& [s, _] : state.vars) collect(s);
        for (const auto& [s, _] : state.alias_of) collect(s);
        for (const auto& [s, _] : state.open_alias_deps) collect(s);
        for (const auto& [s, _] : state.bool_guards) collect(s);
        for (const auto& [s, _] : state.adopted_from) collect(s);
        for (const auto& [s, _] : state.pending_rebinds) collect(s);
        std::sort(ex_slots.begin(), ex_slots.end(), CfgState::slot_less);
        for (const Slot* s : ex_slots) {
            state.invalidate_adoptions_for(s);
            state.invalidate_pending_rebinds_for(s);
            state.break_aliases_for(s);
            state.invalidate_guards_for(s);
            state.bool_guards.erase(s);
            state.vars.erase(s);
        }
    }

    void retire_consumed_exchange_slots(const Expr* expr,
                                        const FunctionDecl* fn,
                                        CfgState& state,
                                        unsigned depth = 0) const {
        if (!expr || depth > 8) return;
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true, fn,
                                                current_slots, &state, current_dmi_this_slot);
        if (!expr) return;
        if ((isa<CallExpr>(expr) && is_std_exchange(cast<CallExpr>(expr))) ||
            is_postfix_inc_dec_op(expr)) {
            if (const Slot* ex_slot = current_slots->find_exchange_slot(expr)) {
                retire_exchange_subtree(ex_slot, state);
            }
            return;
        }
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(expr)) {
            retire_consumed_exchange_slots(die->getExpr(), fn, state, depth + 1);
            return;
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(expr)) {
            retire_consumed_exchange_slots(dae->getExpr(), fn, state, depth + 1);
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            retire_consumed_exchange_slots(sel, fn, state, depth + 1);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            retire_consumed_exchange_slots(cond->getTrueExpr(), fn, state, depth + 1);
            retire_consumed_exchange_slots(cond->getFalseExpr(), fn, state, depth + 1);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            retire_consumed_exchange_slots(bcond->getCommon(), fn, state, depth + 1);
            retire_consumed_exchange_slots(bcond->getFalseExpr(), fn, state, depth + 1);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                retire_consumed_exchange_slots(bin->getRHS(), fn, state, depth + 1);
            }
            return;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
            if (const Slot* s = resolve_result_slot(mem, fn, &state);
                s && s->is_exchange_result()) {
                retire_exchange_subtree(s, state);
                return;
            }
            if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
                const Expr* base = strip_wrappers(mem->getBase());
                auto retire_branch_field = [&](const Expr* branch) {
                    if (const Slot* bslot = resolve_result_slot(branch, fn, &state);
                        bslot && bslot->is_exchange_result() &&
                        is_trackable_aggregate_type(bslot->type)) {
                        if (const Slot* fslot = current_slots->get_field(bslot, field)) {
                            retire_exchange_subtree(fslot, state);
                        }
                    }
                };
                if (const Expr* sel = resolve_const_conditional_branch(base, context)) {
                    retire_branch_field(sel);
                } else if (const auto* cond = dyn_cast_or_null<ConditionalOperator>(base)) {
                    retire_branch_field(cond->getTrueExpr());
                    retire_branch_field(cond->getFalseExpr());
                } else if (const auto* bcond = dyn_cast_or_null<BinaryConditionalOperator>(base)) {
                    retire_branch_field(bcond->getCommon());
                    retire_branch_field(bcond->getFalseExpr());
                }
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent())) {
                if (is_fieldwise_identity_copy_or_move_ctor(decl)) {
                    if (ctor->getNumArgs() >= 1) {
                        retire_consumed_exchange_slots(ctor->getArg(0), fn, state, depth + 1);
                    }
                    return;
                }
                const CtorParamSummary& summary = summarize_ctor_params(decl, ctor_param_cache);
                const bool allow_synthetic =
                    ctor_has_trivial_empty_body(decl) && !decl->isCopyOrMoveConstructor();
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    bool mapped_whole =
                        summary.is_param_consumed(i) || summary.is_param_opaque(i);
                    bool mapped_any = false;
                    for (const CtorParamPath& entry : summary.surviving_param_paths) {
                        if (entry.param_idx != i) continue;
                        mapped_any = true;
                        if (entry.src_path.empty()) {
                            mapped_whole = true;
                            break;
                        }
                    }
                    if (mapped_whole || (!mapped_any && allow_synthetic)) {
                        retire_consumed_exchange_slots(ctor->getArg(i), fn, state, depth + 1);
                    } else if (mapped_any) {
                        if (const Slot* arg_slot = resolve_result_slot(ctor->getArg(i), fn, &state);
                            arg_slot && arg_slot->is_exchange_result()) {
                            for (const CtorParamPath& entry : summary.surviving_param_paths) {
                                if (entry.param_idx != i || entry.src_path.empty()) continue;
                                if (const Slot* sub =
                                        current_slots->get_subpath(arg_slot, entry.src_path)) {
                                    retire_exchange_subtree(sub, state);
                                }
                            }
                        }
                    }
                }
            }
            return;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(expr, agg)) {
            for (unsigned i = 0; i < agg.inits.size(); ++i) {
                const FieldDecl* field = resolve_agg_init_elem_field(agg, i);
                if (!field || !field->isBitField() ||
                    is_expr_guard_preserving_for_field(agg.inits[i], field, context, fn,
                                                       current_slots, &state,
                                                       current_dmi_this_slot)) {
                    retire_consumed_exchange_slots(agg.inits[i], fn, state, depth + 1);
                }
            }
            return;
        }
    }

    void clear_init_obj_slot(const Expr* expr, CfgState& state) const {
        if (!expr) return;
        state.init_obj_progress.erase(expr);
        llvm::SmallVector<const Slot*, 4> obj_slots;
        llvm::SmallPtrSet<const Slot*, 8> seen;
        auto collect = [&](const Slot* s) {
            if (s && s->init_obj_expr == expr && seen.insert(s).second) {
                obj_slots.push_back(s);
            }
        };
        for (const auto& [s, _] : state.vars) collect(s);
        for (const auto& [s, _] : state.alias_of) collect(s);
        for (const auto& [s, _] : state.open_alias_deps) collect(s);
        for (const auto& [s, _] : state.bool_guards) collect(s);
        for (const auto& [s, _] : state.adopted_from) collect(s);
        for (const auto& [s, _] : state.pending_rebinds) collect(s);
        std::sort(obj_slots.begin(), obj_slots.end(), CfgState::slot_less);
        for (const Slot* s : obj_slots) {
            state.transfer_open_to_surviving_alias(s);
            state.invalidate_adoptions_for(s);
            state.invalidate_pending_rebinds_for(s);
            state.break_aliases_for(s);
            state.invalidate_guards_for(s);
            state.bool_guards.erase(s);
            state.vars.erase(s);
        }
    }

    void retire_init_obj_slot_single(const Slot* s, CfgState& state) const {
        if (!s || !s->is_init_obj()) return;
        state.transfer_open_to_surviving_alias(s);
        state.invalidate_adoptions_for(s);
        state.invalidate_pending_rebinds_for(s);
        state.break_aliases_for(s);
        state.invalidate_guards_for(s);
        state.bool_guards.erase(s);
        state.vars.erase(s);
    }

    void retire_init_obj_subtree(const Slot* root, CfgState& state) const {
        if (!root || !root->is_init_obj()) return;
        if (root->is_root()) {
            clear_init_obj_slot(root->init_obj_expr, state);
            return;
        }
        llvm::SmallVector<const Slot*, 4> to_retire = state.slots_with_prefix(root);
        if (std::find(to_retire.begin(), to_retire.end(), root) == to_retire.end()) {
            to_retire.push_back(root);
        }
        for (const Slot* s : to_retire) {
            retire_init_obj_slot_single(s, state);
        }
    }

    void escape_init_obj_subtree(const Slot* root, CfgState& state) const {
        if (!root || !root->is_init_obj()) return;
        escape_slot_if_open(root, state);
        retire_init_obj_subtree(root, state);
    }

    void retire_consumed_init_obj_slots(const Expr* expr,
                                        const FunctionDecl* fn,
                                        CfgState& state,
                                        unsigned depth = 0) const {
        if (!expr || depth > 8) return;
        expr = strip_wrappers(expr);
        if (!expr) return;
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(expr)) {
            retire_consumed_init_obj_slots(die->getExpr(), fn, state, depth + 1);
            return;
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(expr)) {
            retire_consumed_init_obj_slots(dae->getExpr(), fn, state, depth + 1);
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType() && !is_boolean_converting_cast(cast_expr)) {
                retire_consumed_init_obj_slots(cast_expr->getSubExpr(), fn, state, depth + 1);
            }
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            retire_consumed_init_obj_slots(sel, fn, state, depth + 1);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            retire_consumed_init_obj_slots(cond->getTrueExpr(), fn, state, depth + 1);
            retire_consumed_init_obj_slots(cond->getFalseExpr(), fn, state, depth + 1);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            retire_consumed_init_obj_slots(bcond->getCommon(), fn, state, depth + 1);
            retire_consumed_init_obj_slots(bcond->getFalseExpr(), fn, state, depth + 1);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                retire_consumed_init_obj_slots(bin->getRHS(), fn, state, depth + 1);
            }
            return;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
            retire_consumed_init_obj_slots(mem->getBase(), fn, state, depth + 1);
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            if (const Slot* obj = current_slots->find_init_obj_slot(ctor)) {
                if (state.has_init_obj(ctor)) {
                    clear_init_obj_slot(ctor, state);
                }
            }
            for (const Expr* arg : ctor->arguments()) {
                retire_consumed_init_obj_slots(arg, fn, state, depth + 1);
            }
            return;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(expr, agg)) {
            if (state.has_init_obj(agg.expr)) {
                clear_init_obj_slot(agg.expr, state);
            }
            for (const Expr* init : agg.inits) {
                retire_consumed_init_obj_slots(init, fn, state, depth + 1);
            }
            return;
        }
    }

    // Snapshot `src`'s pre-exchange resource identity into synthetic slot `ex_slot`
    // before `src` is overwritten by `std::exchange`'s second argument.
    void snapshot_slot_to_exchange(const Slot* src, const Slot* ex_slot, CfgState& state) const {
        if (!src || !ex_slot) return;
        const ResourceValue rv = state.get_slot(src);
        bool is_adopted_src = false;
        for (const auto& [_, info] : state.adopted_from) {
            if (info.src_fd == src) {
                is_adopted_src = true;
                break;
            }
        }
        const bool track_alias =
            rv.bits != ResourceValue::BitUnowned || !rv.kind.empty() ||
            src->has_param_root() || state.alias_group(src).size() > 1 ||
            state.adopted_from.count(src) != 0 || is_adopted_src;
        state.vars[ex_slot] = rv;
        if (rv.may_be_open()) {
            if (auto dep_it = state.open_alias_deps.find(src);
                dep_it != state.open_alias_deps.end()) {
                llvm::SmallVector<const Slot*, 2> moved = dep_it->second;
                state.open_alias_deps.erase(dep_it);
                CfgState::normalize_dep_list(ex_slot, moved);
                if (!moved.empty()) {
                    state.open_alias_deps[ex_slot] = std::move(moved);
                }
            }
            for (const Slot* member : state.alias_group(src)) {
                auto it = state.vars.find(member);
                if (it != state.vars.end() && it->second.may_be_open()) {
                    it->second.bits = static_cast<uint8_t>(
                        (it->second.bits & ~ResourceValue::BitOpen) | ResourceValue::BitEscaped);
                }
            }
        }
        if (auto rb_it = state.pending_rebinds.find(src);
            rb_it != state.pending_rebinds.end() && !rb_it->second.direct_call &&
            !rb_it->second.has_saved_slot(src)) {
            PendingRebindInfo moved_rb = std::move(rb_it->second);
            state.pending_rebinds.erase(rb_it);
            state.pending_rebinds[ex_slot] = std::move(moved_rb);
        }
        if (auto bg_it = state.bool_guards.find(src); bg_it != state.bool_guards.end()) {
            state.bool_guards[ex_slot] = bg_it->second;
        }
        if (track_alias) {
            if (src->has_param_root()) {
                state.vars.try_emplace(src, ResourceValue::unowned());
            }
            state.add_alias(ex_slot, src);
        }
    }

    // Escape a tracked slot (and all nested sub-slots under it, plus all their aliases).
    void escape_slot(const Slot* slot, SourceLocation loc, CfgState& state, bool diagnose) {
        if (!slot) return;
        check_use_after_close(slot, loc, state, diagnose);
        escape_slot_if_open(slot, state);
        if (slot->is_exchange_result()) {
            retire_exchange_subtree(slot, state);
        }
    }

    // Transition an open tracked slot, all strict sub-slots under it, and all their aliases
    // to Escaped without emitting UAC.
    void escape_slot_if_open(const Slot* slot, CfgState& state) const {
        if (!slot) return;
        llvm::SmallVector<const Slot*, 8> targets = state.slots_with_prefix(slot);
        if (targets.empty()) targets.push_back(slot);
        llvm::SmallPtrSet<const Slot*, 8> visited;
        llvm::SmallVector<const Slot*, 8> escaped_slots;
        for (const Slot* cur : targets) {
            if (!visited.insert(cur).second) continue;
            for (const Slot* member : state.alias_group(cur)) {
                visited.insert(member);
                escaped_slots.push_back(member);
                state.invalidate_pending_rebinds_for(member);
                auto it = state.vars.find(member);
                if (it != state.vars.end() && it->second.may_be_open()) {
                    it->second.bits = static_cast<uint8_t>(
                        (it->second.bits & ~ResourceValue::BitOpen) | ResourceValue::BitEscaped);
                }
            }
        }
        state.satisfy_open_alias_deps(escaped_slots, CfgState::DepSatisfyKind::Escape);
    }

    const Slot* resolve_result_slot(const Expr* expr,
                                    const FunctionDecl* fn,
                                    const CfgState* state = nullptr,
                                    bool allow_lambda_call = true) const {
        return extract_result_slot(expr, fn, *current_slots, state,
                                   allow_lambda_call ? current_lambda_summaries : nullptr,
                                   current_dmi_this_slot);
    }

    const LambdaCaptureSummary* find_lambda_summary_for_type(QualType qt) const {
        if (!current_lambda_summaries) return nullptr;
        return lookup_lambda_summary_in_map(qt, *current_lambda_summaries);
    }

    const LambdaCaptureSummary* find_lambda_call_summary(const CallExpr* call) const {
        if (!current_lambda_summaries) return nullptr;
        return lookup_lambda_call_summary_in_map(call, *current_lambda_summaries);
    }

    // If `expr` carries a local lambda whose body releases/escapes by-ref captured handles,
    // mark those captured slots as Escaped when the lambda is invoked or handed off.
    void escape_lambda_releases_in_expr(const Expr* expr, CfgState& state) const {
        if (!expr || !current_lambda_summaries) return;
        if (const LambdaCaptureSummary* sum = find_lambda_summary_for_type(expr->getType())) {
            for (const Slot* s : sum->ref_releasing_slots) {
                escape_slot_if_open(s, state);
            }
            return;
        }
        expr = strip_wrappers(expr);
        if (!expr) return;
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            escape_lambda_releases_in_expr(sel, state);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            escape_lambda_releases_in_expr(cond->getTrueExpr(), state);
            escape_lambda_releases_in_expr(cond->getFalseExpr(), state);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            escape_lambda_releases_in_expr(bcond->getCommon(), state);
            escape_lambda_releases_in_expr(bcond->getFalseExpr(), state);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr); bin && bin->getOpcode() == BO_Comma) {
            escape_lambda_releases_in_expr(bin->getRHS(), state);
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr);
            cast_expr && !cast_expr->getType()->isVoidType() &&
            !is_boolean_converting_cast(cast_expr)) {
            escape_lambda_releases_in_expr(cast_expr->getSubExpr(), state);
            return;
        }
    }

    void collect_lambda_releases_in_record(const CXXRecordDecl* rec,
                                           llvm::SmallVectorImpl<const Slot*>& out,
                                           unsigned depth = 0) const {
        if (!current_lambda_summaries) return;
        collect_lambda_releases_in_record_in_map(rec, *current_lambda_summaries, out, depth);
    }

    // Conservatively check whether evaluating `expr` could assign/re-open `slot` or any of
    // its aliases (e.g., `p ?: (p = fopen("b", "r"), fopen("c", "r"))`).
    bool expr_may_reopen_slot(const Expr* expr,
                              const Slot* slot,
                              const FunctionDecl* fn,
                              const CfgState& state) const {
        if (!expr || !slot) return true;
        llvm::SmallPtrSet<const VarDecl*, 4> group_vars;
        for (const Slot* m : state.alias_group(slot)) {
            if (m && m->var) group_vars.insert(m->var);
        }
        struct ReopenChecker : RecursiveASTVisitor<ReopenChecker> {
            const llvm::SmallPtrSetImpl<const VarDecl*>& group_vars;
            const FunctionDecl* fn;
            SlotPool& slots;
            const CfgState& state;
            const Slot* target_slot;
            bool may_reopen = false;

            bool TraverseLambdaExpr(LambdaExpr*) { return true; }

            bool VisitBinaryOperator(BinaryOperator* bin) {
                if (bin && bin->isAssignmentOp()) {
                    const Slot* lhs = extract_result_slot(bin->getLHS(), fn, slots, &state);
                    if (!lhs || lhs == target_slot || state.are_aliased(lhs, target_slot) ||
                        (lhs->var && group_vars.count(lhs->var))) {
                        may_reopen = true;
                        return false;
                    }
                }
                return true;
            }
            bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr* op) {
                if (!op) return true;
                if (op->getOperator() == OO_Call || op->isAssignmentOp()) {
                    may_reopen = true;
                    return false;
                }
                return true;
            }
            bool VisitCallExpr(CallExpr* call) {
                if (!call) return true;
                if (is_std_exchange(call)) {
                    may_reopen = true;
                    return false;
                }
                SwapCallInfo swap_info;
                if (classify_swap_call(call, swap_info)) {
                    may_reopen = true;
                    return false;
                }
                const FunctionDecl* callee = call->getDirectCallee();
                if (!callee) {
                    may_reopen = true;
                    return false;
                }
                if (const auto* md = dyn_cast<CXXMethodDecl>(callee);
                    md && md->getParent() && md->getParent()->isLambda()) {
                    may_reopen = true;
                    return false;
                }
                const unsigned offset = call_arg_offset(call, callee);
                for (unsigned p = 0;
                     p < callee->getNumParams() && (p + offset) < call->getNumArgs(); ++p) {
                    const QualType pt = callee->getParamDecl(p)->getType();
                    if (!find_param_annotation(callee, p, kAcquirePrefix).empty() ||
                        (pt->isPointerType() && !pt->getPointeeType().isConstQualified()) ||
                        (pt->isReferenceType() && !pt.getNonReferenceType().isConstQualified())) {
                        may_reopen = true;
                        return false;
                    }
                }
                return true;
            }
            bool VisitUnaryOperator(UnaryOperator* un) {
                if (un && un->getOpcode() == UO_AddrOf) {
                    if (const Slot* s = extract_result_slot(un->getSubExpr(), fn, slots, &state);
                        s && (s == target_slot || state.are_aliased(s, target_slot) ||
                              (s->var && group_vars.count(s->var)))) {
                        may_reopen = true;
                        return false;
                    }
                }
                return true;
            }
        };
        ReopenChecker checker{{}, group_vars, fn, *current_slots, state, slot, false};
        checker.TraverseStmt(const_cast<Expr*>(expr));
        return checker.may_reopen;
    }

    // Recursively mark any handles returned via direct ref / member / wrapper ctor / init-list as escaped.
    // ConditionalOperator / BinaryConditionalOperator branches are escaped per-branch during CFG
    // evaluation before joining.
    void escape_return_expr(const Expr* expr,
                            const FunctionDecl* fn,
                            CfgState& state,
                            bool diagnose) {
        escape_lambda_releases_in_expr(expr, state);
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true, fn,
                                                current_slots, &state, current_dmi_this_slot);
        if (!expr) return;
        if (const Slot* cslot = find_const_fd_slot_for_expr(expr)) {
            escape_slot_if_open(cslot, state);
            return;
        }
        if (is_postfix_inc_dec_op(expr)) {
            if (const Slot* ex_slot = current_slots->find_exchange_slot(expr)) {
                escape_slot(ex_slot, expr->getBeginLoc(), state, diagnose);
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (is_std_exchange(call)) {
                if (const Slot* ex_slot = current_slots->find_exchange_slot(call)) {
                    escape_slot(ex_slot, call->getBeginLoc(), state, diagnose);
                }
                return;
            }
            const FunctionDecl* callee = call->getDirectCallee();
            if (is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
                const Expr* arg1 = call->getArg(1);
                const Slot* dst_slot = find_const_fd_slot_for_expr(arg1);
                if (!dst_slot) {
                    dst_slot = resolve_result_slot(arg1, fn, &state);
                }
                if (dst_slot) {
                    const bool is_dup3 = callee && callee->getName() == "dup3";
                    if (is_dup3 && is_same_dup_target(call, fn, state, dst_slot)) {
                        return;
                    }
                    bool had_pre_call_open = false;
                    if (auto rb_it = state.pending_rebinds.find(dst_slot);
                        rb_it != state.pending_rebinds.end() && rb_it->second.direct_call &&
                        rb_it->second.on_failure == RebindFailureAction::RestoreTarget) {
                        for (const auto& [_, saved_rv] : rb_it->second.saved_states) {
                            if (saved_rv.may_be_open()) {
                                had_pre_call_open = true;
                                break;
                            }
                        }
                    }
                    if (!had_pre_call_open) {
                        escape_slot_if_open(dst_slot, state);
                    }
                } else {
                    escape_return_expr(arg1, fn, state, diagnose);
                }
                return;
            }
            if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
                if (const Slot* stream_slot =
                        resolve_result_slot(call->getArg(2), fn, &state)) {
                    escape_slot_if_open(stream_slot, state);
                } else {
                    escape_return_expr(call->getArg(2), fn, state, diagnose);
                }
                return;
            }
            if (const LambdaCaptureSummary* sum = find_lambda_call_summary(call)) {
                for (const Slot* s : sum->ref_returned_slots) {
                    escape_slot(s, expr->getBeginLoc(), state, diagnose);
                }
                return;
            }
        }
        if (const Slot* slot = resolve_direct_slot(expr, fn, &state)) {
            escape_slot(slot, expr->getBeginLoc(), state, diagnose);
            return;
        }
        if (isa<MemberExpr>(expr)) {
            if (const Slot* slot = resolve_result_slot(expr, fn, &state)) {
                escape_slot(slot, expr->getBeginLoc(), state, diagnose);
            }
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            escape_return_expr(sel, fn, state, diagnose);
            return;
        }
        if (isa<ConditionalOperator>(expr)) {
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(bcond)) {
                return;
            }
            // Fallback when `bcond` was not pre-collected by `EscapedCondBranchCollector`
            // (e.g., RAII constructor or escape-annotated call argument, or inline eval):
            // escape `getCommon()` only when the guard proves it is invalid on the false branch
            // and the false branch cannot re-open it.
            GuardInfo gi;
            if (extract_guard(bcond->getCommon(), fn, state, gi) && !gi.empty() &&
                gi.true_means_valid) {
                if (const Slot* common_slot = resolve_result_slot(bcond->getCommon(), fn, &state)) {
                    for (const Slot* t : gi.targets) {
                        if (state.are_aliased(common_slot, t) &&
                            !expr_may_reopen_slot(bcond->getFalseExpr(), common_slot, fn, state)) {
                            escape_return_expr(bcond->getCommon(), fn, state, diagnose);
                            break;
                        }
                    }
                }
            }
            return;
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(expr)) {
            escape_return_expr(dae->getExpr(), fn, state, diagnose);
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            if (const Slot* obj = current_slots->find_init_obj_slot(ctor);
                obj && state.has_init_obj(ctor)) {
                escape_init_obj_subtree(obj, state);
                return;
            }
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !ctor->isElidable() && !is_raii_class(decl->getParent()) &&
                !is_fieldwise_identity_copy_or_move_ctor(decl)) {
                const CtorParamSummary& summary = summarize_ctor_params(decl, ctor_param_cache);
                if (summary.has_definition) {
                    const bool strict_summary =
                        decl->isCopyOrMoveConstructor() || ctor_has_trivial_empty_body(decl);
                    for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                        const Expr* arg = ctor->getArg(i);
                        if (summary.is_param_consumed(i) || summary.is_param_opaque(i)) {
                            escape_return_expr(arg, fn, state, diagnose);
                            continue;
                        }
                        const Slot* arg_slot = resolve_result_slot(arg, fn, &state);
                        bool has_surviving = false;
                        for (const CtorParamPath& entry : summary.surviving_param_paths) {
                            if (entry.param_idx != i) continue;
                            has_surviving = true;
                            if (entry.src_path.empty()) {
                                const FieldDecl* dst_field =
                                    !entry.path.empty() ? entry.path.back().field : nullptr;
                                if (!dst_field || !dst_field->isBitField() ||
                                    is_expr_guard_preserving_for_field(arg, dst_field, context, fn,
                                                                       current_slots, &state,
                                                                       current_dmi_this_slot)) {
                                    escape_return_expr(arg, fn, state, diagnose);
                                }
                                break;
                            }
                            if (arg_slot) {
                                if (const Slot* sub =
                                        current_slots->get_subpath(arg_slot, entry.src_path)) {
                                    escape_slot(sub, arg->getBeginLoc(), state, diagnose);
                                }
                            }
                        }
                        if (!has_surviving && !strict_summary && !summary.is_param_narrowed(i)) {
                            escape_return_expr(arg, fn, state, diagnose);
                        }
                    }
                    return;
                }
            }
            for (const Expr* arg : ctor->arguments()) {
                escape_return_expr(arg, fn, state, diagnose);
            }
            return;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(expr, agg)) {
            if (const Slot* obj = current_slots->find_init_obj_slot(agg.expr);
                obj && state.has_init_obj(agg.expr)) {
                escape_init_obj_subtree(obj, state);
                return;
            }
            for (unsigned i = 0; i < agg.inits.size(); ++i) {
                const FieldDecl* field = resolve_agg_init_elem_field(agg, i);
                if (!field || !field->isBitField() ||
                    is_expr_guard_preserving_for_field(agg.inits[i], field, context, fn,
                                                       current_slots, &state,
                                                       current_dmi_this_slot)) {
                    escape_return_expr(agg.inits[i], fn, state, diagnose);
                }
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                escape_return_expr(bin->getRHS(), fn, state, diagnose);
            } else if (bin->getOpcode() == BO_Assign) {
                if (const Slot* slot = resolve_result_slot(bin->getLHS(), fn, &state)) {
                    escape_slot(slot, bin->getBeginLoc(), state, diagnose);
                }
            }
            return;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            if (const Slot* slot =
                    resolve_result_slot(op->getArg(0), fn, &state, op->getArg(0)->isLValue())) {
                escape_slot(slot, op->getBeginLoc(), state, diagnose);
            }
            return;
        }
    }

    void close_adopted_fd_group(const Slot* src_fd, bool confirmed, CfgState& state) const {
        if (!src_fd) return;
        const auto fd_group = state.alias_group(src_fd);
        for (const Slot* fd_member : fd_group) {
            state.invalidate_pending_rebinds_for(fd_member);
            auto it = state.vars.find(fd_member);
            if (it != state.vars.end()) {
                if (confirmed) {
                    if (it->second.bits == ResourceValue::BitUnowned) {
                        it->second.bits = ResourceValue::BitClosed;
                    } else {
                        it->second.bits = static_cast<uint8_t>(
                            (it->second.bits & ~ResourceValue::BitOpen) |
                            ResourceValue::BitClosed);
                    }
                } else {
                    it->second.bits = static_cast<uint8_t>(
                        it->second.bits | ResourceValue::BitClosed);
                }
                if (it->second.kind.empty()) it->second.kind = "fd";
            }
            state.invalidate_guards_for(fd_member);
        }
        if (confirmed) {
            state.satisfy_open_alias_deps(fd_group, CfgState::DepSatisfyKind::Close, "fd");
        }
        // Any other live wrapper still linked to this descriptor must also know it is now closed.
        for (auto& [other_wrapper, other_info] : state.adopted_from) {
            if (other_info.src_fd && state.are_aliased(other_info.src_fd, src_fd)) {
                other_info.src_closed = true;
            }
        }
    }

    // Resolve the target destination slot produced by a direct rebind call
    // (`dup2`/`dup3`, `signalfd` reconfig, `freopen`) when passed directly to a releaser.
    const Slot* resolve_rebind_release_slot(const Expr* expr,
                                            const FunctionDecl* fn,
                                            const CfgState& state,
                                            unsigned depth = 0) const {
        if (!expr || depth > 8) return nullptr;
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true, fn,
                                                current_slots, &state, current_dmi_this_slot);
        if (!expr) return nullptr;
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                return resolve_rebind_release_slot(bin->getRHS(), fn, state, depth + 1);
            }
            return nullptr;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            return resolve_rebind_release_slot(sel, fn, state, depth + 1);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            const Slot* t =
                resolve_rebind_release_slot(cond->getTrueExpr(), fn, state, depth + 1);
            if (!t) return nullptr;
            const Slot* f =
                resolve_rebind_release_slot(cond->getFalseExpr(), fn, state, depth + 1);
            if (!f) return nullptr;
            if (t == f || state.are_aliased(t, f)) return t;
            return nullptr;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            const Slot* t =
                resolve_rebind_release_slot(bcond->getCommon(), fn, state, depth + 1);
            if (!t) return nullptr;
            const Slot* f =
                resolve_rebind_release_slot(bcond->getFalseExpr(), fn, state, depth + 1);
            if (!f) return nullptr;
            if (t == f || state.are_aliased(t, f)) return t;
            return nullptr;
        }
        const auto* call = dyn_cast<CallExpr>(expr);
        if (!call) return nullptr;
        const FunctionDecl* callee = call->getDirectCallee();
        if (is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
            const Expr* arg1 = call->getArg(1);
            const bool is_dup3 = callee && callee->getName() == "dup3";
            int64_t cval = 0;
            if (eval_int_const(arg1, cval)) {
                if (cval < 3) return nullptr;
                int64_t src_cval = 0;
                const bool same_const_fd =
                    eval_int_const(call->getArg(0), src_cval) && src_cval == cval;
                const Slot* cslot = current_slots->find_const_fd(cval);
                if (!cslot || !state.vars.count(cslot)) return nullptr;
                const bool same_target =
                    same_const_fd || is_same_dup_target(call, fn, state, cslot);
                if (same_target &&
                    (is_dup3 || state.get_slot(cslot).bits == ResourceValue::BitClosed)) {
                    return nullptr;
                }
                return cslot;
            }
            if (const Slot* dst_slot = resolve_result_slot(arg1, fn, &state)) {
                const bool same_target = is_same_dup_target(call, fn, state, dst_slot);
                if (same_target &&
                    (is_dup3 || state.get_slot(dst_slot).bits == ResourceValue::BitClosed)) {
                    return nullptr;
                }
                if (state.vars.count(dst_slot) || dst_slot->has_param_root()) {
                    return dst_slot;
                }
            }
            return nullptr;
        }
        if (is_signalfd_fn(callee) && call->getNumArgs() >= 1) {
            const Slot* fd_slot = nullptr;
            const SignalfdMode mode = classify_signalfd_call(call, fn, state, fd_slot);
            if ((mode == SignalfdMode::ReconfigSlot ||
                 mode == SignalfdMode::MaybeAcquireReconfigSlot) &&
                fd_slot && (state.vars.count(fd_slot) || fd_slot->has_param_root()) &&
                state.get_slot(fd_slot).bits != ResourceValue::BitClosed) {
                return fd_slot;
            }
            return nullptr;
        }
        if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
            const Expr* arg2 = call->getArg(2);
            const Slot* stream_slot = resolve_result_slot(arg2, fn, &state);
            if (!stream_slot) {
                stream_slot = resolve_rebind_release_slot(arg2, fn, state, depth + 1);
            }
            if (stream_slot &&
                (state.vars.count(stream_slot) || stream_slot->has_param_root()) &&
                state.get_slot(stream_slot).bits != ResourceValue::BitClosed) {
                return stream_slot;
            }
            return nullptr;
        }
        return nullptr;
    }

    void collect_cond_exchange_release_slots(const Expr* expr,
                                             const FunctionDecl* fn,
                                             const CfgState& state,
                                             llvm::SmallVectorImpl<const Slot*>& out,
                                             unsigned depth = 0) const {
        if (!expr || depth > 8) return;
        expr = unwrap_identity_preserving_casts(expr, context, /*unwrap_explicit=*/true, fn,
                                                current_slots, &state, current_dmi_this_slot);
        if (!expr) return;
        if (const auto* bin = dyn_cast<BinaryOperator>(expr); bin && bin->getOpcode() == BO_Comma) {
            collect_cond_exchange_release_slots(bin->getRHS(), fn, state, out, depth + 1);
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            collect_cond_exchange_release_slots(sel, fn, state, out, depth + 1);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            collect_cond_exchange_release_slots(cond->getTrueExpr(), fn, state, out, depth + 1);
            collect_cond_exchange_release_slots(cond->getFalseExpr(), fn, state, out, depth + 1);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            collect_cond_exchange_release_slots(bcond->getCommon(), fn, state, out, depth + 1);
            collect_cond_exchange_release_slots(bcond->getFalseExpr(), fn, state, out, depth + 1);
            return;
        }
        if (const Slot* s = resolve_result_slot(expr, fn, &state); s && s->is_exchange_result()) {
            if (std::find(out.begin(), out.end(), s) == out.end()) {
                out.push_back(s);
            }
        }
    }

    void release_slot(const Slot* slot,
                      bool from_rebind_call,
                      llvm::StringRef expected_kind,
                      SourceLocation call_loc,
                      CfgState& state,
                      bool diagnose) {
        if (!slot) return;

        bool has_direct_rebind = false;
        PendingRebindInfo rebind_info;
        if (from_rebind_call) {
            if (auto rb_it = state.pending_rebinds.find(slot);
                rb_it != state.pending_rebinds.end() && rb_it->second.direct_call) {
                rebind_info = rb_it->second;
                has_direct_rebind = true;
            }
        }

        const auto group = state.alias_group(slot);
        bool any_closed = false;
        bool any_open = false;
        std::string active_kind;
        for (const Slot* member : group) {
            const ResourceValue rv = state.get_slot(member);
            if (rv.may_be_closed()) any_closed = true;
            if (rv.may_be_open()) any_open = true;
            if (!rv.kind.empty()) {
                if (active_kind.empty()) active_kind = rv.kind;
                else if (active_kind != rv.kind) active_kind = kMixedKind.str();
            }
        }

        // Collect any underlying descriptors adopted by this wrapper (e.g., fdopen/fdopendir).
        bool adopted_already_closed = false;
        llvm::SmallVector<std::pair<const Slot*, bool>, 2> adopted_to_close;
        for (const Slot* member : group) {
            if (auto it = state.adopted_from.find(member); it != state.adopted_from.end()) {
                if (it->second.src_closed) adopted_already_closed = true;
                if (it->second.src_fd) {
                    adopted_to_close.push_back({it->second.src_fd, it->second.confirmed});
                }
                state.adopted_from.erase(it);
            }
        }

        if (any_closed || adopted_already_closed) {
            if (diagnose) {
                emit_slot(call_loc, DiagKind::DoubleRelease, kDiagDoubleRelease, slot);
            }
        } else if (!expected_kind.empty() && !active_kind.empty() && active_kind != expected_kind) {
            if (diagnose) {
                emit_slot(call_loc, DiagKind::Mismatch, kDiagMismatch, slot);
            }
        }

        for (const Slot* member : group) {
            state.invalidate_pending_rebinds_for(member);
            ResourceValue& rv = state.vars[member];
            if (any_open || rv.may_be_open()) {
                rv.bits = static_cast<uint8_t>((rv.bits & ~ResourceValue::BitOpen) |
                                               ResourceValue::BitClosed);
            } else if (rv.bits == ResourceValue::BitUnowned) {
                // Closing an unowned handle (e.g. a function parameter) transitions it to Closed
                // so a subsequent double close or use-after-close is still caught.
                rv.bits = ResourceValue::BitClosed;
            } else {
                rv.bits = static_cast<uint8_t>(rv.bits | ResourceValue::BitClosed);
            }
            if (rv.kind.empty() && !expected_kind.empty()) rv.kind = expected_kind.str();
            state.invalidate_guards_for(member);
        }
        state.satisfy_open_alias_deps(group, CfgState::DepSatisfyKind::Close, expected_kind);

        // Releasing a wrapper also closes its adopted underlying descriptor(s) and their aliases.
        for (const auto& [src_fd, confirmed] : adopted_to_close) {
            close_adopted_fd_group(src_fd, confirmed, state);
        }

        // If a live wrapper has adopted a member of `group`, record that its underlying
        // descriptor has been directly closed so releasing the wrapper catches double-close.
        for (auto& [wrapper, info] : state.adopted_from) {
            if (info.src_fd && state.are_aliased(info.src_fd, slot)) {
                info.src_closed = true;
            }
        }

        // For direct releases of rebind calls whose failure preserves the pre-call target
        // (e.g. `close(dup2(src, dst))`, `close(signalfd(sfd, ...))`), the failure path passes
        // -1 to the releaser (no-op) and retains the pre-call target state. Join that failure
        // state back with the post-release success state.
        if (has_direct_rebind && rebind_info.on_failure == RebindFailureAction::RestoreTarget) {
            for (const auto& [sv, saved_rv] : rebind_info.saved_states) {
                if (auto it = state.vars.find(sv); it != state.vars.end()) {
                    it->second.join_from(saved_rv);
                } else {
                    state.vars[sv] = saved_rv;
                }
            }
            if (!rebind_info.saved_open_deps.empty() && state.get_slot(slot).may_be_open()) {
                llvm::SmallVector<const Slot*, 2> restored_deps;
                bool all_live = true;
                for (const Slot* d : rebind_info.saved_open_deps) {
                    if (!d || !state.vars.count(d)) {
                        all_live = false;
                        break;
                    }
                    const Slot* mapped = state.alias_root(d);
                    if (mapped != slot && !state.are_aliased(mapped, slot)) {
                        restored_deps.push_back(mapped);
                    }
                }
                if (all_live) {
                    CfgState::normalize_dep_list(slot, restored_deps);
                    if (!restored_deps.empty()) {
                        state.open_alias_deps[slot] = std::move(restored_deps);
                    }
                }
            }
        }

        if (slot->is_exchange_result()) {
            retire_exchange_subtree(slot, state);
        }
    }

    void handle_release(const Expr* arg,
                        llvm::StringRef expected_kind,
                        SourceLocation call_loc,
                        const FunctionDecl* fn,
                        CfgState& state,
                        bool diagnose) {
        const Slot* slot = nullptr;
        bool from_rebind_call = false;
        if (expected_kind == "fd") {
            slot = find_const_fd_slot_for_expr(arg);
        }
        if (!slot) {
            slot = resolve_result_slot(arg, fn, &state);
        }
        if (!slot) {
            slot = resolve_rebind_release_slot(arg, fn, state);
            from_rebind_call = (slot != nullptr);
        }
        if (slot) {
            release_slot(slot, from_rebind_call, expected_kind, call_loc, state, diagnose);
            return;
        }
        llvm::SmallVector<const Slot*, 2> cond_ex_slots;
        collect_cond_exchange_release_slots(arg, fn, state, cond_ex_slots);
        bool diagnosed_mismatch = false;
        for (const Slot* ex_s : cond_ex_slots) {
            if (diagnose && !expected_kind.empty()) {
                const auto group = state.alias_group(ex_s);
                bool any_closed = false;
                std::string active_kind;
                for (const Slot* member : group) {
                    const ResourceValue rv = state.get_slot(member);
                    if (rv.may_be_closed()) any_closed = true;
                    if (!rv.kind.empty()) {
                        if (active_kind.empty()) active_kind = rv.kind;
                        else if (active_kind != rv.kind) active_kind = kMixedKind.str();
                    }
                    if (auto it = state.adopted_from.find(member);
                        it != state.adopted_from.end() && it->second.src_closed) {
                        any_closed = true;
                    }
                }
                if (!any_closed && !active_kind.empty() && active_kind != expected_kind) {
                    diagnosed_mismatch = true;
                }
            }
            release_slot(ex_s, false, expected_kind, call_loc, state, diagnose);
        }
        if (diagnose && !diagnosed_mismatch && !expected_kind.empty()) {
            const RhsInfo rhs = compute_rhs(arg, fn, state);
            if (rhs.has_resource && !rhs.value.kind.empty() && rhs.value.kind != expected_kind) {
                emit(call_loc, DiagKind::Mismatch, kDiagMismatch, call_loc);
            }
        }
    }

    llvm::SmallVector<std::pair<const Slot*, ResourceValue>, 4> capture_group_states(
        const Slot* slot, const CfgState& state) const {
        llvm::SmallVector<std::pair<const Slot*, ResourceValue>, 4> saved;
        auto group = state.alias_group(slot);
        std::sort(group.begin(), group.end(), CfgState::slot_less);
        for (const Slot* m : group) {
            saved.push_back({m, state.get_slot(m)});
        }
        return saved;
    }

    // Compute the ResourceValue produced by an RHS expression (without re-running CFG side effects).
    struct RhsInfo {
        ResourceValue value = ResourceValue::unowned();
        const Slot* source_slot = nullptr;
        const Slot* adopted_slot = nullptr;
        bool has_resource = false;
        bool from_rebind_call = false;
        llvm::SmallVector<const Slot*, 2> open_alias_deps;
        bool may_acquire_rebind = false;
        // When a field initializer aliases an earlier sibling sub-slot inside the same
        // aggregate being constructed (e.g., `int copy = fd;`), this stores the sibling's
        // path within the aggregate so `assign_to_slot` binds them into the same alias group.
        llvm::SmallVector<FieldStep, 4> sibling_source_suffix;
        // Sibling sub-slot paths conditionally covering this field's Open state
        // (e.g., `int copy = cond ? fd : -1;`).
        llvm::SmallVector<llvm::SmallVector<FieldStep, 4>, 2> sibling_open_deps;
        bool from_sibling_init = false;
        // Tracked slot whose Open ownership is guaranteed transferred to the conditional
        // result because the condition proves it invalid on the other branch and the other
        // branch cannot re-open it (e.g., `p ?: fopen(...)` or `p ? p : fopen(...)`).
        const Slot* transferred_open_slot = nullptr;
    };

    struct SubSlotRhs {
        llvm::SmallVector<FieldStep, 4> suffix;
        QualType type;
        RhsInfo info;
        SourceLocation expr_loc;
    };

    struct AggregateInitContext {
        llvm::ArrayRef<FieldStep> this_prefix;
        const llvm::SmallVectorImpl<SubSlotRhs>* sibling_subs = nullptr;
    };

    const SubSlotRhs* find_sibling_sub(const AggregateInitContext* init_ctx,
                                       llvm::ArrayRef<FieldStep> this_rel_path) const {
        if (!init_ctx || !init_ctx->sibling_subs || this_rel_path.empty()) return nullptr;
        llvm::SmallVector<FieldStep, 4> full(init_ctx->this_prefix.begin(),
                                             init_ctx->this_prefix.end());
        full.append(this_rel_path.begin(), this_rel_path.end());
        for (auto it = init_ctx->sibling_subs->rbegin(); it != init_ctx->sibling_subs->rend();
             ++it) {
            if (it->suffix == full) return &*it;
        }
        return nullptr;
    }

    static void merge_conditional_open_deps(
        const RhsInfo& t,
        const RhsInfo& f,
        const CfgState& state,
        llvm::SmallVectorImpl<const Slot*>& out,
        llvm::SmallVectorImpl<llvm::SmallVector<FieldStep, 4>>& out_siblings) {
        auto branch_deps =
            [&](const RhsInfo& b, llvm::SmallVectorImpl<const Slot*>& dst,
                llvm::SmallVectorImpl<llvm::SmallVector<FieldStep, 4>>& dst_sibs) -> bool {
            if (!b.value.may_be_open()) return true;
            if (b.source_slot) {
                if (b.source_slot->is_exchange_result()) {
                    if (auto it = state.open_alias_deps.find(b.source_slot);
                        it != state.open_alias_deps.end() && !it->second.empty()) {
                        for (const Slot* d : it->second) {
                            if (d && !d->is_exchange_result()) {
                                dst.push_back(state.alias_root(d));
                            }
                        }
                        return !dst.empty();
                    }
                    for (const Slot* m : state.alias_group(b.source_slot)) {
                        if (m != b.source_slot && !m->is_exchange_result() &&
                            state.vars.count(m)) {
                            dst.push_back(state.alias_root(m));
                            return true;
                        }
                    }
                    return false;
                }
                dst.push_back(state.alias_root(b.source_slot));
                return true;
            }
            if (!b.sibling_source_suffix.empty()) {
                dst_sibs.push_back(b.sibling_source_suffix);
                return true;
            }
            if (!b.open_alias_deps.empty() || !b.sibling_open_deps.empty()) {
                for (const Slot* d : b.open_alias_deps) dst.push_back(state.alias_root(d));
                for (const auto& s : b.sibling_open_deps) dst_sibs.push_back(s);
                return true;
            }
            return false;
        };
        llvm::SmallVector<const Slot*, 4> d1;
        llvm::SmallVector<const Slot*, 4> d2;
        llvm::SmallVector<llvm::SmallVector<FieldStep, 4>, 2> s1;
        llvm::SmallVector<llvm::SmallVector<FieldStep, 4>, 2> s2;
        if (branch_deps(t, d1, s1) && branch_deps(f, d2, s2)) {
            out.append(d1.begin(), d1.end());
            out.append(d2.begin(), d2.end());
            std::sort(out.begin(), out.end(), CfgState::slot_less);
            out.erase(std::unique(out.begin(), out.end()), out.end());
            for (const auto& suf : s1) {
                if (std::find(out_siblings.begin(), out_siblings.end(), suf) ==
                    out_siblings.end()) {
                    out_siblings.push_back(suf);
                }
            }
            for (const auto& suf : s2) {
                if (std::find(out_siblings.begin(), out_siblings.end(), suf) ==
                    out_siblings.end()) {
                    out_siblings.push_back(suf);
                }
            }
        }
    }

    // Resolve the descriptor slot passed to `fdopen(arg0, ...)` / `fdopendir(arg0)`.
    // Returns an existing tracked slot if one uniquely owns `arg0`. Otherwise sets
    // `needs_temp_slot` when `arg0` may directly acquire an unslotted temporary descriptor.
    const Slot* resolve_existing_adopted_fd_slot(const Expr* arg0,
                                                 const FunctionDecl* fn,
                                                 const CfgState& state,
                                                 bool& needs_temp_slot) const {
        needs_temp_slot = false;
        if (!arg0) return nullptr;
        if (const Slot* cslot = find_const_fd_slot_for_expr(arg0)) {
            return cslot;
        }
        if (const Slot* direct = resolve_result_slot(arg0, fn, &state)) {
            return direct;
        }
        const RhsInfo info = compute_rhs(arg0, fn, state);
        if (info.source_slot && !info.may_acquire_rebind) {
            return info.source_slot;
        }
        if (info.has_resource && info.value.may_be_open() &&
            (info.may_acquire_rebind || (!info.source_slot && info.open_alias_deps.empty()))) {
            needs_temp_slot = true;
        }
        return nullptr;
    }

    RhsInfo compute_rhs(const Expr* rhs,
                        const FunctionDecl* fn,
                        const CfgState& state,
                        unsigned depth = 0,
                        llvm::SmallPtrSetImpl<const Expr*>* visited_default_inits = nullptr,
                        const AggregateInitContext* init_ctx = nullptr) const {
        if (depth > 8) return {};
        rhs = unwrap_identity_preserving_casts(rhs, context, /*unwrap_explicit=*/true, fn,
                                               current_slots, &state, current_dmi_this_slot);
        if (!rhs) return {};

        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(rhs)) {
            const Expr* inner = die->getExpr();
            if (!inner) return {};
            llvm::SmallPtrSet<const Expr*, 8> local_visited;
            auto* visited = visited_default_inits ? visited_default_inits : &local_visited;
            if (!visited->insert(inner).second) return {};
            const RhsInfo res = compute_rhs(inner, fn, state, depth + 1, visited, init_ctx);
            visited->erase(inner);
            return res;
        }

        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(rhs)) {
            const Expr* inner = dae->getExpr();
            if (!inner) return {};
            llvm::SmallPtrSet<const Expr*, 8> local_visited;
            auto* visited = visited_default_inits ? visited_default_inits : &local_visited;
            if (!visited->insert(inner).second) return {};
            const RhsInfo res = compute_rhs(inner, fn, state, depth + 1, visited, init_ctx);
            visited->erase(inner);
            return res;
        }

        if (is_postfix_inc_dec_op(rhs)) {
            if (const Slot* ex_slot = current_slots->find_exchange_slot(rhs)) {
                if (state.vars.count(ex_slot)) {
                    return RhsInfo{state.get_slot(ex_slot), ex_slot, nullptr, true, false};
                }
            }
            return {};
        }

        if (const auto* call = dyn_cast<CallExpr>(rhs)) {
            if (is_std_exchange(call)) {
                if (const Slot* ex_slot = current_slots->find_exchange_slot(call)) {
                    if (state.vars.count(ex_slot)) {
                        return RhsInfo{state.get_slot(ex_slot), ex_slot, nullptr, true, false};
                    }
                }
                return {};
            }
            const FunctionDecl* callee = call->getDirectCallee();
            if (is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
                const Expr* arg1 = call->getArg(1);
                const bool is_dup3 = callee && callee->getName() == "dup3";
                int64_t cval = 0;
                if (eval_int_const(arg1, cval)) {
                    // Duplicating onto stdin/stdout/stderr (0/1/2) does not create an owned handle.
                    if (cval >= 0 && cval <= 2) return {};
                    if (cval >= 3) {
                        int64_t src_cval = 0;
                        const bool same_const_fd =
                            eval_int_const(call->getArg(0), src_cval) && src_cval == cval;
                        const Slot* cslot = current_slots->find_const_fd(cval);
                        const bool same_target =
                            same_const_fd ||
                            (cslot && is_same_dup_target(call, fn, state, cslot));
                        if (same_target && is_dup3) return {};
                        if (cslot && state.vars.count(cslot)) {
                            return RhsInfo{state.get_slot(cslot), cslot, nullptr, true,
                                           !same_target};
                        }
                        if (same_target) return {};
                        return RhsInfo{ResourceValue::open("fd", call->getType()), nullptr,
                                       nullptr, true, false};
                    }
                    return {};
                }
                if (const Slot* dst_slot = resolve_result_slot(arg1, fn, &state)) {
                    const bool same_target = is_same_dup_target(call, fn, state, dst_slot);
                    if (same_target && is_dup3) return {};
                    if (state.vars.count(dst_slot) || dst_slot->has_param_root()) {
                        return RhsInfo{state.get_slot(dst_slot), dst_slot, nullptr, true,
                                       !same_target};
                    }
                }
                return {};
            }
            if (is_signalfd_fn(callee) && call->getNumArgs() >= 1) {
                const Slot* fd_slot = nullptr;
                const SignalfdMode mode = classify_signalfd_call(call, fn, state, fd_slot);
                switch (mode) {
                    case SignalfdMode::Acquire:
                        return RhsInfo{ResourceValue::open("fd", call->getType()), nullptr,
                                       nullptr, true, false};
                    case SignalfdMode::ReconfigSlot:
                        if (fd_slot && state.vars.count(fd_slot)) {
                            const ResourceValue rv = state.get_slot(fd_slot);
                            if (rv.bits == ResourceValue::BitClosed) return {};
                            return RhsInfo{rv, fd_slot, nullptr, true, true};
                        }
                        return {};
                    case SignalfdMode::MaybeAcquireReconfigSlot:
                        if (fd_slot && state.vars.count(fd_slot)) {
                            return RhsInfo{ResourceValue::open("fd", call->getType()), fd_slot,
                                           nullptr, true, true, {}, /*may_acquire_rebind=*/true};
                        }
                        return RhsInfo{ResourceValue::open("fd", call->getType()), nullptr,
                                       nullptr, true, false};
                    case SignalfdMode::ReconfigConst:
                    case SignalfdMode::None:
                        return {};
                }
            }
            if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
                const Expr* arg2 = call->getArg(2);
                if (const Slot* stream_slot = resolve_result_slot(arg2, fn, &state)) {
                    if (state.vars.count(stream_slot)) {
                        const ResourceValue rv = state.get_slot(stream_slot);
                        if (rv.bits == ResourceValue::BitClosed) return {};
                        return RhsInfo{rv, stream_slot, nullptr, true, true};
                    }
                    return {};
                }
                if (compute_rhs(arg2, fn, state).has_resource) {
                    return RhsInfo{ResourceValue::open("FILE", call->getType()), nullptr, nullptr,
                                   true, false};
                }
                return {};
            }
            const llvm::StringRef k = acquire_return_kind(call, context);
            if (!k.empty()) {
                const Slot* adopted = nullptr;
                if (is_fd_taking_wrapper(callee) && call->getNumArgs() >= 1) {
                    bool needs_temp_slot = false;
                    adopted = resolve_existing_adopted_fd_slot(call->getArg(0), fn, state,
                                                               needs_temp_slot);
                    if (!adopted && needs_temp_slot) {
                        adopted = current_slots->find_temp_fd(call);
                    }
                }
                return RhsInfo{ResourceValue::open(k, call->getType()), nullptr, adopted, true,
                               false};
            }
            if (const LambdaCaptureSummary* sum = find_lambda_call_summary(call);
                sum && !sum->direct_returned_slots.empty()) {
                if (!sum->has_non_direct_return) {
                    const Slot* common = sum->direct_returned_slots[0];
                    bool all_same = true;
                    for (size_t i = 1; i < sum->direct_returned_slots.size(); ++i) {
                        const Slot* s = sum->direct_returned_slots[i];
                        if (s != common && !state.are_aliased(s, common)) {
                            all_same = false;
                            break;
                        }
                    }
                    if (all_same) {
                        for (const Slot* s : sum->direct_returned_slots) {
                            if (state.get_slot(s).may_be_open()) {
                                common = s;
                                break;
                            }
                        }
                        if (state.vars.count(common) || common->has_param_root()) {
                            return RhsInfo{state.get_slot(common), common, nullptr, true, false};
                        }
                        return {};
                    }
                }
                ResourceValue merged = sum->has_non_direct_return
                                           ? ResourceValue::unowned()
                                           : ResourceValue{0, "", {}, false};
                bool any_tracked = false;
                llvm::SmallVector<const Slot*, 2> deps;
                for (const Slot* s : sum->direct_returned_slots) {
                    if (state.vars.count(s) || s->has_param_root()) {
                        const ResourceValue rv = state.get_slot(s);
                        if (!any_tracked && !sum->has_non_direct_return) {
                            merged = rv;
                        } else {
                            merged.join_from(rv);
                        }
                        any_tracked = true;
                        if (rv.may_be_open()) {
                            deps.push_back(state.alias_root(s));
                        }
                    } else {
                        merged.join_from(ResourceValue::unowned());
                    }
                }
                if (!any_tracked) return {};
                RhsInfo res{merged, nullptr, nullptr, true, false, {}};
                if (merged.may_be_open() && !deps.empty()) {
                    std::sort(deps.begin(), deps.end(), CfgState::slot_less);
                    deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
                    res.open_alias_deps = std::move(deps);
                }
                return res;
            }
            return {};
        }

        if (const Slot* src = resolve_direct_slot(rhs, fn, &state)) {
            if (state.vars.count(src) || src->has_param_root()) {
                return RhsInfo{state.get_slot(src), src, nullptr, true, false};
            }
            return {};
        }

        if (init_ctx && init_ctx->sibling_subs) {
            llvm::SmallVector<FieldStep, 4> this_path;
            if (extract_this_field_path(rhs, this_path) && !this_path.empty()) {
                if (const SubSlotRhs* sib = find_sibling_sub(init_ctx, this_path)) {
                    RhsInfo info = sib->info;
                    if (info.sibling_source_suffix.empty()) {
                        info.sibling_source_suffix = sib->suffix;
                    }
                    info.from_sibling_init = true;
                    return info;
                }
                return {};
            }
        }

        // Copy/move constructor of a non-RAII custom handle struct: `CustomHandle h2 = h1;`
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(rhs)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent()) && ctor->getNumArgs() == 1 &&
                is_fieldwise_identity_copy_or_move_ctor(decl)) {
                return compute_rhs(ctor->getArg(0), fn, state, depth + 1, visited_default_inits,
                                   init_ctx);
            }
            return {};
        }

        if (const Expr* sel = resolve_const_conditional_branch(rhs, context)) {
            return compute_rhs(sel, fn, state, depth + 1, visited_default_inits, init_ctx);
        }

        if (const auto* cond_base = dyn_cast<AbstractConditionalOperator>(rhs)) {
            const Expr* cond_expr = nullptr;
            const Expr* true_expr = nullptr;
            const Expr* false_expr = cond_base->getFalseExpr();
            if (const auto* cond = dyn_cast<ConditionalOperator>(cond_base)) {
                cond_expr = cond->getCond();
                true_expr = cond->getTrueExpr();
            } else if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(cond_base)) {
                cond_expr = bcond->getCommon();
                true_expr = bcond->getCommon();
            }
            if (!true_expr || !false_expr) return {};
            const RhsInfo t = compute_rhs(true_expr, fn, state, depth + 1, visited_default_inits,
                                          init_ctx);
            const RhsInfo f = compute_rhs(false_expr, fn, state, depth + 1, visited_default_inits,
                                          init_ctx);
            if (!t.has_resource && !f.has_resource) return {};
            ResourceValue merged = t.has_resource ? t.value : ResourceValue::unowned();
            merged.join_from(f.has_resource ? f.value : ResourceValue::unowned());
            const Slot* source_slot = nullptr;
            if (t.source_slot && f.source_slot &&
                state.are_aliased(t.source_slot, f.source_slot)) {
                source_slot = t.value.may_be_open() ? t.source_slot : f.source_slot;
            }
            llvm::SmallVector<FieldStep, 4> sibling_source_suffix;
            if (!t.sibling_source_suffix.empty() &&
                t.sibling_source_suffix == f.sibling_source_suffix) {
                sibling_source_suffix = t.sibling_source_suffix;
            }
            const Slot* adopted = nullptr;
            if (t.adopted_slot &&
                (!f.has_resource || (!f.adopted_slot && t.adopted_slot->is_temp_fd()))) {
                adopted = t.adopted_slot;
            } else if (f.adopted_slot &&
                       (!t.has_resource || (!t.adopted_slot && f.adopted_slot->is_temp_fd()))) {
                adopted = f.adopted_slot;
            } else if (t.adopted_slot == f.adopted_slot) {
                adopted = t.adopted_slot;
            }
            RhsInfo res{merged, source_slot, adopted, true, false, {}};
            res.sibling_source_suffix = std::move(sibling_source_suffix);
            res.from_sibling_init = !res.sibling_source_suffix.empty();
            if (!source_slot && res.sibling_source_suffix.empty() && merged.may_be_open()) {
                merge_conditional_open_deps(t, f, state, res.open_alias_deps,
                                            res.sibling_open_deps);
                auto group_has_open = [&](const Slot* s) -> bool {
                    if (!s) return false;
                    for (const Slot* m : state.alias_group(s)) {
                        if (state.get_slot(m).may_be_open()) return true;
                    }
                    return false;
                };
                GuardInfo gi;
                if (cond_expr && extract_guard(cond_expr, fn, state, gi) && !gi.empty()) {
                    auto aliases_any_target = [&](const Slot* s) {
                        for (const Slot* t : gi.targets) {
                            if (state.are_aliased(s, t)) return true;
                        }
                        return false;
                    };
                    if (gi.true_means_valid && t.source_slot && group_has_open(t.source_slot) &&
                        aliases_any_target(t.source_slot) &&
                        !expr_may_reopen_slot(false_expr, t.source_slot, fn, state)) {
                        res.transferred_open_slot = t.source_slot;
                    } else if (!gi.true_means_valid && f.source_slot &&
                               group_has_open(f.source_slot) &&
                               aliases_any_target(f.source_slot) &&
                               !expr_may_reopen_slot(true_expr, f.source_slot, fn, state)) {
                        res.transferred_open_slot = f.source_slot;
                    }
                }
            }
            return res;
        }

        if (const auto* bin = dyn_cast<BinaryOperator>(rhs)) {
            if (bin->getOpcode() == BO_Comma) {
                return compute_rhs(bin->getRHS(), fn, state, depth + 1, visited_default_inits,
                                   init_ctx);
            }
            if (bin->getOpcode() == BO_Assign ||
                (bin->isCompoundAssignmentOp() && is_identity_compound_assign(bin))) {
                if (const Slot* lhs_slot = resolve_result_slot(bin->getLHS(), fn, &state)) {
                    if (state.vars.count(lhs_slot)) {
                        return RhsInfo{state.get_slot(lhs_slot), lhs_slot, nullptr, true, false,
                                       {}};
                    }
                    return {};
                }
                if (bin->getOpcode() != BO_Assign) return {};
                RhsInfo rhs_info = compute_rhs(bin->getRHS(), fn, state, depth + 1,
                                               visited_default_inits, init_ctx);
                if (rhs_info.has_resource) {
                    const FieldDecl* src_field = nullptr;
                    const QualType src_ty =
                        get_rhs_effective_src_type(rhs_info, bin->getRHS(), src_field, fn, state);
                    if (!is_guard_preserving_lhs_write(bin->getLHS(), src_ty, context, src_field)) {
                        return {};
                    }
                }
                if (is_escaping_lhs(bin->getLHS(), fn, *current_slots, current_dmi_this_slot) &&
                    rhs_info.value.may_be_open()) {
                    rhs_info.value.bits = static_cast<uint8_t>(
                        (rhs_info.value.bits & ~ResourceValue::BitOpen) |
                        ResourceValue::BitEscaped);
                }
                return rhs_info;
            }
        }

        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(rhs);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            if (const Slot* lhs_slot =
                    resolve_result_slot(op->getArg(0), fn, &state, op->getArg(0)->isLValue())) {
                if (state.vars.count(lhs_slot)) {
                    return RhsInfo{state.get_slot(lhs_slot), lhs_slot, nullptr, true, false, {}};
                }
                return {};
            }
            RhsInfo rhs_info = compute_rhs(op->getArg(1), fn, state, depth + 1,
                                           visited_default_inits, init_ctx);
            if (is_escaping_lhs(op->getArg(0), fn, *current_slots, current_dmi_this_slot) &&
                rhs_info.value.may_be_open()) {
                rhs_info.value.bits = static_cast<uint8_t>(
                    (rhs_info.value.bits & ~ResourceValue::BitOpen) |
                    ResourceValue::BitEscaped);
            }
            return rhs_info;
        }

        // Non-direct member expression (e.g., `(do_log(), h).fd`, `(cond ? h1 : h2).fd`,
        // `get_pair().a`, or `FdHolder{open("a", 0)}.fd`).
        if (const auto* mem = dyn_cast<MemberExpr>(rhs); mem && !mem->isArrow()) {
            if (const Slot* src = resolve_result_slot(mem, fn, &state)) {
                if (state.vars.count(src) || src->has_param_root()) {
                    return RhsInfo{state.get_slot(src), src, nullptr, true, false, {}};
                }
            }
            if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
                llvm::SmallVector<FieldStep, 4> prefix;
                llvm::SmallVector<SubSlotRhs, 4> subs;
                if (collect_aggregate_rhs(mem->getBase(), fn, state, prefix, subs, depth + 1,
                                          visited_default_inits)) {
                    for (const SubSlotRhs& sub : subs) {
                        if (sub.suffix.size() == 1 && sub.suffix[0].field == field) {
                            RhsInfo extracted = sub.info;
                            extracted.sibling_source_suffix.clear();
                            extracted.sibling_open_deps.clear();
                            extracted.from_sibling_init = false;
                            return extracted;
                        }
                    }
                }
            }
        }

        return {};
    }

    QualType get_rhs_effective_src_type(const RhsInfo& info,
                                        const Expr* rhs,
                                        const FieldDecl*& out_src_field,
                                        const FunctionDecl* fn,
                                        const CfgState& state) const {
        out_src_field = nullptr;
        if (!info.value.origin_type_mixed && !info.value.origin_type.isNull()) {
            return info.value.origin_type;
        }
        if (rhs) {
            if (const Expr* unwrapped = unwrap_identity_preserving_casts(
                    rhs, context, /*unwrap_explicit=*/true, fn, current_slots, &state,
                    current_dmi_this_slot)) {
                const QualType ty = effective_expr_value_type(unwrapped, context, fn, current_slots,
                                                              &state, current_dmi_this_slot, 0,
                                                              &out_src_field);
                if (!ty.isNull()) return ty;
            }
        }
        if (info.source_slot) {
            out_src_field = info.source_slot->terminal_field();
            return info.source_slot->type.getNonReferenceType();
        }
        return (rhs && !rhs->getType().isNull()) ? rhs->getType().getNonReferenceType()
                                                 : QualType();
    }

    void collect_field_init(
        const Expr* init,
        QualType field_type,
        const FunctionDecl* fn,
        const CfgState& state,
        llvm::SmallVectorImpl<FieldStep>& prefix,
        llvm::SmallVectorImpl<SubSlotRhs>& out,
        unsigned depth,
        llvm::SmallPtrSetImpl<const Expr*>* visited_default_inits = nullptr,
        llvm::SmallPtrSetImpl<const CXXConstructorDecl*>* visited_ctors = nullptr,
        const AggregateInitContext* init_ctx = nullptr) const {
        if (!init || depth > 8) return;
        if (is_trackable_aggregate_type(field_type) &&
            collect_aggregate_rhs(init, fn, state, prefix, out, depth + 1, visited_default_inits,
                                  visited_ctors, init_ctx)) {
            return;
        }
        const RhsInfo fi = compute_rhs(init, fn, state, depth + 1, visited_default_inits, init_ctx);
        if (fi.has_resource) {
            const FieldDecl* dst_field = !prefix.empty() ? prefix.back().field : nullptr;
            const QualType dst_ty = field_type.isNull() ? init->getType() : field_type;
            const FieldDecl* src_field = nullptr;
            const QualType src_ty = get_rhs_effective_src_type(fi, init, src_field, fn, state);
            if (!is_guard_preserving_target_write(dst_ty, dst_field, src_ty, src_field, context)) {
                return;
            }
            const Expr* loc_expr = strip_wrappers(init);
            out.push_back(SubSlotRhs{
                llvm::SmallVector<FieldStep, 4>(prefix.begin(), prefix.end()),
                dst_ty, fi,
                (loc_expr && loc_expr->getBeginLoc().isValid()) ? loc_expr->getBeginLoc()
                                                                : init->getBeginLoc()});
        }
    }

    // Fallback default-member-initializer walker for defaulted default constructors
    // when Clang has not synthesized `CXXCtorInitializer` entries (or for `ImplicitValueInitExpr`).
    void collect_record_default_inits(
        const CXXRecordDecl* rec,
        const FunctionDecl* fn,
        const CfgState& state,
        llvm::SmallVectorImpl<FieldStep>& prefix,
        llvm::SmallVectorImpl<SubSlotRhs>& out,
        unsigned depth,
        llvm::SmallPtrSetImpl<const Expr*>* visited_default_inits,
        llvm::SmallPtrSetImpl<const CXXConstructorDecl*>* visited_ctors,
        llvm::SmallPtrSetImpl<const CXXRecordDecl*>* visited_records = nullptr) const {
        if (!rec || !rec->hasDefinition() || is_raii_class(rec) || rec->isLambda() || depth > 8) {
            return;
        }
        // If `rec` has a user-provided (non-defaulted) default constructor, delegate to it
        // rather than assuming raw default member initializers survive constructor execution.
        for (const CXXConstructorDecl* c : rec->ctors()) {
            if (!c || c->isDeleted() || !c->isDefaultConstructor()) continue;
            if (!is_ctor_defaulted(c)) {
                collect_ctor_member_inits(c, fn, state, prefix, out, depth + 1,
                                          visited_default_inits, visited_ctors);
                return;
            }
        }
        llvm::SmallPtrSet<const CXXRecordDecl*, 8> local_visited;
        auto* vrec = visited_records ? visited_records : &local_visited;
        if (!vrec->insert(rec).second) return;

        const llvm::SmallVector<FieldStep, 4> obj_prefix(prefix.begin(), prefix.end());
        const AggregateInitContext this_obj_ctx{obj_prefix, &out};

        for (const CXXBaseSpecifier& base : rec->bases()) {
            if (const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl()) {
                collect_record_default_inits(brec, fn, state, prefix, out, depth + 1,
                                             visited_default_inits, visited_ctors, vrec);
            }
        }
        for (const FieldDecl* field : rec->fields()) {
            if (!field || field->isUnnamedBitField()) continue;
            prefix.push_back(FieldStep{field, -1});
            if (field->hasInClassInitializer()) {
                if (const Expr* init = field->getInClassInitializer()) {
                    llvm::SmallPtrSet<const Expr*, 8> local_inits;
                    auto* vinits = visited_default_inits ? visited_default_inits : &local_inits;
                    if (vinits->insert(init).second) {
                        collect_field_init(init, field->getType(), fn, state, prefix, out,
                                           depth + 1, vinits, visited_ctors, &this_obj_ctx);
                        vinits->erase(init);
                    }
                }
            } else if (is_trackable_aggregate_type(field->getType())) {
                if (const CXXRecordDecl* frec =
                        field->getType().getNonReferenceType()->getAsCXXRecordDecl()) {
                    collect_record_default_inits(frec, fn, state, prefix, out, depth + 1,
                                                 visited_default_inits, visited_ctors, vrec);
                }
            }
            prefix.pop_back();
        }
        vrec->erase(rec);
    }

    // Collect non-parameter acquisitions performed by a non-RAII constructor's member/base/
    // delegating initializers (including `CXXDefaultInitExpr` in-class initializers and
    // nested default-constructed aggregate fields).
    void collect_ctor_member_inits(
        const CXXConstructorDecl* decl,
        const FunctionDecl* fn,
        const CfgState& state,
        llvm::SmallVectorImpl<FieldStep>& prefix,
        llvm::SmallVectorImpl<SubSlotRhs>& out,
        unsigned depth,
        llvm::SmallPtrSetImpl<const Expr*>* visited_default_inits,
        llvm::SmallPtrSetImpl<const CXXConstructorDecl*>* visited_ctors) const {
        if (!decl || is_raii_class(decl->getParent()) || depth > 8) return;
        // If a user-provided constructor has a non-empty or out-of-line body, conservatively
        // avoid assuming initializer-acquired resources remain open after construction.
        if (!ctor_has_trivial_empty_body(decl)) return;
        llvm::SmallPtrSet<const CXXConstructorDecl*, 8> local_ctors;
        auto* vctors = visited_ctors ? visited_ctors : &local_ctors;
        if (!vctors->insert(decl).second) return;

        const llvm::SmallVector<FieldStep, 4> obj_prefix(prefix.begin(), prefix.end());
        const AggregateInitContext this_obj_ctx{obj_prefix, &out};
        auto has_exact_sub = [&](llvm::ArrayRef<FieldStep> p) {
            for (const SubSlotRhs& e : out) {
                if (e.suffix.size() == p.size() &&
                    std::equal(e.suffix.begin(), e.suffix.end(), p.begin())) {
                    return true;
                }
            }
            return false;
        };

        const auto* def = dyn_cast_or_null<CXXConstructorDecl>(decl->getDefinition());
        if (def && !def->inits().empty()) {
            for (const CXXCtorInitializer* init : def->inits()) {
                const Expr* init_expr = init ? init->getInit() : nullptr;
                if (!init_expr) continue;
                if (init->isAnyMemberInitializer()) {
                    if (const FieldDecl* field = init->getAnyMember()) {
                        prefix.push_back(FieldStep{field, -1});
                        if (!has_exact_sub(prefix)) {
                            collect_field_init(init_expr, field->getType(), fn, state, prefix, out,
                                               depth + 1, visited_default_inits, vctors,
                                               &this_obj_ctx);
                        }
                        prefix.pop_back();
                    }
                } else if (init->isBaseInitializer() || init->isDelegatingInitializer()) {
                    collect_aggregate_rhs(init_expr, fn, state, prefix, out, depth + 1,
                                          visited_default_inits, vctors, &this_obj_ctx);
                }
            }
        } else if (decl->isDefaultConstructor() && is_ctor_defaulted(decl)) {
            collect_record_default_inits(decl->getParent(), fn, state, prefix, out, depth + 1,
                                         visited_default_inits, vctors, nullptr);
        }
        vctors->erase(decl);
    }

    bool collect_init_obj_rhs(const Slot* obj_slot,
                              const CfgState& state,
                              llvm::SmallVectorImpl<FieldStep>& prefix,
                              llvm::SmallVectorImpl<SubSlotRhs>& out,
                              SourceLocation expr_loc) const {
        if (!obj_slot || !obj_slot->is_init_obj()) return false;
        const auto strict_subs = state.slots_with_prefix(obj_slot, /*strict=*/true);
        llvm::SmallVector<std::pair<const Slot*, llvm::SmallVector<FieldStep, 4>>, 4> emitted;
        for (const Slot* sub : strict_subs) {
            llvm::SmallVector<FieldStep, 4> full(prefix.begin(), prefix.end());
            full.append(sub->path.begin() + obj_slot->path.size(), sub->path.end());

            const auto group = state.alias_group(sub);
            const Slot* ext_alias = nullptr;
            bool group_has_open = false;
            std::string group_kind = state.get_slot(sub).kind;
            for (const Slot* m : group) {
                const ResourceValue mrv = state.get_slot(m);
                if (mrv.may_be_open()) group_has_open = true;
                if (group_kind.empty() && !mrv.kind.empty()) group_kind = mrv.kind;
                if (!m->is_init_obj() && !m->is_exchange_result() &&
                    (state.vars.count(m) || m->has_param_root())) {
                    if (!ext_alias) {
                        ext_alias = m;
                    } else if (m->has_param_root() != ext_alias->has_param_root()) {
                        if (!m->has_param_root()) ext_alias = m;
                    } else if (CfgState::slot_less(m, ext_alias)) {
                        ext_alias = m;
                    }
                }
            }

            const llvm::SmallVector<FieldStep, 4>* sib_suffix = nullptr;
            for (const auto& [prev_slot, prev_full] : emitted) {
                if (state.are_aliased(sub, prev_slot)) {
                    sib_suffix = &prev_full;
                    break;
                }
            }

            ResourceValue rv = state.get_slot(sub);
            if (!sib_suffix && group_has_open && !rv.may_be_open()) {
                rv.bits = static_cast<uint8_t>((rv.bits & ~ResourceValue::BitEscaped) |
                                               ResourceValue::BitOpen);
                if (rv.kind.empty()) rv.kind = group_kind;
            }

            const Slot* adopted = nullptr;
            if (auto ait = state.adopted_from.find(sub); ait != state.adopted_from.end()) {
                adopted = ait->second.src_fd;
            }

            RhsInfo info;
            info.value = rv;
            info.has_resource = true;
            info.adopted_slot = adopted;
            info.from_sibling_init = true;
            if (ext_alias) {
                info.source_slot = ext_alias;
            }
            if (sib_suffix) {
                info.sibling_source_suffix = *sib_suffix;
            }
            if (!info.source_slot && info.sibling_source_suffix.empty() && rv.may_be_open()) {
                if (auto dit = state.open_alias_deps.find(sub);
                    dit != state.open_alias_deps.end()) {
                    for (const Slot* d : dit->second) {
                        if (!d) continue;
                        if (d->is_init_obj() && d->has_prefix(obj_slot)) {
                            llvm::SmallVector<FieldStep, 4> dep_full(prefix.begin(), prefix.end());
                            dep_full.append(d->path.begin() + obj_slot->path.size(), d->path.end());
                            info.sibling_open_deps.push_back(std::move(dep_full));
                        } else if (!d->is_init_obj() && !d->is_exchange_result()) {
                            info.open_alias_deps.push_back(d);
                        }
                    }
                }
            }

            emitted.push_back({sub, full});
            out.push_back(SubSlotRhs{std::move(full), sub->type, std::move(info), expr_loc});
        }
        return true;
    }

    // Decompose a non-RAII aggregate/struct RHS into per-sub-slot RhsInfo entries.
    // Returns true if `rhs` was decomposed as an aggregate initializer / constructor /
    // tracked aggregate with sub-slots; returns false for whole-struct resource values
    // (such as `acquire_custom_box()` or `CustomBoxHandle h2 = h1;`).
    bool collect_aggregate_rhs(
        const Expr* rhs,
        const FunctionDecl* fn,
        const CfgState& state,
        llvm::SmallVectorImpl<FieldStep>& prefix,
        llvm::SmallVectorImpl<SubSlotRhs>& out,
        unsigned depth = 0,
        llvm::SmallPtrSetImpl<const Expr*>* visited_default_inits = nullptr,
        llvm::SmallPtrSetImpl<const CXXConstructorDecl*>* visited_ctors = nullptr,
        const AggregateInitContext* init_ctx = nullptr) const {
        if (!rhs || depth > 8) return false;
        rhs = unwrap_identity_preserving_casts(rhs, context, /*unwrap_explicit=*/true, fn,
                                               current_slots, &state, current_dmi_this_slot);
        if (!rhs) return false;

        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(rhs)) {
            const Expr* inner = die->getExpr();
            if (!inner) return false;
            llvm::SmallPtrSet<const Expr*, 8> local_visited;
            auto* visited = visited_default_inits ? visited_default_inits : &local_visited;
            if (!visited->insert(inner).second) return false;
            const bool res = collect_aggregate_rhs(inner, fn, state, prefix, out, depth + 1,
                                                   visited, visited_ctors, init_ctx);
            visited->erase(inner);
            return res;
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(rhs)) {
            const Expr* inner = dae->getExpr();
            if (!inner) return false;
            llvm::SmallPtrSet<const Expr*, 8> local_visited;
            auto* visited = visited_default_inits ? visited_default_inits : &local_visited;
            if (!visited->insert(inner).second) return false;
            const bool res = collect_aggregate_rhs(inner, fn, state, prefix, out, depth + 1,
                                                   visited, visited_ctors, init_ctx);
            visited->erase(inner);
            return res;
        }
        if (const auto* ivi = dyn_cast<ImplicitValueInitExpr>(rhs)) {
            if (const CXXRecordDecl* rec = ivi->getType()->getAsCXXRecordDecl();
                rec && !is_raii_class(rec) && !rec->isLambda()) {
                collect_record_default_inits(rec, fn, state, prefix, out, depth + 1,
                                             visited_default_inits, visited_ctors, nullptr);
                return true;
            }
            return false;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(rhs)) {
            if (bin->getOpcode() == BO_Comma) {
                return collect_aggregate_rhs(bin->getRHS(), fn, state, prefix, out, depth + 1,
                                             visited_default_inits, visited_ctors, init_ctx);
            }
            if (bin->getOpcode() == BO_Assign) {
                return collect_aggregate_rhs(bin->getLHS(), fn, state, prefix, out, depth + 1,
                                             visited_default_inits, visited_ctors, init_ctx);
            }
            return false;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(rhs);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
            return collect_aggregate_rhs(op->getArg(0), fn, state, prefix, out, depth + 1,
                                         visited_default_inits, visited_ctors, init_ctx);
        }
        if (const Expr* sel = resolve_const_conditional_branch(rhs, context)) {
            return collect_aggregate_rhs(sel, fn, state, prefix, out, depth + 1,
                                         visited_default_inits, visited_ctors, init_ctx);
        }
        if (const auto* cond_base = dyn_cast<AbstractConditionalOperator>(rhs)) {
            const Expr* true_expr = nullptr;
            const Expr* false_expr = cond_base->getFalseExpr();
            if (const auto* cond = dyn_cast<ConditionalOperator>(cond_base)) {
                true_expr = cond->getTrueExpr();
            } else if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(cond_base)) {
                true_expr = bcond->getCommon();
            }
            if (!true_expr || !false_expr) return false;
            llvm::SmallVector<FieldStep, 4> empty_prefix;
            llvm::SmallVector<SubSlotRhs, 4> t_subs;
            llvm::SmallVector<SubSlotRhs, 4> f_subs;
            const bool t_ok = collect_aggregate_rhs(true_expr, fn, state, empty_prefix, t_subs,
                                                    depth + 1, visited_default_inits,
                                                    visited_ctors, init_ctx);
            empty_prefix.clear();
            const bool f_ok = collect_aggregate_rhs(false_expr, fn, state, empty_prefix, f_subs,
                                                    depth + 1, visited_default_inits,
                                                    visited_ctors, init_ctx);
            if (!t_ok && !f_ok) return false;
            llvm::SmallVector<llvm::SmallVector<FieldStep, 4>, 4> all_suffixes;
            auto add_suffix = [&](const llvm::SmallVector<FieldStep, 4>& s) {
                for (const auto& existing : all_suffixes) {
                    if (existing == s) return;
                }
                all_suffixes.push_back(s);
            };
            for (const auto& e : t_subs) add_suffix(e.suffix);
            for (const auto& e : f_subs) add_suffix(e.suffix);

            auto find_sub = [](const llvm::SmallVector<SubSlotRhs, 4>& list,
                               const llvm::SmallVector<FieldStep, 4>& suf) -> const SubSlotRhs* {
                for (const auto& e : list) {
                    if (e.suffix == suf) return &e;
                }
                return nullptr;
            };
            auto qualify_sib_suffix = [&](const llvm::SmallVector<FieldStep, 4>& suf,
                                          const llvm::SmallVector<SubSlotRhs, 4>& local_list) {
                if (!prefix.empty() && find_sub(local_list, suf) != nullptr) {
                    llvm::SmallVector<FieldStep, 4> qualified(prefix.begin(), prefix.end());
                    qualified.append(suf.begin(), suf.end());
                    return qualified;
                }
                return suf;
            };
            auto qualify_rhs_info = [&](RhsInfo info,
                                        const llvm::SmallVector<SubSlotRhs, 4>& local_list) {
                if (!info.sibling_source_suffix.empty()) {
                    info.sibling_source_suffix =
                        qualify_sib_suffix(info.sibling_source_suffix, local_list);
                }
                for (auto& dep_suf : info.sibling_open_deps) {
                    dep_suf = qualify_sib_suffix(dep_suf, local_list);
                }
                return info;
            };
            for (const auto& suf : all_suffixes) {
                const SubSlotRhs* t = find_sub(t_subs, suf);
                const SubSlotRhs* f = find_sub(f_subs, suf);
                const RhsInfo t_info = t ? qualify_rhs_info(t->info, t_subs) : RhsInfo{};
                const RhsInfo f_info = f ? qualify_rhs_info(f->info, f_subs) : RhsInfo{};
                ResourceValue merged = t ? t_info.value : ResourceValue::unowned();
                merged.join_from(f ? f_info.value : ResourceValue::unowned());
                const Slot* source_slot = nullptr;
                if (t && f && t_info.source_slot && f_info.source_slot &&
                    state.are_aliased(t_info.source_slot, f_info.source_slot)) {
                    source_slot = t_info.value.may_be_open() ? t_info.source_slot
                                                             : f_info.source_slot;
                }
                llvm::SmallVector<FieldStep, 4> sibling_source_suffix;
                if (t && f && !t_info.sibling_source_suffix.empty() &&
                    t_info.sibling_source_suffix == f_info.sibling_source_suffix) {
                    sibling_source_suffix = t_info.sibling_source_suffix;
                }
                const Slot* adopted = nullptr;
                if (t && t_info.adopted_slot && !f) {
                    adopted = t_info.adopted_slot;
                } else if (f && f_info.adopted_slot && !t) {
                    adopted = f_info.adopted_slot;
                } else if (t && f && t_info.adopted_slot == f_info.adopted_slot) {
                    adopted = t_info.adopted_slot;
                }
                RhsInfo merged_info{merged, source_slot, adopted, true, false, {}};
                merged_info.sibling_source_suffix = std::move(sibling_source_suffix);
                merged_info.from_sibling_init = !merged_info.sibling_source_suffix.empty();
                if (!source_slot && merged_info.sibling_source_suffix.empty() &&
                    merged.may_be_open()) {
                    merge_conditional_open_deps(t_info, f_info, state, merged_info.open_alias_deps,
                                                merged_info.sibling_open_deps);
                }
                llvm::SmallVector<FieldStep, 4> full(prefix.begin(), prefix.end());
                full.append(suf.begin(), suf.end());
                out.push_back(SubSlotRhs{std::move(full), t ? t->type : f->type,
                                         std::move(merged_info), t ? t->expr_loc : f->expr_loc});
            }
            return true;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(rhs, agg)) {
            if (const Slot* obj = current_slots->find_init_obj_slot(agg.expr);
                obj && state.has_init_obj(agg.expr)) {
                return collect_init_obj_rhs(obj, state, prefix, out, agg.expr->getBeginLoc());
            }
            if (const RecordDecl* rd =
                    !agg.type.isNull() ? agg.type->getAsRecordDecl() : nullptr) {
                const llvm::SmallVector<FieldStep, 4> obj_prefix(prefix.begin(), prefix.end());
                const AggregateInitContext this_obj_ctx{obj_prefix, &out};
                if (rd->isUnion()) {
                    if (const FieldDecl* ufield = resolve_union_init_field(rd, agg);
                        ufield && !agg.inits.empty()) {
                        const Expr* elem = agg.inits[0];
                        const AggregateInitContext* elem_ctx =
                            isa_and_nonnull<CXXDefaultInitExpr>(strip_wrappers(elem))
                                ? &this_obj_ctx
                                : init_ctx;
                        prefix.push_back(FieldStep{ufield, -1});
                        collect_field_init(elem, ufield->getType(), fn, state, prefix, out,
                                           depth + 1, visited_default_inits, visited_ctors,
                                           elem_ctx);
                        prefix.pop_back();
                    }
                } else {
                    unsigned idx = 0;
                    if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
                        const unsigned num_bases = cxx->getNumBases();
                        for (; idx < num_bases && idx < agg.inits.size(); ++idx) {
                            const Expr* elem = agg.inits[idx];
                            const AggregateInitContext* elem_ctx =
                                isa_and_nonnull<CXXDefaultInitExpr>(strip_wrappers(elem))
                                    ? &this_obj_ctx
                                    : init_ctx;
                            collect_aggregate_rhs(elem, fn, state, prefix, out, depth + 1,
                                                  visited_default_inits, visited_ctors, elem_ctx);
                        }
                    }
                    auto field_it = rd->field_begin();
                    for (; idx < agg.inits.size(); ++idx) {
                        while (field_it != rd->field_end() && field_it->isUnnamedBitField()) {
                            ++field_it;
                        }
                        const FieldDecl* field =
                            (field_it != rd->field_end()) ? *field_it++ : nullptr;
                        if (!field) continue;
                        const Expr* elem = agg.inits[idx];
                        const AggregateInitContext* elem_ctx =
                            isa_and_nonnull<CXXDefaultInitExpr>(strip_wrappers(elem))
                                ? &this_obj_ctx
                                : init_ctx;
                        prefix.push_back(FieldStep{field, -1});
                        collect_field_init(elem, field->getType(), fn, state, prefix, out,
                                           depth + 1, visited_default_inits, visited_ctors,
                                           elem_ctx);
                        prefix.pop_back();
                    }
                }
                return true;
            }
            return false;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(rhs)) {
            if (const Slot* obj = current_slots->find_init_obj_slot(ctor);
                obj && state.has_init_obj(ctor)) {
                return collect_init_obj_rhs(obj, state, prefix, out, ctor->getBeginLoc());
            }
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (!decl || is_raii_class(decl->getParent())) return false;
            if (is_fieldwise_identity_copy_or_move_ctor(decl) && ctor->getNumArgs() == 1) {
                return collect_aggregate_rhs(ctor->getArg(0), fn, state, prefix, out, depth + 1,
                                             visited_default_inits, visited_ctors, init_ctx);
            }
            if (ctor->getNumArgs() > 0) {
                const CtorParamSummary& summary = summarize_ctor_params(decl, ctor_param_cache);
                const bool allow_synthetic =
                    ctor_has_trivial_empty_body(decl) && !decl->isCopyOrMoveConstructor();
                struct MappedSrcRange {
                    llvm::SmallVector<FieldStep, 4> src_path;
                    size_t out_begin = 0;
                    size_t out_end = 0;
                    llvm::SmallVector<FieldStep, 4> first_prefix;
                };
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const Expr* arg = ctor->getArg(i);
                    bool mapped_any = false;
                    llvm::SmallVector<MappedSrcRange, 4> mapped_ranges;
                    for (const CtorParamPath& entry : summary.surviving_param_paths) {
                        if (entry.param_idx != i) continue;
                        mapped_any = true;
                        const MappedSrcRange* prior = nullptr;
                        for (const MappedSrcRange& mr : mapped_ranges) {
                            if (mr.src_path == entry.src_path) {
                                prior = &mr;
                                break;
                            }
                        }
                        const size_t saved_len = prefix.size();
                        prefix.append(entry.path.begin(), entry.path.end());
                        if (!prior) {
                            const size_t out_begin = out.size();
                            llvm::SmallVector<FieldStep, 4> first_prefix(prefix.begin(),
                                                                         prefix.end());
                            if (entry.src_path.empty()) {
                                QualType ftype = (!entry.path.empty() && entry.path.back().field)
                                                     ? entry.path.back().field->getType()
                                                     : arg->getType();
                                collect_field_init(arg, ftype, fn, state, prefix, out, depth + 1,
                                                   visited_default_inits, visited_ctors, init_ctx);
                            } else if (const Slot* arg_slot =
                                           resolve_result_slot(arg, fn, &state)) {
                                if (const Slot* src_slot =
                                        current_slots->get_subpath(arg_slot, entry.src_path)) {
                                    const auto strict_subs =
                                        state.slots_with_prefix(src_slot, /*strict=*/true);
                                    if (!strict_subs.empty()) {
                                        for (const Slot* s : strict_subs) {
                                            llvm::SmallVector<FieldStep, 4> full(prefix.begin(),
                                                                                 prefix.end());
                                            full.append(s->path.begin() + src_slot->path.size(),
                                                        s->path.end());
                                            out.push_back(SubSlotRhs{
                                                std::move(full), s->type,
                                                RhsInfo{state.get_slot(s), s, nullptr, true, false},
                                                arg->getBeginLoc()});
                                        }
                                    } else if (state.vars.count(src_slot) ||
                                               src_slot->has_param_root()) {
                                        QualType ftype =
                                            (!entry.path.empty() && entry.path.back().field)
                                                ? entry.path.back().field->getType()
                                                : src_slot->type;
                                        out.push_back(SubSlotRhs{
                                            llvm::SmallVector<FieldStep, 4>(prefix.begin(),
                                                                            prefix.end()),
                                            ftype,
                                            RhsInfo{state.get_slot(src_slot), src_slot, nullptr,
                                                    true, false},
                                            arg->getBeginLoc()});
                                    }
                                }
                            } else {
                                llvm::SmallVector<FieldStep, 4> empty_prefix;
                                llvm::SmallVector<SubSlotRhs, 4> arg_subs;
                                if (collect_aggregate_rhs(arg, fn, state, empty_prefix, arg_subs,
                                                          depth + 1, visited_default_inits,
                                                          visited_ctors, init_ctx)) {
                                    for (const SubSlotRhs& asub : arg_subs) {
                                        if (!field_path_has_prefix(asub.suffix, entry.src_path)) {
                                            continue;
                                        }
                                        llvm::SmallVector<FieldStep, 4> full(prefix.begin(),
                                                                             prefix.end());
                                        full.append(asub.suffix.begin() + entry.src_path.size(),
                                                    asub.suffix.end());
                                        RhsInfo extracted = asub.info;
                                        extracted.sibling_source_suffix.clear();
                                        extracted.sibling_open_deps.clear();
                                        extracted.from_sibling_init = false;
                                        out.push_back(SubSlotRhs{std::move(full), asub.type,
                                                                 std::move(extracted),
                                                                 asub.expr_loc});
                                    }
                                }
                            }
                            mapped_ranges.push_back(MappedSrcRange{
                                entry.src_path, out_begin, out.size(), std::move(first_prefix)});
                        } else {
                            // Alias subsequent fields initialized from the same constructor
                            // argument / source sub-field to the first field's sub-slots.
                            for (size_t k = prior->out_begin; k < prior->out_end; ++k) {
                                const SubSlotRhs src_sub = out[k];
                                if (!field_path_has_prefix(src_sub.suffix, prior->first_prefix)) {
                                    continue;
                                }
                                llvm::SmallVector<FieldStep, 4> full(prefix.begin(), prefix.end());
                                full.append(src_sub.suffix.begin() + prior->first_prefix.size(),
                                            src_sub.suffix.end());
                                RhsInfo dup_info = src_sub.info;
                                if (dup_info.sibling_source_suffix.empty()) {
                                    dup_info.sibling_source_suffix = src_sub.suffix;
                                }
                                dup_info.from_sibling_init = true;
                                out.push_back(SubSlotRhs{std::move(full), src_sub.type,
                                                         std::move(dup_info), src_sub.expr_loc});
                            }
                        }
                        prefix.resize(saved_len);
                    }
                    if (!mapped_any && allow_synthetic && !summary.is_param_consumed(i) &&
                        !summary.is_param_opaque(i)) {
                        prefix.push_back(FieldStep{nullptr, static_cast<int>(i)});
                        collect_field_init(arg, arg->getType(), fn, state, prefix, out, depth + 1,
                                           visited_default_inits, visited_ctors, init_ctx);
                        prefix.pop_back();
                    }
                }
            }
            collect_ctor_member_inits(decl, fn, state, prefix, out, depth + 1,
                                      visited_default_inits, visited_ctors);
            return true;
        }
        if (const Slot* src = resolve_result_slot(rhs, fn, &state)) {
            const auto strict_subs = state.slots_with_prefix(src, /*strict=*/true);
            if (!strict_subs.empty()) {
                for (const Slot* s : strict_subs) {
                    llvm::SmallVector<FieldStep, 4> full(prefix.begin(), prefix.end());
                    full.append(s->path.begin() + src->path.size(), s->path.end());
                    out.push_back(SubSlotRhs{
                        std::move(full), s->type,
                        RhsInfo{state.get_slot(s), s, nullptr, true, false}, rhs->getBeginLoc()});
                }
                return true;
            }
        }
        if (init_ctx && init_ctx->sibling_subs) {
            llvm::SmallVector<FieldStep, 4> this_path;
            if (extract_this_field_path(rhs, this_path) && !this_path.empty()) {
                llvm::SmallVector<FieldStep, 4> sib_prefix(init_ctx->this_prefix.begin(),
                                                           init_ctx->this_prefix.end());
                sib_prefix.append(this_path.begin(), this_path.end());
                const size_t existing_n = init_ctx->sibling_subs->size();
                bool found_any = false;
                for (size_t k = 0; k < existing_n; ++k) {
                    const SubSlotRhs src_sub = (*init_ctx->sibling_subs)[k];
                    if (src_sub.suffix.size() <= sib_prefix.size() ||
                        !field_path_has_prefix(src_sub.suffix, sib_prefix)) {
                        continue;
                    }
                    found_any = true;
                    llvm::SmallVector<FieldStep, 4> full(prefix.begin(), prefix.end());
                    full.append(src_sub.suffix.begin() + sib_prefix.size(), src_sub.suffix.end());
                    RhsInfo dup_info = src_sub.info;
                    if (dup_info.sibling_source_suffix.empty()) {
                        dup_info.sibling_source_suffix = src_sub.suffix;
                    }
                    dup_info.from_sibling_init = true;
                    out.push_back(SubSlotRhs{std::move(full), src_sub.type, std::move(dup_info),
                                             rhs->getBeginLoc()});
                }
                if (found_any) return true;
            }
        }
        return false;
    }

    // Overwrite and remove any existing strict sub-slots under `dst` (e.g., when overwriting
    // an aggregate with a fresh value that no longer populates those fields).
    void drop_old_sub_slots(const Slot* dst,
                            SourceLocation assign_loc,
                            CfgState& state,
                            bool diagnose,
                            bool is_init,
                            const llvm::SmallPtrSetImpl<const Slot*>* keep_slots = nullptr) {
        for (const Slot* old_sub : state.slots_with_prefix(dst, /*strict=*/true)) {
            if (keep_slots && keep_slots->count(old_sub)) continue;
            if (!is_init) {
                if (!state.transfer_open_to_surviving_alias(old_sub)) {
                    if (state.get_slot(old_sub).may_be_open() && diagnose) {
                        emit_slot(assign_loc, DiagKind::Overwrite, kDiagOverwrite, old_sub);
                    }
                }
            }
            state.invalidate_adoptions_for(old_sub);
            state.invalidate_pending_rebinds_for(old_sub);
            state.break_aliases_for(old_sub);
            state.invalidate_guards_for(old_sub);
            state.bool_guards.erase(old_sub);
            state.vars.erase(old_sub);
        }
        if (!state.bool_guards.empty()) {
            llvm::SmallVector<const Slot*, 4> drop_bg;
            for (const auto& [gs, _] : state.bool_guards) {
                if (gs->has_prefix(dst) && gs != dst && (!keep_slots || !keep_slots->count(gs))) {
                    drop_bg.push_back(gs);
                }
            }
            for (const Slot* gs : drop_bg) state.bool_guards.erase(gs);
        }
    }

    void assign_single_slot_info(const Slot* dst,
                                 const RhsInfo& info,
                                 SourceLocation assign_loc,
                                 SourceLocation uac_loc,
                                 CfgState& state,
                                 bool diagnose,
                                 bool is_init) {
        if (!dst) return;

        // Extract any pending conditional rebind from a direct rebind call on RHS
        // (dup2/dup3, signalfd reconfig, freopen) or from copying a pending return var.
        bool has_rebind = false;
        PendingRebindInfo rebind_info;
        if (info.source_slot) {
            if (info.from_rebind_call) {
                if (auto it = state.pending_rebinds.find(info.source_slot);
                    it != state.pending_rebinds.end() && it->second.direct_call) {
                    rebind_info = it->second;
                    state.pending_rebinds.erase(it);
                    rebind_info.direct_call = false;
                    has_rebind = true;
                }
            } else {
                if (auto it = state.pending_rebinds.find(info.source_slot);
                    it != state.pending_rebinds.end() && !it->second.direct_call) {
                    rebind_info = it->second;
                    has_rebind = true;
                }
            }
        }

        // Self-assignment `h = h` (or `dst = dup2(src, dst)`, `fd = signalfd(fd, ...)`,
        // `f = freopen(..., f)`).
        if (info.source_slot == dst) {
            if (info.may_acquire_rebind) {
                // Nonconstant signalfd(fd, ...) where fd may be -1 or an existing open fd:
                // on success `dst` holds a guaranteed Open fd (possibly newly acquired and thus
                // no longer guaranteed to alias prior aliases/open_alias_deps), while failure
                // restores/diagnoses via pending_rebinds.
                for (const Slot* member : state.alias_group(dst)) {
                    if (member == dst) continue;
                    auto it = state.vars.find(member);
                    if (it != state.vars.end() && it->second.may_be_open()) {
                        it->second.bits = static_cast<uint8_t>(
                            (it->second.bits & ~ResourceValue::BitOpen) |
                            ResourceValue::BitEscaped);
                    }
                }
                state.break_aliases_for(dst);
                state.open_alias_deps.erase(dst);
                state.invalidate_guards_for(dst);
                state.vars[dst] = info.value;
            }
            if (has_rebind && info.from_rebind_call) {
                rebind_info.overwritten_slot = dst;
                rebind_info.assign_loc = assign_loc;
                state.pending_rebinds[dst] = std::move(rebind_info);
            }
            return;
        }

        const bool same_alias = info.source_slot && state.are_aliased(dst, info.source_slot);
        const bool preserves_open =
            same_alias ||
            (info.transferred_open_slot && state.are_aliased(dst, info.transferred_open_slot));

        // Check overwrite leak on existing open slot (preserving ownership in any surviving alias).
        if (!is_init && !preserves_open) {
            if (!state.transfer_open_to_surviving_alias(dst)) {
                if (state.get_slot(dst).may_be_open() && diagnose) {
                    emit_slot(assign_loc, DiagKind::Overwrite, kDiagOverwrite, dst);
                }
            }
        }

        // Re-assigning from an existing must-alias preserves the handle and its alias group.
        if (same_alias) {
            if (!info.from_rebind_call && !info.from_sibling_init && info.value.may_be_closed()) {
                check_use_after_close(info.source_slot, uac_loc, state, diagnose);
            }
            if (info.may_acquire_rebind) {
                for (const Slot* member : state.alias_group(info.source_slot)) {
                    if (member == dst) continue;
                    auto it = state.vars.find(member);
                    if (it != state.vars.end() && it->second.may_be_open()) {
                        it->second.bits = static_cast<uint8_t>(
                            (it->second.bits & ~ResourceValue::BitOpen) |
                            ResourceValue::BitEscaped);
                    }
                }
                state.break_aliases_for(dst);
                state.open_alias_deps.erase(dst);
                state.invalidate_guards_for(dst);
                state.vars[dst] = info.value;
            }
            if (has_rebind && info.from_rebind_call) {
                rebind_info.overwritten_slot = dst;
                rebind_info.assign_loc = assign_loc;
                state.pending_rebinds[dst] = std::move(rebind_info);
            }
            return;
        }

        llvm::SmallVector<const Slot*, 4> transferred_group;
        if (info.transferred_open_slot) {
            transferred_group = state.alias_group(info.transferred_open_slot);
        }

        state.invalidate_adoptions_for(dst);
        state.invalidate_pending_rebinds_for(dst);
        state.break_aliases_for(dst);
        state.invalidate_guards_for(dst);

        if (info.source_slot) {
            // Slot-to-slot transfer: dst receives src's resource state.
            if (!info.from_rebind_call && !info.from_sibling_init && info.value.may_be_closed()) {
                check_use_after_close(info.source_slot, uac_loc, state, diagnose);
            }
            // Preserve alias-group membership even when src already transferred Open ownership
            // to another alias (e.g. `int b = a; int c = a; close(c); close(b);`).
            // When `info.may_acquire_rebind` is true, `dst` may hold a newly created fd while
            // `info.source_slot` remains -1, so do not must-alias `dst` to `info.source_slot`.
            const bool track_alias =
                !info.may_acquire_rebind &&
                (info.value.bits != ResourceValue::BitUnowned || !info.value.kind.empty() ||
                 info.source_slot->has_param_root() ||
                 state.alias_group(info.source_slot).size() > 1 || has_rebind);
            // Avoid populating strictly-Unowned non-aliased non-root field slots (e.g., `tag`).
            if (!dst->is_root() && !track_alias && !info.may_acquire_rebind &&
                info.value.bits == ResourceValue::BitUnowned && info.value.kind.empty()) {
                state.vars.erase(dst);
                return;
            }
            state.vars[dst] = info.value;
            if (info.value.may_be_open()) {
                // Propagate any conditional open-alias coverage from source_slot to dst before
                // marking source_slot's alias group as Escaped (unless dst may be newly acquired).
                if (!info.may_acquire_rebind) {
                    if (auto dep_it = state.open_alias_deps.find(info.source_slot);
                        dep_it != state.open_alias_deps.end()) {
                        llvm::SmallVector<const Slot*, 2> moved = dep_it->second;
                        state.open_alias_deps.erase(dep_it);
                        CfgState::normalize_dep_list(dst, moved);
                        if (!moved.empty()) {
                            state.open_alias_deps[dst] = std::move(moved);
                        }
                    }
                }
                // Mark source (and any open aliases in its group) as Escaped so only dst warns
                // if leaked, while keeping alias link so closing any alias closes all.
                for (const Slot* member : state.alias_group(info.source_slot)) {
                    auto it = state.vars.find(member);
                    if (it != state.vars.end() && it->second.may_be_open()) {
                        it->second.bits = static_cast<uint8_t>(
                            (it->second.bits & ~ResourceValue::BitOpen) |
                            ResourceValue::BitEscaped);
                    }
                }
            }
            if (track_alias) {
                if (info.source_slot->has_param_root()) {
                    state.vars.try_emplace(info.source_slot, ResourceValue::unowned());
                }
                state.add_alias(dst, info.source_slot);
            }
            if (has_rebind) {
                state.pending_rebinds[dst] = std::move(rebind_info);
            }
        } else if (info.has_resource) {
            if (!transferred_group.empty() && info.value.may_be_open()) {
                for (const Slot* member : transferred_group) {
                    if (member == dst) continue;
                    auto it = state.vars.find(member);
                    if (it != state.vars.end() && it->second.may_be_open()) {
                        it->second.bits = static_cast<uint8_t>(
                            (it->second.bits & ~ResourceValue::BitOpen) |
                            ResourceValue::BitEscaped);
                    }
                }
            }
            state.vars[dst] = info.value;
            if (info.value.may_be_open() && !info.open_alias_deps.empty()) {
                llvm::SmallVector<const Slot*, 2> deps = info.open_alias_deps;
                CfgState::normalize_dep_list(dst, deps);
                if (!deps.empty()) {
                    state.open_alias_deps[dst] = std::move(deps);
                }
            }
            if (info.adopted_slot) {
                state.adopted_from[dst] = AdoptedInfo{info.adopted_slot, false, false};
            }
        } else {
            // Resetting to sentinel (-1, nullptr) or any unowned value -> Unowned.
            if (dst->is_root()) {
                if (is_init) {
                    if (!dst->type.isNull() &&
                        (dst->type->isIntegerType() || dst->type->isPointerType() ||
                         dst->type->isRecordType())) {
                        state.vars[dst] = ResourceValue::unowned();
                    }
                } else if (state.vars.count(dst)) {
                    state.vars[dst] = ResourceValue::unowned();
                }
            } else {
                state.vars.erase(dst);
            }
        }
    }

    bool is_bool_guard_trackable_slot(const Slot* dst, const FunctionDecl* fn) const {
        if (!dst || dst->type.isNull() || !dst->type->isBooleanType()) return false;
        if (dst->type.isVolatileQualified()) return false;
        if (dst->var) {
            if (!is_local_tracked_var(dst->var, fn)) return false;
            if (dst->var->isInitCapture()) return false;
            if (dst->var->getType().getNonReferenceType().isVolatileQualified()) return false;
        }
        for (const FieldStep& step : dst->path) {
            if (!step.field) continue;
            const QualType ft = step.field->getType();
            if (ft->isReferenceType()) return false;
            if (ft.isVolatileQualified()) return false;
            if (step.field->isMutable()) return false;
            if (const RecordDecl* parent = step.field->getParent(); parent && parent->isUnion()) {
                return false;
            }
        }
        return true;
    }

    bool is_identity_compound_assign(const BinaryOperator* bin) const {
        if (!bin || !bin->isCompoundAssignmentOp()) return false;
        const Expr* lhs = bin->getLHS();
        const Expr* rhs = bin->getRHS();
        if (!lhs || !rhs) return false;
        const QualType lhs_ty = lhs->getType().getNonReferenceType();
        if (lhs_ty.isNull() || lhs_ty->isBooleanType()) return false;
        const bool is_int = lhs_ty->isIntegerType();
        const bool is_ptr = lhs_ty->isPointerType();
        if (!is_int && !is_ptr) return false;
        const Expr* rhs_stripped = rhs->IgnoreParenImpCasts();
        if (!rhs_stripped || rhs_stripped->isValueDependent() || rhs_stripped->isTypeDependent()) {
            return false;
        }
        Expr::EvalResult res;
        if (!rhs_stripped->EvaluateAsInt(res, context) || res.HasSideEffects) return false;
        const llvm::APSInt val = res.Val.getInt();
        switch (bin->getOpcode()) {
        case BO_AddAssign:
        case BO_SubAssign:
            return val == 0;
        case BO_OrAssign:
        case BO_XorAssign:
        case BO_ShlAssign:
        case BO_ShrAssign:
            return is_int && val == 0;
        case BO_MulAssign:
        case BO_DivAssign:
            return is_int && val == 1;
        default:
            return false;
        }
    }

    void overwrite_mutated_slot(const Slot* dst,
                                SourceLocation op_loc,
                                CfgState& state,
                                bool diagnose) {
        if (!dst || dst->is_exchange_result()) return;
        drop_old_sub_slots(dst, op_loc, state, diagnose, /*is_init=*/false);
        state.erase_bool_guards_under(dst);
        assign_single_slot_info(dst, RhsInfo{}, op_loc, op_loc, state, diagnose, /*is_init=*/false);
    }

    void mutate_lvalue_expr(const Expr* lval,
                            SourceLocation op_loc,
                            const Expr* postfix_expr,
                            bool postfix_consumed,
                            bool whole_slot_only,
                            const FunctionDecl* fn,
                            CfgState& state,
                            bool diagnose,
                            llvm::ArrayRef<FieldStep> field_suffix = {},
                            unsigned depth = 0) {
        if (!lval || depth > 8) return;
        const Expr* stripped = strip_wrappers(lval);
        if (!stripped) return;

        if (const Expr* sel = resolve_const_conditional_branch(stripped, context)) {
            mutate_lvalue_expr(sel, op_loc, postfix_expr, postfix_consumed, whole_slot_only, fn,
                               state, diagnose, field_suffix, depth + 1);
            return;
        }
        // Fork conditional lvalues before calling `resolve_result_slot`, because value-aliased
        // variables (`int b = a;`) are distinct storage locations (`&a != &b`).
        if (const auto* cond = dyn_cast<ConditionalOperator>(stripped)) {
            CfgState t_state = state;
            CfgState f_state = state;
            refine_cond_branch(cond->getCond(), true, fn, t_state, false);
            refine_cond_branch(cond->getCond(), false, fn, f_state, false);
            mutate_lvalue_expr(cond->getTrueExpr(), op_loc, postfix_expr, postfix_consumed,
                               whole_slot_only, fn, t_state, diagnose, field_suffix, depth + 1);
            mutate_lvalue_expr(cond->getFalseExpr(), op_loc, postfix_expr, postfix_consumed,
                               whole_slot_only, fn, f_state, diagnose, field_suffix, depth + 1);
            state = std::move(t_state);
            state.join_from(f_state);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(stripped)) {
            CfgState t_state = state;
            CfgState f_state = state;
            refine_cond_branch(bcond->getCommon(), true, fn, t_state, false);
            refine_cond_branch(bcond->getCommon(), false, fn, f_state, false);
            mutate_lvalue_expr(bcond->getCommon(), op_loc, postfix_expr, postfix_consumed,
                               whole_slot_only, fn, t_state, diagnose, field_suffix, depth + 1);
            mutate_lvalue_expr(bcond->getFalseExpr(), op_loc, postfix_expr, postfix_consumed,
                               whole_slot_only, fn, f_state, diagnose, field_suffix, depth + 1);
            state = std::move(t_state);
            state.join_from(f_state);
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(stripped)) {
            if (!cast_expr->getType()->isVoidType() && !is_boolean_converting_cast(cast_expr)) {
                mutate_lvalue_expr(cast_expr->getSubExpr(), op_loc, postfix_expr, postfix_consumed,
                                   whole_slot_only, fn, state, diagnose, field_suffix, depth + 1);
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(stripped)) {
            if (bin->getOpcode() == BO_Comma) {
                mutate_lvalue_expr(bin->getRHS(), op_loc, postfix_expr, postfix_consumed,
                                   whole_slot_only, fn, state, diagnose, field_suffix, depth + 1);
                return;
            }
            if (bin->isAssignmentOp()) {
                mutate_lvalue_expr(bin->getLHS(), op_loc, postfix_expr, postfix_consumed,
                                   whole_slot_only, fn, state, diagnose, field_suffix, depth + 1);
                return;
            }
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(stripped);
            op && op->isAssignmentOp() && op->getNumArgs() >= 1) {
            mutate_lvalue_expr(op->getArg(0), op_loc, postfix_expr, postfix_consumed,
                               whole_slot_only, fn, state, diagnose, field_suffix, depth + 1);
            return;
        }
        if (const auto* un = dyn_cast<UnaryOperator>(stripped);
            un && (un->getOpcode() == UO_PreInc || un->getOpcode() == UO_PreDec)) {
            mutate_lvalue_expr(un->getSubExpr(), op_loc, postfix_expr, postfix_consumed,
                               whole_slot_only, fn, state, diagnose, field_suffix, depth + 1);
            return;
        }

        auto apply_to_slot = [&](const Slot* dst) {
            if (whole_slot_only && !state.slots_with_prefix(dst, /*strict=*/true).empty()) {
                state.erase_bool_guards_under(dst);
                state.invalidate_guards_for(dst);
                return;
            }
            if (postfix_expr && postfix_consumed) {
                const Slot* ex_root = current_slots->get_exchange_slot(postfix_expr);
                snapshot_slot_to_exchange(dst, ex_root, state);
            }
            overwrite_mutated_slot(dst, op_loc, state, diagnose);
        };

        if (const auto* mem = dyn_cast<MemberExpr>(stripped); mem && !mem->isArrow()) {
            if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
                if (const Slot* base_slot = resolve_direct_slot(mem, fn, &state)) {
                    const Slot* dst = field_suffix.empty()
                                          ? base_slot
                                          : current_slots->get_subpath(base_slot, field_suffix);
                    if (dst && !dst->is_exchange_result()) {
                        apply_to_slot(dst);
                        return;
                    }
                }
                llvm::SmallVector<FieldStep, 4> next_suffix;
                next_suffix.push_back(FieldStep{field, -1});
                next_suffix.append(field_suffix.begin(), field_suffix.end());
                mutate_lvalue_expr(mem->getBase(), op_loc, postfix_expr, postfix_consumed,
                                   whole_slot_only, fn, state, diagnose, next_suffix, depth + 1);
                return;
            }
        }

        if (const Slot* base_slot = resolve_result_slot(lval, fn, &state, true);
            base_slot && !base_slot->is_exchange_result()) {
            const Slot* dst = field_suffix.empty()
                                  ? base_slot
                                  : (is_trackable_aggregate_type(base_slot->type)
                                         ? current_slots->get_subpath(base_slot, field_suffix)
                                         : nullptr);
            if (dst && !dst->is_exchange_result()) {
                apply_to_slot(dst);
                return;
            }
        }

        invalidate_bool_guards_in_lvalue(lval, fn, state, /*mark_aliased=*/false,
                                         /*also_invalidate_targets=*/true);
    }

    void invalidate_bool_guards_in_lvalue(const Expr* expr,
                                          const FunctionDecl* fn,
                                          CfgState& state,
                                          bool mark_aliased = false,
                                          bool also_invalidate_targets = false,
                                          unsigned depth = 0) const {
        if (!expr || depth > 16) return;
        expr = strip_wrappers(expr);
        if (!expr) return;
        if (const Slot* slot = resolve_result_slot(expr, fn, &state, true);
            slot && !slot->is_exchange_result()) {
            if (mark_aliased) {
                state.mark_bool_slot_aliased(slot);
            } else {
                state.erase_bool_guards_under(slot);
            }
            if (also_invalidate_targets) {
                state.invalidate_guards_for(slot);
            }
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType() && !is_boolean_converting_cast(cast_expr)) {
                invalidate_bool_guards_in_lvalue(cast_expr->getSubExpr(), fn, state, mark_aliased,
                                                 also_invalidate_targets, depth + 1);
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                invalidate_bool_guards_in_lvalue(bin->getRHS(), fn, state, mark_aliased,
                                                 also_invalidate_targets, depth + 1);
            } else if (bin->isAssignmentOp()) {
                invalidate_bool_guards_in_lvalue(bin->getLHS(), fn, state, mark_aliased,
                                                 also_invalidate_targets, depth + 1);
            }
            return;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->isAssignmentOp() && op->getNumArgs() >= 1) {
            invalidate_bool_guards_in_lvalue(op->getArg(0), fn, state, mark_aliased,
                                             also_invalidate_targets, depth + 1);
            return;
        }
        if (const auto* un = dyn_cast<UnaryOperator>(expr);
            un && (un->getOpcode() == UO_PreInc || un->getOpcode() == UO_PreDec)) {
            invalidate_bool_guards_in_lvalue(un->getSubExpr(), fn, state, mark_aliased,
                                             also_invalidate_targets, depth + 1);
            return;
        }
        if (const Expr* sel = resolve_const_conditional_branch(expr, context)) {
            invalidate_bool_guards_in_lvalue(sel, fn, state, mark_aliased, also_invalidate_targets,
                                             depth + 1);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            invalidate_bool_guards_in_lvalue(cond->getTrueExpr(), fn, state, mark_aliased,
                                             also_invalidate_targets, depth + 1);
            invalidate_bool_guards_in_lvalue(cond->getFalseExpr(), fn, state, mark_aliased,
                                             also_invalidate_targets, depth + 1);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            invalidate_bool_guards_in_lvalue(bcond->getCommon(), fn, state, mark_aliased,
                                             also_invalidate_targets, depth + 1);
            invalidate_bool_guards_in_lvalue(bcond->getFalseExpr(), fn, state, mark_aliased,
                                             also_invalidate_targets, depth + 1);
            return;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
            if (isa<FieldDecl>(mem->getMemberDecl())) {
                invalidate_bool_guards_in_lvalue(mem->getBase(), fn, state, mark_aliased,
                                                 also_invalidate_targets, depth + 1);
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const LambdaCaptureSummary* sum = find_lambda_call_summary(call)) {
                for (const Slot* s : sum->ref_returned_slots) {
                    if (mark_aliased) {
                        state.mark_bool_slot_aliased(s);
                    } else {
                        state.erase_bool_guards_under(s);
                    }
                    if (also_invalidate_targets) {
                        state.invalidate_guards_for(s);
                    }
                }
            }
            return;
        }
    }

    void invalidate_non_const_ref_agg_fields(const AggregateInitInfo& agg,
                                             const FunctionDecl* fn,
                                             CfgState& state) const {
        const RecordDecl* rd = !agg.type.isNull() ? agg.type->getAsRecordDecl() : nullptr;
        if (!rd) return;
        if (rd->isUnion()) {
            if (const FieldDecl* ufield = resolve_union_init_field(rd, agg);
                ufield && !agg.inits.empty() && ufield->getType()->isReferenceType() &&
                !ufield->getType().getNonReferenceType().isConstQualified()) {
                invalidate_bool_guards_in_lvalue(agg.inits[0], fn, state, /*mark_aliased=*/true);
            }
            return;
        }
        unsigned num_bases = 0;
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            num_bases = cxx->getNumBases();
        }
        unsigned idx = num_bases;
        for (const FieldDecl* field : rd->fields()) {
            if (field->isUnnamedBitField()) continue;
            if (idx >= agg.inits.size()) break;
            if (field->getType()->isReferenceType() &&
                !field->getType().getNonReferenceType().isConstQualified()) {
                invalidate_bool_guards_in_lvalue(agg.inits[idx], fn, state, /*mark_aliased=*/true);
            }
            ++idx;
        }
    }

    void assign_to_slot(const Slot* dst,
                        const Expr* rhs,
                        SourceLocation assign_loc,
                        const FunctionDecl* fn,
                        CfgState& state,
                        bool diagnose,
                        bool is_init) {
        if (!dst) return;

        // Check boolean guard assignment: `bool ok = (fd >= 0);` or `bool ok = try_acquire(&h);`
        if (!dst->type.isNull() && dst->type->isBooleanType() && rhs) {
            GuardInfo gi;
            if (is_bool_guard_trackable_slot(dst, fn) && !state.is_bool_slot_aliased(dst) &&
                extract_guard(rhs, fn, state, gi) && !gi.empty() && !gi.has_target(dst)) {
                state.bool_guards[dst] = std::move(gi);
            } else {
                state.bool_guards.erase(dst);
            }
        }

        // Handle non-RAII aggregate/struct initialization or assignment via per-field sub-slots.
        if (rhs && is_trackable_aggregate_type(dst->type)) {
            llvm::SmallVector<FieldStep, 4> prefix;
            llvm::SmallVector<SubSlotRhs, 4> new_subs;
            if (collect_aggregate_rhs(rhs, fn, state, prefix, new_subs)) {
                if (resolve_result_slot(rhs, fn, &state) != dst) {
                    state.erase_bool_guards_under(dst);
                }
                // Ensure the root slot exists for lifetime/exit bookkeeping if initializing.
                if (is_init && dst->is_root()) {
                    state.vars.try_emplace(dst, ResourceValue::unowned());
                }
                // Filter out any sub-slot entries whose destination field (including bit-field
                // width) cannot losslessly represent the source handle's value range.
                llvm::SmallVector<SubSlotRhs, 4> preserved_subs;
                preserved_subs.reserve(new_subs.size());
                for (SubSlotRhs& sub : new_subs) {
                    const Slot* ts = current_slots->get_subpath(dst, sub.suffix, sub.type);
                    if (ts && sub.info.has_resource) {
                        const FieldDecl* src_field = nullptr;
                        QualType src_ty;
                        if (!sub.info.value.origin_type_mixed &&
                            !sub.info.value.origin_type.isNull()) {
                            src_ty = sub.info.value.origin_type;
                        } else if (sub.info.source_slot) {
                            src_ty = sub.info.source_slot->type.getNonReferenceType();
                            src_field = sub.info.source_slot->terminal_field();
                        } else if (!sub.info.sibling_source_suffix.empty()) {
                            if (const Slot* sib =
                                    current_slots->get_subpath(dst, sub.info.sibling_source_suffix)) {
                                auto it = state.vars.find(sib);
                                if (it != state.vars.end() && !it->second.origin_type_mixed &&
                                    !it->second.origin_type.isNull()) {
                                    src_ty = it->second.origin_type;
                                } else {
                                    src_ty = sib->type.getNonReferenceType();
                                    src_field = sib->terminal_field();
                                }
                            }
                        } else {
                            src_ty = sub.type.getNonReferenceType();
                        }
                        if (!src_ty.isNull() &&
                            !is_guard_preserving_target_write(ts->type, ts->terminal_field(),
                                                              src_ty, src_field, context)) {
                            continue;
                        }
                    }
                    preserved_subs.push_back(std::move(sub));
                }
                new_subs = std::move(preserved_subs);

                // Check if any field reads from a DIFFERENT existing sub-slot of `dst`
                // (e.g., `p = Pair{p.b, p.a};` or `p = Pair{p.b, -1};`) or carries conditional
                // open-alias dependencies referencing an existing sub-slot of `dst`.
                bool has_cross_self_read = false;
                llvm::SmallVector<const Slot*, 4> target_slots;
                target_slots.reserve(new_subs.size());
                llvm::SmallPtrSet<const Slot*, 4> target_set;
                for (const SubSlotRhs& sub : new_subs) {
                    const Slot* ts = current_slots->get_subpath(dst, sub.suffix, sub.type);
                    target_slots.push_back(ts);
                    target_set.insert(ts);
                    if (sub.info.source_slot && sub.info.source_slot->has_prefix(dst) &&
                        sub.info.source_slot != ts) {
                        has_cross_self_read = true;
                    }
                    for (const Slot* dep : sub.info.open_alias_deps) {
                        if (dep && dep->has_prefix(dst)) {
                            has_cross_self_read = true;
                            break;
                        }
                    }
                }

                // Clear any whole-struct ownership on `dst` itself before setting sub-slots.
                if (!is_init && state.get_slot(dst).may_be_open()) {
                    if (!state.transfer_open_to_surviving_alias(dst) && diagnose) {
                        emit_slot(assign_loc, DiagKind::Overwrite, kDiagOverwrite, dst);
                    }
                    state.invalidate_adoptions_for(dst);
                    state.invalidate_pending_rebinds_for(dst);
                    state.break_aliases_for(dst);
                    state.invalidate_guards_for(dst);
                    state.vars[dst] = ResourceValue::unowned();
                }

                if (!has_cross_self_read) {
                    drop_old_sub_slots(dst, assign_loc, state, diagnose, is_init, &target_set);
                    for (size_t i = 0; i < new_subs.size(); ++i) {
                        const SubSlotRhs& sub = new_subs[i];
                        RhsInfo info = sub.info;
                        if (!info.sibling_source_suffix.empty()) {
                            const Slot* sib_slot =
                                current_slots->get_subpath(dst, info.sibling_source_suffix);
                            if (sib_slot && state.vars.count(sib_slot)) {
                                info.source_slot = sib_slot;
                                info.value = state.get_slot(sib_slot);
                                info.has_resource = true;
                            }
                        }
                        if (!info.source_slot && info.value.may_be_open() &&
                            !info.sibling_open_deps.empty()) {
                            for (const auto& dep_suf : info.sibling_open_deps) {
                                const Slot* dep_slot = current_slots->get_subpath(dst, dep_suf);
                                if (dep_slot && state.vars.count(dep_slot)) {
                                    info.open_alias_deps.push_back(state.alias_root(dep_slot));
                                }
                            }
                        }
                        assign_single_slot_info(target_slots[i], info, assign_loc,
                                                sub.expr_loc.isValid() ? sub.expr_loc : assign_loc,
                                                state, diagnose, is_init);
                    }
                } else {
                    // Snapshot alias-group ownership, surviving external aliases, conditional
                    // open-alias dependencies, and adoptions before mutating `dst`'s sub-slots.
                    struct GroupSnapshot {
                        const Slot* ext_alias = nullptr;
                        bool ext_has_open = false;
                        bool internal_has_open = false;
                        bool has_internal_open_deps = false;
                        std::string internal_open_kind;
                        llvm::SmallVector<const Slot*, 2> internal_open_deps;
                        const Slot* installed_target = nullptr;
                        const Slot* open_owner_target = nullptr;
                        bool open_assigned = false;
                    };
                    struct Snapshot {
                        const Slot* target = nullptr;
                        RhsInfo info;
                        SourceLocation uac_loc;
                        const Slot* orig_root = nullptr;
                        bool has_adopted = false;
                        AdoptedInfo adopted;
                        const Slot* adopted_src_root = nullptr;
                        llvm::SmallVector<const Slot*, 2> pre_open_deps;
                    };

                    auto pick_ext_alias = [&](const Slot* root) -> const Slot* {
                        const Slot* best = nullptr;
                        for (const Slot* m : state.alias_group(root)) {
                            if (m->has_prefix(dst) || !state.vars.count(m)) continue;
                            if (!best) {
                                best = m;
                                continue;
                            }
                            const bool m_param = m->has_param_root();
                            const bool b_param = best->has_param_root();
                            if (m_param != b_param) {
                                if (!m_param) best = m;
                            } else if (CfgState::slot_less(m, best)) {
                                best = m;
                            }
                        }
                        return best;
                    };

                    llvm::DenseMap<const Slot*, const Slot*> pre_root_ext_member;
                    auto record_pre_root = [&](const Slot* s) -> const Slot* {
                        if (!s) return nullptr;
                        const Slot* r = state.alias_root(s);
                        if (!pre_root_ext_member.count(r)) {
                            pre_root_ext_member[r] = pick_ext_alias(r);
                        }
                        return r;
                    };

                    llvm::DenseMap<const Slot*, GroupSnapshot> group_snaps;
                    llvm::SmallVector<Snapshot, 4> snaps;
                    snaps.reserve(new_subs.size());
                    for (size_t i = 0; i < new_subs.size(); ++i) {
                        const SubSlotRhs& sub = new_subs[i];
                        Snapshot sn;
                        sn.target = target_slots[i];
                        sn.info = sub.info;
                        sn.uac_loc = sub.expr_loc.isValid() ? sub.expr_loc : assign_loc;
                        if (sub.info.source_slot) {
                            if (sub.info.source_slot->has_param_root()) {
                                state.vars.try_emplace(sub.info.source_slot,
                                                       ResourceValue::unowned());
                            }
                            if (!sub.info.from_rebind_call && !sub.info.from_sibling_init &&
                                sub.info.value.may_be_closed()) {
                                check_use_after_close(sub.info.source_slot, sn.uac_loc, state,
                                                      diagnose);
                            }
                            const Slot* root = record_pre_root(sub.info.source_slot);
                            sn.orig_root = root;
                            auto [gs_it, inserted] = group_snaps.try_emplace(root);
                            if (inserted) {
                                GroupSnapshot& gs = gs_it->second;
                                gs.ext_alias = pre_root_ext_member[root];
                                bool saw_internal_open = false;
                                bool all_internal_open_have_deps = true;
                                for (const Slot* m : state.alias_group(root)) {
                                    auto mv_it = state.vars.find(m);
                                    if (mv_it == state.vars.end()) continue;
                                    if (!m->has_prefix(dst)) {
                                        if (mv_it->second.may_be_open()) gs.ext_has_open = true;
                                    } else if (m != dst && mv_it->second.may_be_open()) {
                                        gs.internal_has_open = true;
                                        saw_internal_open = true;
                                        if (!mv_it->second.kind.empty() &&
                                            gs.internal_open_kind != kMixedKind) {
                                            if (gs.internal_open_kind.empty()) {
                                                gs.internal_open_kind = mv_it->second.kind;
                                            } else if (gs.internal_open_kind != mv_it->second.kind) {
                                                gs.internal_open_kind = kMixedKind.str();
                                            }
                                        }
                                        auto dep_it = state.open_alias_deps.find(m);
                                        if (dep_it != state.open_alias_deps.end() &&
                                            !dep_it->second.empty()) {
                                            for (const Slot* d : dep_it->second) {
                                                gs.internal_open_deps.push_back(record_pre_root(d));
                                            }
                                        } else {
                                            all_internal_open_have_deps = false;
                                        }
                                    }
                                }
                                if (saw_internal_open && all_internal_open_have_deps &&
                                    !gs.internal_open_deps.empty()) {
                                    gs.has_internal_open_deps = true;
                                } else {
                                    gs.internal_open_deps.clear();
                                }
                                gs.open_assigned = gs.ext_has_open;
                            }
                            if (auto ad_it = state.adopted_from.find(sub.info.source_slot);
                                ad_it != state.adopted_from.end()) {
                                sn.has_adopted = true;
                                sn.adopted = ad_it->second;
                                if (sn.adopted.src_fd && sn.adopted.src_fd->has_prefix(dst)) {
                                    sn.adopted_src_root = record_pre_root(sn.adopted.src_fd);
                                }
                            }
                        } else if (sub.info.value.may_be_open() &&
                                   !sub.info.open_alias_deps.empty()) {
                            for (const Slot* d : sub.info.open_alias_deps) {
                                sn.pre_open_deps.push_back(record_pre_root(d));
                            }
                        }
                        if (!sn.has_adopted && sub.info.adopted_slot &&
                            sub.info.adopted_slot->has_prefix(dst)) {
                            sn.adopted_src_root = record_pre_root(sub.info.adopted_slot);
                        }
                        snaps.push_back(std::move(sn));
                    }

                    // Preserve pre-mutation alias roots for all old sub-slots of `dst` and any
                    // external `open_alias_deps` referencing them before clearing mutates aliases.
                    const auto old_subs = state.slots_with_prefix(dst, /*strict=*/true);
                    llvm::DenseMap<const Slot*, const Slot*> old_sub_roots;
                    for (const Slot* old_sub : old_subs) {
                        old_sub_roots[old_sub] = state.alias_root(old_sub);
                    }
                    struct SavedExtDep {
                        const Slot* holder = nullptr;
                        llvm::SmallVector<const Slot*, 2> dep_roots;
                    };
                    llvm::SmallVector<SavedExtDep, 4> saved_ext_deps;
                    if (!state.open_alias_deps.empty()) {
                        for (const auto& [holder, deps] : state.open_alias_deps) {
                            if (holder->has_prefix(dst)) continue;
                            bool touches_dst = false;
                            for (const Slot* d : deps) {
                                if (d && (d->has_prefix(dst) ||
                                          state.alias_root(d)->has_prefix(dst))) {
                                    touches_dst = true;
                                    break;
                                }
                            }
                            if (!touches_dst) continue;
                            SavedExtDep entry;
                            entry.holder = holder;
                            for (const Slot* d : deps) {
                                entry.dep_roots.push_back(record_pre_root(d));
                            }
                            saved_ext_deps.push_back(std::move(entry));
                        }
                    }

                    // Warn overwrite only for old sub-slots whose pre-mutation alias group is NOT
                    // preserved by any new source.
                    for (const Slot* old_sub : old_subs) {
                        const bool preserved = group_snaps.count(old_sub_roots[old_sub]) != 0;
                        if (!is_init && !preserved) {
                            if (!state.transfer_open_to_surviving_alias(old_sub)) {
                                if (state.get_slot(old_sub).may_be_open() && diagnose) {
                                    emit_slot(assign_loc, DiagKind::Overwrite, kDiagOverwrite,
                                              old_sub);
                                }
                            }
                        }
                        state.invalidate_adoptions_for(old_sub);
                        state.invalidate_pending_rebinds_for(old_sub);
                        state.break_aliases_for(old_sub);
                        state.invalidate_guards_for(old_sub);
                        state.vars.erase(old_sub);
                    }

                    // Install snapshotted values into their new target sub-slots, ensuring every
                    // preserved alias group retains exactly one BitOpen owner.
                    for (const Snapshot& sn : snaps) {
                        ResourceValue rv = sn.info.value;
                        if (sn.orig_root) {
                            GroupSnapshot& gs = group_snaps[sn.orig_root];
                            if (!gs.open_assigned && gs.internal_has_open) {
                                rv.bits =
                                    static_cast<uint8_t>(rv.bits | ResourceValue::BitOpen);
                                if (!gs.internal_open_kind.empty() && rv.kind != kMixedKind) {
                                    if (rv.kind.empty()) {
                                        rv.kind = gs.internal_open_kind;
                                    } else if (rv.kind != gs.internal_open_kind) {
                                        rv.kind = kMixedKind.str();
                                    }
                                }
                                gs.open_assigned = true;
                                gs.open_owner_target = sn.target;
                            } else if (gs.open_assigned && rv.may_be_open()) {
                                rv.bits = static_cast<uint8_t>(
                                    (rv.bits & ~ResourceValue::BitOpen) |
                                    ResourceValue::BitEscaped);
                            }
                            if (gs.ext_has_open && gs.internal_has_open &&
                                !gs.has_internal_open_deps && gs.ext_alias) {
                                for (const Slot* m : state.alias_group(gs.ext_alias)) {
                                    if (state.get_slot(m).may_be_open()) {
                                        state.open_alias_deps.erase(m);
                                    }
                                }
                            }
                            state.vars[sn.target] = std::move(rv);
                            if (gs.installed_target) {
                                state.add_alias(sn.target, gs.installed_target);
                            } else {
                                gs.installed_target = sn.target;
                                if (gs.ext_alias && state.vars.count(gs.ext_alias)) {
                                    state.add_alias(sn.target, gs.ext_alias);
                                }
                            }
                        } else if (!sn.info.sibling_source_suffix.empty()) {
                            const Slot* sib_slot =
                                current_slots->get_subpath(dst, sn.info.sibling_source_suffix);
                            if (sib_slot && state.vars.count(sib_slot)) {
                                bool group_has_open = false;
                                for (const Slot* m : state.alias_group(sib_slot)) {
                                    if (state.get_slot(m).may_be_open()) {
                                        group_has_open = true;
                                        break;
                                    }
                                }
                                if (group_has_open && rv.may_be_open()) {
                                    rv.bits = static_cast<uint8_t>(
                                        (rv.bits & ~ResourceValue::BitOpen) |
                                        ResourceValue::BitEscaped);
                                }
                                state.vars[sn.target] = std::move(rv);
                                state.add_alias(sn.target, sib_slot);
                            } else {
                                state.vars[sn.target] = std::move(rv);
                            }
                        } else {
                            state.vars[sn.target] = std::move(rv);
                        }
                    }

                    auto remap_pre_root = [&](const Slot* pre_r) -> const Slot* {
                        if (!pre_r) return nullptr;
                        if (auto it = group_snaps.find(pre_r); it != group_snaps.end()) {
                            if (it->second.installed_target) {
                                return state.alias_root(it->second.installed_target);
                            }
                            if (it->second.ext_alias && state.vars.count(it->second.ext_alias)) {
                                return state.alias_root(it->second.ext_alias);
                            }
                        }
                        if (auto it = pre_root_ext_member.find(pre_r);
                            it != pre_root_ext_member.end() && it->second &&
                            state.vars.count(it->second)) {
                            return state.alias_root(it->second);
                        }
                        if (!pre_r->has_prefix(dst) && state.vars.count(pre_r)) {
                            return state.alias_root(pre_r);
                        }
                        return nullptr;
                    };

                    auto install_remapped_deps =
                        [&](const Slot* holder, llvm::ArrayRef<const Slot*> pre_roots) {
                            if (!holder || !state.get_slot(holder).may_be_open()) return;
                            llvm::SmallVector<const Slot*, 2> remapped;
                            for (const Slot* pre_r : pre_roots) {
                                const Slot* mapped = remap_pre_root(pre_r);
                                if (!mapped) {
                                    state.open_alias_deps.erase(holder);
                                    return;
                                }
                                if (mapped != holder && !state.are_aliased(mapped, holder)) {
                                    remapped.push_back(mapped);
                                }
                            }
                            CfgState::normalize_dep_list(holder, remapped);
                            if (!remapped.empty()) {
                                state.open_alias_deps[holder] = std::move(remapped);
                            } else {
                                state.open_alias_deps.erase(holder);
                            }
                        };

                    // Re-install adoptions and conditional open-alias dependencies using the
                    // post-assignment slot representatives.
                    for (const Snapshot& sn : snaps) {
                        if (sn.has_adopted) {
                            AdoptedInfo ad = sn.adopted;
                            if (sn.adopted_src_root) {
                                ad.src_fd = remap_pre_root(sn.adopted_src_root);
                                if (!ad.src_fd && !ad.src_closed) continue;
                            }
                            state.adopted_from[sn.target] = ad;
                        } else if (sn.info.adopted_slot) {
                            const Slot* src_fd = sn.adopted_src_root
                                                     ? remap_pre_root(sn.adopted_src_root)
                                                     : sn.info.adopted_slot;
                            if (src_fd) {
                                state.adopted_from[sn.target] = AdoptedInfo{src_fd, false, false};
                            }
                        }
                        if (!sn.orig_root && sn.info.value.may_be_open() &&
                            (!sn.pre_open_deps.empty() || !sn.info.sibling_open_deps.empty())) {
                            llvm::SmallVector<const Slot*, 2> combined_deps;
                            bool all_mapped = true;
                            for (const Slot* pre_r : sn.pre_open_deps) {
                                const Slot* mapped = remap_pre_root(pre_r);
                                if (!mapped) {
                                    all_mapped = false;
                                    break;
                                }
                                if (mapped != sn.target && !state.are_aliased(mapped, sn.target)) {
                                    combined_deps.push_back(mapped);
                                }
                            }
                            if (all_mapped) {
                                for (const auto& dep_suf : sn.info.sibling_open_deps) {
                                    const Slot* dep_slot = current_slots->get_subpath(dst, dep_suf);
                                    if (!dep_slot || !state.vars.count(dep_slot)) {
                                        all_mapped = false;
                                        break;
                                    }
                                    const Slot* mapped = state.alias_root(dep_slot);
                                    if (mapped != sn.target &&
                                        !state.are_aliased(mapped, sn.target)) {
                                        combined_deps.push_back(mapped);
                                    }
                                }
                            }
                            if (all_mapped) {
                                CfgState::normalize_dep_list(sn.target, combined_deps);
                                if (!combined_deps.empty()) {
                                    state.open_alias_deps[sn.target] = std::move(combined_deps);
                                } else {
                                    state.open_alias_deps.erase(sn.target);
                                }
                            } else {
                                state.open_alias_deps.erase(sn.target);
                            }
                        }
                    }
                    for (const auto& [_, gs] : group_snaps) {
                        if (gs.has_internal_open_deps && gs.open_owner_target) {
                            install_remapped_deps(gs.open_owner_target, gs.internal_open_deps);
                        }
                    }
                    for (const SavedExtDep& entry : saved_ext_deps) {
                        install_remapped_deps(entry.holder, entry.dep_roots);
                    }
                }
                apply_ctor_param_resets(rhs, dst, fn, state);
                retire_consumed_exchange_slots(rhs, fn, state);
                retire_consumed_init_obj_slots(rhs, fn, state);
                return;
            }
        }

        RhsInfo info = compute_rhs(rhs, fn, state);
        bool narrowed_scalar = false;
        if (rhs && !dst->type.isNull()) {
            const QualType dst_ty = dst->type.getNonReferenceType();
            const FieldDecl* dst_field = dst->terminal_field();
            if (dst_ty->isArithmeticType() || dst_ty->isPointerType() ||
                (dst_field && dst_field->isBitField())) {
                if (info.has_resource) {
                    const FieldDecl* src_field = nullptr;
                    const QualType src_ty =
                        get_rhs_effective_src_type(info, rhs, src_field, fn, state);
                    if (!is_guard_preserving_target_write(dst_ty, dst_field, src_ty, src_field,
                                                          context)) {
                        if (info.source_slot && !info.from_rebind_call && !info.from_sibling_init &&
                            info.value.may_be_closed()) {
                            check_use_after_close(info.source_slot, assign_loc, state, diagnose);
                        }
                        info = {};
                        narrowed_scalar = true;
                    }
                } else if (!unwrap_identity_preserving_casts(rhs, context,
                                                             /*unwrap_explicit=*/true, fn,
                                                             current_slots, &state,
                                                             current_dmi_this_slot)) {
                    narrowed_scalar = true;
                }
            }
        }
        // If overwriting an aggregate with a non-aggregate value (e.g., an empty aggregate
        // variable or a fresh whole-struct resource), drop any stale strict sub-slots.
        if (info.source_slot != dst &&
            !(info.source_slot && state.are_aliased(dst, info.source_slot))) {
            drop_old_sub_slots(dst, assign_loc, state, diagnose, is_init);
        }
        assign_single_slot_info(dst, info, assign_loc, assign_loc, state, diagnose, is_init);
        if (!narrowed_scalar) {
            retire_consumed_exchange_slots(rhs, fn, state);
        }
        retire_consumed_init_obj_slots(rhs, fn, state);
    }

    // Apply unconditional source-field resets performed by non-RAII move constructors
    // (e.g., `H(H&& other) : fd(other.fd) { other.fd = -1; }` or `std::exchange(other.fd, -1)`)
    // after `dst`'s sub-slots have been initialized, transferring ownership to surviving aliases.
    void apply_ctor_param_resets(const Expr* expr,
                                 const Slot* dst,
                                 const FunctionDecl* fn,
                                 CfgState& state,
                                 unsigned depth = 0) const {
        if (!expr || depth > 8) return;
        expr = strip_wrappers(expr);
        if (!expr) return;
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(expr)) {
            apply_ctor_param_resets(die->getExpr(), dst, fn, state, depth + 1);
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType() && !is_boolean_converting_cast(cast_expr)) {
                apply_ctor_param_resets(cast_expr->getSubExpr(), dst, fn, state, depth + 1);
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                apply_ctor_param_resets(bin->getRHS(), dst, fn, state, depth + 1);
            }
            return;
        }
        AggregateInitInfo agg;
        if (get_aggregate_init_info(expr, agg)) {
            for (const Expr* elem : agg.inits) {
                apply_ctor_param_resets(elem, dst, fn, state, depth + 1);
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            for (const Expr* arg : ctor->arguments()) {
                apply_ctor_param_resets(arg, dst, fn, state, depth + 1);
            }
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (!decl || is_raii_class(decl->getParent()) ||
                is_fieldwise_identity_copy_or_move_ctor(decl)) {
                return;
            }
            const CtorParamSummary& summary = summarize_ctor_params(decl, ctor_param_cache);
            for (const CtorParamReset& rp : summary.reset_param_paths) {
                if (rp.param_idx >= ctor->getNumArgs()) continue;
                const Slot* arg_slot = resolve_result_slot(ctor->getArg(rp.param_idx), fn, &state);
                if (!arg_slot) continue;
                const Slot* reset_slot =
                    rp.src_path.empty() ? arg_slot
                                        : current_slots->get_subpath(arg_slot, rp.src_path);
                if (!reset_slot || (dst && reset_slot->has_prefix(dst))) continue;
                auto targets = state.slots_with_prefix(reset_slot);
                if (targets.empty()) targets.push_back(reset_slot);
                for (const Slot* t : targets) {
                    if (dst && t->has_prefix(dst)) continue;
                    // Only reset `t` when ownership is not lost (either `t` is not Open or
                    // transfers to a surviving alias such as `dst`'s newly initialized field).
                    if (state.get_slot(t).may_be_open() &&
                        !state.transfer_open_to_surviving_alias(t)) {
                        continue;
                    }
                    state.invalidate_adoptions_for(t);
                    state.invalidate_pending_rebinds_for(t);
                    state.break_aliases_for(t);
                    state.invalidate_guards_for(t);
                    state.erase_bool_guards_under(t);
                    state.vars[t] = ResourceValue::unowned();
                }
            }
        }
    }

    // Evaluate side effects inside an argument passed to a releaser / escape / wrapper /
    // rebind consumer without prematurely reporting use-after-close on the final handle
    // expression itself (the consumer checks double-close / UAC directly).
    void eval_release_arg(const Expr* arg,
                          const FunctionDecl* fn,
                          CfgState& state,
                          bool diagnose,
                          const llvm::DenseSet<const Stmt*>& cfg_stmts,
                          const llvm::DenseSet<const Stmt*>& unevaluated,
                          const llvm::DenseSet<const CallExpr*>& consumed_calls) {
        arg = strip_wrappers(arg);
        if (!arg || unevaluated.count(arg) || cfg_stmts.count(arg)) return;
        if (resolve_direct_slot(arg, fn)) return;
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(arg)) {
            if (cast_expr->getType()->isVoidType()) {
                eval_stmt(cast_expr->getSubExpr(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, true);
                return;
            }
            if (!is_boolean_converting_cast(cast_expr)) {
                eval_release_arg(cast_expr->getSubExpr(), fn, state, diagnose, cfg_stmts,
                                 unevaluated, consumed_calls);
                return;
            }
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(arg); bin && bin->getOpcode() == BO_Comma) {
            eval_stmt(bin->getLHS(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false);
            eval_release_arg(bin->getRHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                             consumed_calls);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(arg)) {
            bool cond_val = false;
            if (eval_const_bool_cond(cond->getCond(), context, cond_val)) {
                eval_stmt(cond->getCond(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, true);
                eval_release_arg(cond_val ? cond->getTrueExpr() : cond->getFalseExpr(), fn, state,
                                 diagnose, cfg_stmts, unevaluated, consumed_calls);
                return;
            }
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(arg)) {
            bool cond_val = false;
            if (eval_const_bool_cond(bcond->getCommon(), context, cond_val)) {
                if (cond_val) {
                    eval_release_arg(bcond->getCommon(), fn, state, diagnose, cfg_stmts,
                                     unevaluated, consumed_calls);
                } else {
                    eval_stmt(bcond->getCommon(), fn, state, diagnose, cfg_stmts, unevaluated,
                              consumed_calls, false, true);
                    eval_release_arg(bcond->getFalseExpr(), fn, state, diagnose, cfg_stmts,
                                     unevaluated, consumed_calls);
                }
                return;
            }
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(arg)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent()) && ctor->getNumArgs() == 1 &&
                is_fieldwise_identity_copy_or_move_ctor(decl)) {
                eval_release_arg(ctor->getArg(0), fn, state, diagnose, cfg_stmts, unevaluated,
                                 consumed_calls);
                return;
            }
        }
        if (const auto* mem = dyn_cast<MemberExpr>(arg); mem && !mem->isArrow()) {
            eval_release_arg(mem->getBase(), fn, state, diagnose, cfg_stmts, unevaluated,
                             consumed_calls);
            return;
        }
        eval_stmt(arg, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
    }

    void eval_inline_expr(const Expr* inner,
                          const Expr* loc_expr,
                          SourceLocation override_loc,
                          const Slot* dmi_this_slot,
                          bool result_consumed,
                          const FunctionDecl* fn,
                          CfgState& state,
                          bool diagnose,
                          bool in_comparison,
                          const FieldDecl* dst_field = nullptr) {
        if (!inner || active_inline_exprs.size() >= 8) return;
        if (!active_inline_exprs.insert(inner).second) return;
        struct ActiveGuard {
            llvm::SmallPtrSetImpl<const Expr*>& set;
            const Expr* expr;
            ~ActiveGuard() { set.erase(expr); }
        } active_guard{active_inline_exprs, inner};

        llvm::DenseSet<const Stmt*> local_unevaluated;
        UnevaluatedStmtCollector(local_unevaluated).TraverseStmt(const_cast<Expr*>(inner));

        llvm::DenseSet<const CallExpr*> local_consumed_calls;
        llvm::DenseSet<const Stmt*> local_consumed_inits;
        llvm::DenseMap<const CXXConstructExpr*, llvm::SmallVector<const FieldDecl*, 2>>
            local_consumed_ctor_fields;
        llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>>
            local_consumed_agg_fields;
        llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo> local_dmi_parents;
        llvm::DenseSet<const Stmt*> local_release_arg_commas;
        ConsumedAcquirerCollector local_collector(
            context, fn, *current_slots, ctor_param_cache, local_consumed_calls,
            local_consumed_inits, local_consumed_ctor_fields, local_consumed_agg_fields,
            local_dmi_parents, local_release_arg_commas, local_unevaluated);
        local_collector.TraverseStmt(const_cast<Expr*>(inner));
        if (result_consumed) {
            if (dst_field) {
                local_collector.mark_consumed_expr_for_field(inner, dst_field);
            } else {
                local_collector.mark_consumed_expr(inner);
            }
        }
        llvm::DenseSet<const CallExpr*> local_consumed_move_wrappers;
        const bool root_move_consumed =
            !in_comparison && !(dst_field && dst_field->getType()->isReferenceType());
        ConsumedMoveWrapperCollector(context, fn, *current_slots, ctor_param_cache,
                                     local_consumed_move_wrappers, local_unevaluated)
            .collect(inner, root_move_consumed);

        const SourceLocation prev_inline_loc = current_inline_eval_loc;
        const Expr* prev_inline_expr = current_inline_eval_expr;
        const bool prev_in_inline = in_inline_eval;
        const Slot* prev_dmi_this = current_dmi_this_slot;
        const llvm::DenseSet<const Stmt*>* prev_escaped = current_escaped_cond_exprs;
        const llvm::DenseSet<const Stmt*>* prev_rel_commas = current_release_arg_commas;
        const llvm::DenseSet<const Stmt*>* prev_consumed_inits = current_consumed_inits;
        const llvm::DenseSet<const CallExpr*>* prev_consumed_move_wrappers =
            current_consumed_move_wrappers;
        const llvm::DenseMap<const CXXConstructExpr*, llvm::SmallVector<const FieldDecl*, 2>>*
            prev_consumed_ctor_fields = current_consumed_ctor_fields;
        const llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>>*
            prev_consumed_agg_fields = current_consumed_agg_fields;
        const llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo>* prev_dmi_parents =
            current_dmi_parents;
        struct ScopeRestore {
            ResourceLeakGateVisitor& self;
            SourceLocation prev_inline_loc;
            const Expr* prev_inline_expr;
            bool prev_in_inline;
            const Slot* prev_dmi_this;
            const llvm::DenseSet<const Stmt*>* prev_escaped;
            const llvm::DenseSet<const Stmt*>* prev_rel_commas;
            const llvm::DenseSet<const Stmt*>* prev_consumed_inits;
            const llvm::DenseSet<const CallExpr*>* prev_consumed_move_wrappers;
            const llvm::DenseMap<const CXXConstructExpr*, llvm::SmallVector<const FieldDecl*, 2>>*
                prev_consumed_ctor_fields;
            const llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>>*
                prev_consumed_agg_fields;
            const llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo>* prev_dmi_parents;
            ~ScopeRestore() {
                self.current_inline_eval_loc = prev_inline_loc;
                self.current_inline_eval_expr = prev_inline_expr;
                self.in_inline_eval = prev_in_inline;
                self.current_dmi_this_slot = prev_dmi_this;
                self.current_escaped_cond_exprs = prev_escaped;
                self.current_release_arg_commas = prev_rel_commas;
                self.current_consumed_inits = prev_consumed_inits;
                self.current_consumed_move_wrappers = prev_consumed_move_wrappers;
                self.current_consumed_ctor_fields = prev_consumed_ctor_fields;
                self.current_consumed_agg_fields = prev_consumed_agg_fields;
                self.current_dmi_parents = prev_dmi_parents;
            }
        } restore{*this,
                  prev_inline_loc,
                  prev_inline_expr,
                  prev_in_inline,
                  prev_dmi_this,
                  prev_escaped,
                  prev_rel_commas,
                  prev_consumed_inits,
                  prev_consumed_move_wrappers,
                  prev_consumed_ctor_fields,
                  prev_consumed_agg_fields,
                  prev_dmi_parents};

        if (!current_inline_eval_loc.isValid() && override_loc.isValid()) {
            current_inline_eval_loc = override_loc;
        }
        if (!current_inline_eval_expr && loc_expr) {
            current_inline_eval_expr = loc_expr;
        }
        in_inline_eval = true;
        current_dmi_this_slot = dmi_this_slot;
        current_escaped_cond_exprs = nullptr;
        current_release_arg_commas = &local_release_arg_commas;
        current_consumed_inits = &local_consumed_inits;
        current_consumed_move_wrappers = &local_consumed_move_wrappers;
        current_consumed_ctor_fields = &local_consumed_ctor_fields;
        current_consumed_agg_fields = &local_consumed_agg_fields;
        current_dmi_parents = &local_dmi_parents;

        const llvm::DenseSet<const Stmt*> empty_cfg_stmts;
        eval_stmt(inner, fn, state, diagnose, empty_cfg_stmts, local_unevaluated,
                  local_consumed_calls, /*is_root=*/true, in_comparison);
    }

    void eval_default_arg(const CXXDefaultArgExpr* dae,
                          const FunctionDecl* fn,
                          CfgState& state,
                          bool diagnose,
                          bool in_comparison) {
        if (!dae) return;
        const bool dae_consumed = current_consumed_inits && current_consumed_inits->count(dae);
        eval_inline_expr(dae->getExpr(), dae, default_arg_loc(dae), current_dmi_this_slot,
                         dae_consumed, fn, state, diagnose, in_comparison);
    }

    void eval_default_init(const CXXDefaultInitExpr* die,
                           const Slot* this_slot,
                           bool result_consumed,
                           const FunctionDecl* fn,
                           CfgState& state,
                           bool diagnose,
                           bool in_comparison,
                           SourceLocation override_loc = SourceLocation()) {
        if (!die) return;
        const SourceLocation loc = override_loc.isValid() ? override_loc : default_init_loc(die);
        eval_inline_expr(die->getExpr(), die, loc, this_slot, result_consumed, fn, state, diagnose,
                         in_comparison, die->getField());
    }

    bool agg_has_direct_dmi(const AggregateInitInfo& agg) const {
        for (const Expr* init : agg.inits) {
            if (isa_and_nonnull<CXXDefaultInitExpr>(strip_wrappers(init))) return true;
        }
        return false;
    }

    bool record_has_default_member_inits(
        const CXXRecordDecl* rec,
        unsigned depth = 0,
        llvm::SmallPtrSetImpl<const CXXRecordDecl*>* visited = nullptr) const {
        if (!rec || !rec->hasDefinition() || rec->isLambda() || depth > 8) return false;
        llvm::SmallPtrSet<const CXXRecordDecl*, 8> local_visited;
        auto* vrec = visited ? visited : &local_visited;
        if (!vrec->insert(rec).second) return false;
        for (const CXXConstructorDecl* c : rec->ctors()) {
            if (!c || c->isDeleted() || !c->isDefaultConstructor()) continue;
            if (!is_ctor_defaulted(c)) {
                const bool res = ctor_has_default_member_inits(c, depth + 1);
                vrec->erase(rec);
                return res;
            }
        }
        for (const CXXBaseSpecifier& base : rec->bases()) {
            if (const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl()) {
                if (record_has_default_member_inits(brec, depth + 1, vrec)) {
                    vrec->erase(rec);
                    return true;
                }
            }
        }
        for (const FieldDecl* field : rec->fields()) {
            if (!field || field->isUnnamedBitField()) continue;
            if (field->hasInClassInitializer()) {
                vrec->erase(rec);
                return true;
            }
            if (const CXXRecordDecl* frec =
                    field->getType().getNonReferenceType()->getAsCXXRecordDecl()) {
                if (record_has_default_member_inits(frec, depth + 1, vrec)) {
                    vrec->erase(rec);
                    return true;
                }
            }
        }
        vrec->erase(rec);
        return false;
    }

    bool ctor_has_default_member_inits(
        const CXXConstructorDecl* decl,
        unsigned depth = 0,
        llvm::SmallPtrSetImpl<const CXXConstructorDecl*>* visited = nullptr) const {
        if (!decl || decl->isCopyOrMoveConstructor() || !ctor_has_trivial_empty_body(decl) ||
            depth > 8) {
            return false;
        }
        llvm::SmallPtrSet<const CXXConstructorDecl*, 8> local_visited;
        auto* vctors = visited ? visited : &local_visited;
        if (!vctors->insert(decl).second) return false;
        bool found = false;
        const auto* def = dyn_cast_or_null<CXXConstructorDecl>(decl->getDefinition());
        if (def && !def->inits().empty()) {
            for (const CXXCtorInitializer* init : def->inits()) {
                const Expr* e = init ? strip_wrappers(init->getInit()) : nullptr;
                if (!e) continue;
                if (isa<CXXDefaultInitExpr>(e)) {
                    found = true;
                    break;
                }
                if (const auto* inner_ctor = dyn_cast<CXXConstructExpr>(e)) {
                    if (ctor_has_default_member_inits(inner_ctor->getConstructor(), depth + 1,
                                                      vctors)) {
                        found = true;
                        break;
                    }
                } else if (const auto* ivi = dyn_cast<ImplicitValueInitExpr>(e)) {
                    if (record_has_default_member_inits(ivi->getType()->getAsCXXRecordDecl(),
                                                        depth + 1)) {
                        found = true;
                        break;
                    }
                } else {
                    AggregateInitInfo agg;
                    if (get_aggregate_init_info(e, agg) && agg_has_direct_dmi(agg)) {
                        found = true;
                        break;
                    }
                }
            }
        } else if (decl->isDefaultConstructor() && is_ctor_defaulted(decl)) {
            found = record_has_default_member_inits(decl->getParent(), depth + 1);
        }
        vctors->erase(decl);
        return found;
    }

    // Assign a base initializer expression directly into `obj_slot` (flattening base fields
    // without dropping sibling base sub-slots).
    void assign_base_into_init_obj(const Slot* obj_slot,
                                   const Expr* elem,
                                   SourceLocation loc,
                                   const FunctionDecl* fn,
                                   CfgState& state,
                                   bool diagnose) {
        if (!obj_slot || !elem) return;
        llvm::SmallVector<FieldStep, 4> prefix;
        llvm::SmallVector<SubSlotRhs, 4> subs;
        if (collect_aggregate_rhs(elem, fn, state, prefix, subs)) {
            for (const SubSlotRhs& sub : subs) {
                const Slot* ts = current_slots->get_subpath(obj_slot, sub.suffix, sub.type);
                RhsInfo info = sub.info;
                if (!info.sibling_source_suffix.empty()) {
                    const Slot* sib_slot =
                        current_slots->get_subpath(obj_slot, info.sibling_source_suffix);
                    if (sib_slot && state.vars.count(sib_slot)) {
                        info.source_slot = sib_slot;
                        info.value = state.get_slot(sib_slot);
                        info.has_resource = true;
                    }
                }
                assign_single_slot_info(ts, info, loc,
                                        sub.expr_loc.isValid() ? sub.expr_loc : loc, state,
                                        diagnose, /*is_init=*/true);
            }
            apply_ctor_param_resets(elem, obj_slot, fn, state);
            retire_consumed_exchange_slots(elem, fn, state);
            retire_consumed_init_obj_slots(elem, fn, state);
        }
    }

    // Populate element `idx` of `agg` into `obj_slot` (after `agg.inits[idx]` has been evaluated).
    void populate_agg_init_elem(const Slot* obj_slot,
                                const AggregateInitInfo& agg,
                                unsigned idx,
                                const FunctionDecl* fn,
                                CfgState& state,
                                bool diagnose) {
        if (!obj_slot || idx >= agg.inits.size()) return;
        const RecordDecl* rd = !agg.type.isNull() ? agg.type->getAsRecordDecl() : nullptr;
        if (!rd) return;
        const Expr* elem = agg.inits[idx];
        if (!elem) return;

        const Slot* prev_dmi_this = current_dmi_this_slot;
        const bool is_dmi = isa_and_nonnull<CXXDefaultInitExpr>(strip_wrappers(elem));
        if (is_dmi) current_dmi_this_slot = obj_slot;
        struct RestoreThis {
            const Slot*& slot;
            const Slot* prev;
            ~RestoreThis() { slot = prev; }
        } restore_this{current_dmi_this_slot, prev_dmi_this};

        const SourceLocation loc =
            elem->getBeginLoc().isValid() ? elem->getBeginLoc() : agg.expr->getBeginLoc();
        if (rd->isUnion()) {
            if (const FieldDecl* ufield = resolve_union_init_field(rd, agg); ufield && idx == 0) {
                const Slot* fslot = current_slots->get_field(obj_slot, ufield);
                assign_to_slot(fslot, elem, loc, fn, state, diagnose, /*is_init=*/true);
            }
            return;
        }
        unsigned num_bases = 0;
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            num_bases = cxx->getNumBases();
        }
        if (idx < num_bases) {
            assign_base_into_init_obj(obj_slot, elem, loc, fn, state, diagnose);
            return;
        }
        unsigned target_field_ord = idx - num_bases;
        unsigned cur_ord = 0;
        for (const FieldDecl* field : rd->fields()) {
            if (field->isUnnamedBitField()) continue;
            if (cur_ord == target_field_ord) {
                const Slot* fslot = current_slots->get_field(obj_slot, field);
                assign_to_slot(fslot, elem, loc, fn, state, diagnose, /*is_init=*/true);
                return;
            }
            ++cur_ord;
        }
    }

    // Finalize a temporary aggregate/constructor `init_obj` after all its elements have been
    // populated: escape if RAII/array, keep alive if consumed by an enclosing context, or
    // diagnose and retire any unextracted open sub-slots if discarded / partially extracted.
    void finalize_init_obj(const Expr* key_expr,
                           QualType obj_type,
                           const Slot* obj_slot,
                           SourceLocation diag_loc,
                           const llvm::SmallVector<const FieldDecl*, 2>* consumed_fields,
                           CfgState& state,
                           bool diagnose) {
        if (!key_expr || !obj_slot) return;
        const CXXRecordDecl* rec = !obj_type.isNull() ? obj_type->getAsCXXRecordDecl() : nullptr;
        const bool escapes =
            is_raii_class(rec) || (!obj_type.isNull() && obj_type->isArrayType());
        if (escapes) {
            escape_init_obj_subtree(obj_slot, state);
            return;
        }
        if (current_consumed_inits && current_consumed_inits->count(key_expr)) {
            return;
        }
        const auto strict_subs = state.slots_with_prefix(obj_slot, /*strict=*/true);
        bool kept_any = false;
        bool emitted_leak = false;
        for (const Slot* sub : strict_subs) {
            const bool extracted =
                consumed_fields && !sub->path.empty() && sub->path[0].field &&
                std::find(consumed_fields->begin(), consumed_fields->end(), sub->path[0].field) !=
                    consumed_fields->end();
            if (extracted) {
                kept_any = true;
                continue;
            }
            if (!state.transfer_open_to_surviving_alias(sub)) {
                if (state.get_slot(sub).may_be_open() && diagnose && !emitted_leak) {
                    emit(diag_loc, DiagKind::Leak, kDiagLeak, diag_loc);
                    emitted_leak = true;
                }
            }
            retire_init_obj_slot_single(sub, state);
        }
        if (!kept_any) {
            clear_init_obj_slot(key_expr, state);
        }
    }

    void eval_record_default_inits_into(
        const CXXRecordDecl* rec,
        const Slot* obj_slot,
        const FunctionDecl* fn,
        CfgState& state,
        bool diagnose,
        SourceLocation use_loc,
        unsigned depth = 0,
        llvm::SmallPtrSetImpl<const CXXRecordDecl*>* visited = nullptr) {
        if (!rec || !rec->hasDefinition() || rec->isLambda() || !obj_slot || depth > 8) return;
        for (const CXXConstructorDecl* c : rec->ctors()) {
            if (!c || c->isDeleted() || !c->isDefaultConstructor()) continue;
            if (!is_ctor_defaulted(c)) {
                eval_ctor_member_inits_into(c, nullptr, obj_slot, fn, state, diagnose, use_loc,
                                            depth + 1);
                return;
            }
        }
        llvm::SmallPtrSet<const CXXRecordDecl*, 8> local_visited;
        auto* vrec = visited ? visited : &local_visited;
        if (!vrec->insert(rec).second) return;

        for (const CXXBaseSpecifier& base : rec->bases()) {
            if (const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl()) {
                eval_record_default_inits_into(brec, obj_slot, fn, state, diagnose, use_loc,
                                               depth + 1, vrec);
            }
        }
        for (const FieldDecl* field : rec->fields()) {
            if (!field || field->isUnnamedBitField()) continue;
            const Slot* fslot = current_slots->get_field(obj_slot, field);
            if (field->hasInClassInitializer()) {
                if (const Expr* init = field->getInClassInitializer()) {
                    eval_inline_expr(init, obj_slot->init_obj_expr, use_loc, obj_slot,
                                     /*result_consumed=*/true, fn, state, diagnose, false, field);
                    const Slot* prev_this = current_dmi_this_slot;
                    current_dmi_this_slot = obj_slot;
                    assign_to_slot(fslot, init, use_loc, fn, state, diagnose, /*is_init=*/true);
                    current_dmi_this_slot = prev_this;
                }
            } else if (const CXXRecordDecl* frec =
                           field->getType().getNonReferenceType()->getAsCXXRecordDecl()) {
                if (record_has_default_member_inits(frec, depth + 1)) {
                    eval_record_default_inits_into(frec, fslot, fn, state, diagnose, use_loc,
                                                   depth + 1, vrec);
                }
            }
        }
        vrec->erase(rec);
    }

    void eval_ctor_member_inits_into(
        const CXXConstructorDecl* decl,
        const CXXConstructExpr* outer_ctor,
        const Slot* obj_slot,
        const FunctionDecl* fn,
        CfgState& state,
        bool diagnose,
        SourceLocation use_loc,
        unsigned depth = 0,
        llvm::SmallPtrSetImpl<const CXXConstructorDecl*>* visited = nullptr) {
        if (!decl || !obj_slot || !ctor_has_trivial_empty_body(decl) || depth > 8) return;
        llvm::SmallPtrSet<const CXXConstructorDecl*, 8> local_visited;
        auto* vctors = visited ? visited : &local_visited;
        if (!vctors->insert(decl).second) return;

        const auto* def = dyn_cast_or_null<CXXConstructorDecl>(decl->getDefinition());
        if (def && !def->inits().empty()) {
            const CtorParamSummary* summary =
                (outer_ctor && outer_ctor->getNumArgs() > 0)
                    ? &summarize_ctor_params(decl, ctor_param_cache)
                    : nullptr;
            for (const CXXCtorInitializer* init : def->inits()) {
                const Expr* init_expr = init ? init->getInit() : nullptr;
                if (!init_expr) continue;
                const Expr* stripped = strip_wrappers(init_expr);
                if (init->isBaseInitializer() || init->isDelegatingInitializer()) {
                    if (const auto* inner_ctor = dyn_cast_or_null<CXXConstructExpr>(stripped);
                        inner_ctor && inner_ctor->getNumArgs() == 0) {
                        eval_ctor_member_inits_into(inner_ctor->getConstructor(), nullptr, obj_slot,
                                                    fn, state, diagnose, use_loc, depth + 1,
                                                    vctors);
                    } else if (const auto* ivi = dyn_cast_or_null<ImplicitValueInitExpr>(stripped)) {
                        if (const CXXRecordDecl* brec = ivi->getType()->getAsCXXRecordDecl()) {
                            eval_record_default_inits_into(brec, obj_slot, fn, state, diagnose,
                                                           use_loc, depth + 1);
                        }
                    } else if (!outer_ctor || outer_ctor->getNumArgs() == 0) {
                        eval_inline_expr(init_expr, obj_slot->init_obj_expr, use_loc, obj_slot,
                                         /*result_consumed=*/true, fn, state, diagnose, false);
                        const Slot* prev_this = current_dmi_this_slot;
                        current_dmi_this_slot = obj_slot;
                        assign_base_into_init_obj(obj_slot, init_expr, use_loc, fn, state,
                                                  diagnose);
                        current_dmi_this_slot = prev_this;
                    }
                    continue;
                }
                if (!init->isAnyMemberInitializer()) continue;
                const FieldDecl* field = init->getAnyMember();
                if (!field) continue;
                const Slot* fslot = current_slots->get_field(obj_slot, field);
                if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(stripped)) {
                    eval_default_init(die, obj_slot, /*result_consumed=*/true, fn, state, diagnose,
                                      false, use_loc);
                    const Slot* prev_this = current_dmi_this_slot;
                    current_dmi_this_slot = obj_slot;
                    assign_to_slot(fslot, die->getExpr(), use_loc, fn, state, diagnose,
                                   /*is_init=*/true);
                    current_dmi_this_slot = prev_this;
                    continue;
                }
                if (const auto* inner_ctor = dyn_cast_or_null<CXXConstructExpr>(stripped);
                    inner_ctor && inner_ctor->getNumArgs() == 0 &&
                    ctor_has_default_member_inits(inner_ctor->getConstructor(), depth + 1)) {
                    eval_ctor_member_inits_into(inner_ctor->getConstructor(), nullptr, fslot, fn,
                                                state, diagnose, use_loc, depth + 1, vctors);
                    continue;
                }
                if (const auto* ivi = dyn_cast_or_null<ImplicitValueInitExpr>(stripped)) {
                    if (const CXXRecordDecl* frec = ivi->getType()->getAsCXXRecordDecl()) {
                        eval_record_default_inits_into(frec, fslot, fn, state, diagnose, use_loc,
                                                       depth + 1);
                    }
                    continue;
                }
                if (outer_ctor && outer_ctor->getNumArgs() > 0) {
                    unsigned param_idx = 0;
                    llvm::SmallVector<FieldStep, 4> src_path;
                    if (extract_param_field_path(init_expr, def, param_idx, src_path) &&
                        param_idx < outer_ctor->getNumArgs()) {
                        const Expr* arg = outer_ctor->getArg(param_idx);
                        if (src_path.empty()) {
                            assign_to_slot(fslot, arg, use_loc, fn, state, diagnose,
                                           /*is_init=*/true);
                        } else if (const Slot* arg_slot = resolve_result_slot(arg, fn, &state)) {
                            if (const Slot* src = current_slots->get_subpath(arg_slot, src_path)) {
                                RhsInfo info{state.get_slot(src), src, nullptr, true, false};
                                const FieldDecl* src_field = nullptr;
                                const QualType src_ty = get_rhs_effective_src_type(
                                    info, nullptr, src_field, fn, state);
                                if (!is_guard_preserving_target_write(
                                        fslot->type, fslot->terminal_field(), src_ty, src_field,
                                        context)) {
                                    if (info.source_slot && info.value.may_be_closed()) {
                                        check_use_after_close(info.source_slot, arg->getBeginLoc(),
                                                              state, diagnose);
                                    }
                                    info = {};
                                }
                                assign_single_slot_info(fslot, info, use_loc, arg->getBeginLoc(),
                                                        state, diagnose, /*is_init=*/true);
                            }
                        }
                        continue;
                    }
                    llvm::SmallVector<FieldStep, 4> this_path;
                    if (extract_this_field_path(init_expr, this_path) && !this_path.empty()) {
                        const Slot* prev_this = current_dmi_this_slot;
                        current_dmi_this_slot = obj_slot;
                        assign_to_slot(fslot, init_expr, use_loc, fn, state, diagnose,
                                       /*is_init=*/true);
                        current_dmi_this_slot = prev_this;
                        continue;
                    }
                    if (summary) {
                        for (const CtorParamPath& entry : summary->surviving_param_paths) {
                            if (entry.path.empty() || entry.path[0].field != field ||
                                entry.param_idx >= outer_ctor->getNumArgs()) {
                                continue;
                            }
                            const Expr* arg = outer_ctor->getArg(entry.param_idx);
                            const Slot* target =
                                current_slots->get_subpath(obj_slot, entry.path);
                            if (entry.src_path.empty()) {
                                assign_to_slot(target, arg, use_loc, fn, state, diagnose,
                                               /*is_init=*/true);
                            } else if (const Slot* arg_slot =
                                           resolve_result_slot(arg, fn, &state)) {
                                if (const Slot* src =
                                        current_slots->get_subpath(arg_slot, entry.src_path)) {
                                    RhsInfo info{state.get_slot(src), src, nullptr, true, false};
                                    const FieldDecl* src_field = nullptr;
                                    const QualType src_ty = get_rhs_effective_src_type(
                                        info, nullptr, src_field, fn, state);
                                    if (!is_guard_preserving_target_write(
                                            target->type, target->terminal_field(), src_ty,
                                            src_field, context)) {
                                        if (info.source_slot && info.value.may_be_closed()) {
                                            check_use_after_close(info.source_slot,
                                                                  arg->getBeginLoc(), state,
                                                                  diagnose);
                                        }
                                        info = {};
                                    }
                                    assign_single_slot_info(target, info, use_loc,
                                                            arg->getBeginLoc(), state, diagnose,
                                                            /*is_init=*/true);
                                }
                            }
                        }
                        continue;
                    }
                }
                eval_inline_expr(init_expr, obj_slot->init_obj_expr, use_loc, obj_slot,
                                 /*result_consumed=*/true, fn, state, diagnose, false, field);
                const Slot* prev_this = current_dmi_this_slot;
                current_dmi_this_slot = obj_slot;
                assign_to_slot(fslot, init_expr, use_loc, fn, state, diagnose, /*is_init=*/true);
                current_dmi_this_slot = prev_this;
            }
        } else if (decl->isDefaultConstructor() && is_ctor_defaulted(decl)) {
            eval_record_default_inits_into(decl->getParent(), obj_slot, fn, state, diagnose,
                                           use_loc, depth + 1);
        }
        vctors->erase(decl);
    }

    void eval_std_exchange(const CallExpr* call,
                           const FunctionDecl* fn,
                           CfgState& state,
                           bool diagnose,
                           const llvm::DenseSet<const Stmt*>& cfg_stmts,
                           const llvm::DenseSet<const Stmt*>& unevaluated,
                           const llvm::DenseSet<const CallExpr*>& consumed_calls) {
        const Expr* arg0 = call->getArg(0);
        const Expr* arg1 = call->getArg(1);

        // Evaluate new_value (arg1) if not already evaluated by CFG (skipping direct slot to
        // avoid duplicate UAC, matching BO_Assign).
        const Slot* rhs_slot = resolve_direct_slot(arg1, fn, &state);
        if (!rhs_slot) {
            eval_stmt(arg1, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
        }

        // Wipe any leftover exchange-result slots for this CallExpr (e.g. from a prior loop iter).
        clear_exchange_slot(call, state);

        const Slot* dst = resolve_result_slot(arg0, fn, &state, arg0->isLValue());
        if (dst && !dst->is_exchange_result()) {
            if (!resolve_direct_slot(arg0, fn)) {
                eval_release_arg(arg0, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls);
            }

            // Step 1: Capture pre-exchange resource state from `dst` (and any strict sub-slots)
            // into synthetic exchange-result slot(s) keyed by `call`.
            const Slot* ex_root = current_slots->get_exchange_slot(call);
            const auto dst_subs = state.slots_with_prefix(dst, /*strict=*/true);
            if (!dst_subs.empty()) {
                if (state.vars.count(dst)) {
                    const ResourceValue root_rv = state.get_slot(dst);
                    if (root_rv.bits != ResourceValue::BitUnowned || !root_rv.kind.empty() ||
                        state.alias_group(dst).size() > 1 || state.adopted_from.count(dst)) {
                        snapshot_slot_to_exchange(dst, ex_root, state);
                    }
                }
                for (const Slot* sub : dst_subs) {
                    llvm::ArrayRef<FieldStep> suffix =
                        llvm::ArrayRef<FieldStep>(sub->path).drop_front(dst->path.size());
                    const Slot* ex_sub = current_slots->get_subpath(ex_root, suffix, sub->type);
                    snapshot_slot_to_exchange(sub, ex_sub, state);
                }
            } else {
                snapshot_slot_to_exchange(dst, ex_root, state);
            }

            // Step 2: Assign `arg1` into `dst` (updates `dst`'s state, breaks `dst` from the
            // pre-exchange alias group unless `arg1` is `dst` or an alias of `dst`, and retires
            // any inner exchange-result slots consumed by `arg1`).
            assign_to_slot(dst, arg1, call->getBeginLoc(), fn, state, diagnose, /*is_init=*/false);
            if (const CXXRecordDecl* dst_rec =
                    !dst->type.isNull() ? dst->type->getAsCXXRecordDecl() : nullptr;
                dst_rec && is_raii_class(dst_rec) && !dst_rec->isLambda()) {
                escape_lambda_releases_in_expr(arg1, state);
            }

            // Step 3: Handle escaping conditional branch or discarded return value.
            if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(call)) {
                escape_slot(ex_root, call->getBeginLoc(), state, diagnose);
            } else if (!consumed_calls.count(call)) {
                const auto ex_slots = state.slots_with_prefix(ex_root);
                for (const Slot* ex_s : ex_slots) {
                    if (!state.transfer_open_to_surviving_alias(ex_s)) {
                        if (state.get_slot(ex_s).may_be_open() && diagnose) {
                            emit_slot(call->getBeginLoc(), DiagKind::Leak, kDiagLeak, ex_s);
                        }
                    }
                }
                for (const Slot* ex_s : ex_slots) {
                    const ResourceValue rv = state.get_slot(ex_s);
                    const bool was_closed = rv.may_be_closed();
                    const std::string kind = rv.kind;
                    state.invalidate_adoptions_for(ex_s);
                    state.invalidate_pending_rebinds_for(ex_s);
                    state.break_aliases_for(ex_s);
                    state.invalidate_guards_for(ex_s);
                    state.bool_guards.erase(ex_s);
                    if (was_closed) {
                        state.vars[ex_s] = ResourceValue::closed(kind);
                    } else {
                        state.vars.erase(ex_s);
                    }
                }
            }
            return;
        }

        // Non-tracked target (e.g., `this->fd_`, global, `*ptr`, `arr[i]`, reference parameter).
        eval_lhs_subexprs(arg0, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls);
        invalidate_bool_guards_in_lvalue(arg0, fn, state);
        if (is_escaping_lhs(arg0, fn, *current_slots, current_dmi_this_slot)) {
            escape_lambda_releases_in_expr(arg1, state);
            if (rhs_slot) {
                escape_slot(rhs_slot, arg1->getBeginLoc(), state, diagnose);
            } else {
                escape_return_expr(arg1, fn, state, diagnose);
            }
        } else if (rhs_slot) {
            check_use_after_close(rhs_slot, arg1->getBeginLoc(), state, diagnose);
        }
    }

    // Swap two disjoint tracked slots (including their nested sub-slots) by applying the
    // exact slot-subpath involution across vars, alias groups, open_alias_deps, bool_guards,
    // adopted_from, and pending_rebinds. RAII scope-guard references (`raii_guards`) remain
    // bound to their original variables and are intentionally not remapped.
    void swap_tracked_slots(const Slot* a, const Slot* b, const FunctionDecl* fn, CfgState& state) {
        if (!a || !b || a == b) return;
        if (a->has_prefix(b) || b->has_prefix(a)) return;

        const auto a_slots = state.all_slots_with_prefix(a);
        const auto b_slots = state.all_slots_with_prefix(b);
        if (a_slots.empty() && b_slots.empty()) return;

        // Guard against exotic cross-type swaps where record FieldDecl subpaths wouldn't match.
        const RecordDecl* rec_a = !a->type.isNull() ? a->type->getAsRecordDecl() : nullptr;
        const RecordDecl* rec_b = !b->type.isNull() ? b->type->getAsRecordDecl() : nullptr;
        if ((rec_a || rec_b) &&
            (!rec_a || !rec_b || rec_a->getCanonicalDecl() != rec_b->getCanonicalDecl())) {
            escape_slot_if_open(a, state);
            escape_slot_if_open(b, state);
            for (const Slot* s : a_slots) {
                state.invalidate_adoptions_for(s);
                state.invalidate_pending_rebinds_for(s);
                state.break_aliases_for(s);
                state.invalidate_guards_for(s);
                state.bool_guards.erase(s);
                if (s == a) state.vars[s] = ResourceValue::unowned();
                else state.vars.erase(s);
            }
            for (const Slot* s : b_slots) {
                state.invalidate_adoptions_for(s);
                state.invalidate_pending_rebinds_for(s);
                state.break_aliases_for(s);
                state.invalidate_guards_for(s);
                state.bool_guards.erase(s);
                if (s == b) state.vars[s] = ResourceValue::unowned();
                else state.vars.erase(s);
            }
            return;
        }

        llvm::DenseMap<const Slot*, const Slot*> perm;
        perm.reserve((a_slots.size() + b_slots.size()) * 2 + 2);
        for (const Slot* sa : a_slots) {
            const llvm::ArrayRef<FieldStep> suffix =
                llvm::ArrayRef<FieldStep>(sa->path).drop_front(a->path.size());
            const Slot* sb = current_slots->get_subpath(b, suffix, sa->type);
            if (!sb) continue;
            perm[sa] = sb;
            perm[sb] = sa;
        }
        for (const Slot* sb : b_slots) {
            const llvm::ArrayRef<FieldStep> suffix =
                llvm::ArrayRef<FieldStep>(sb->path).drop_front(b->path.size());
            const Slot* sa = current_slots->get_subpath(a, suffix, sb->type);
            if (!sa) continue;
            perm[sb] = sa;
            perm[sa] = sb;
        }

        auto map_slot = [&](const Slot* s) -> const Slot* {
            if (!s) return nullptr;
            auto it = perm.find(s);
            return (it != perm.end()) ? it->second : s;
        };

        // 1. Remap vars.
        llvm::DenseMap<const Slot*, ResourceValue> new_vars;
        new_vars.reserve(state.vars.size());
        for (auto& [slot, rv] : state.vars) {
            new_vars[map_slot(slot)] = std::move(rv);
        }
        state.vars = std::move(new_vars);

        // 2. Remap alias_of and re-canonicalize each equivalence class to its minimum-id root.
        if (!state.alias_of.empty()) {
            llvm::DenseMap<const Slot*, llvm::SmallVector<const Slot*, 4>> groups;
            for (const auto& [member, rep] : state.alias_of) {
                auto& g = groups[rep];
                if (g.empty()) g.push_back(map_slot(rep));
                g.push_back(map_slot(member));
            }
            llvm::DenseMap<const Slot*, const Slot*> new_aliases;
            new_aliases.reserve(state.alias_of.size());
            for (auto& [_, members] : groups) {
                if (members.size() < 2) continue;
                const Slot* new_root = members[0];
                for (size_t i = 1; i < members.size(); ++i) {
                    if (CfgState::slot_less(members[i], new_root)) new_root = members[i];
                }
                for (const Slot* m : members) {
                    if (m != new_root) new_aliases[m] = new_root;
                }
            }
            state.alias_of = std::move(new_aliases);
        }

        // 3. Remap open_alias_deps.
        if (!state.open_alias_deps.empty()) {
            llvm::DenseMap<const Slot*, llvm::SmallVector<const Slot*, 2>> new_deps;
            new_deps.reserve(state.open_alias_deps.size());
            for (auto& [holder, deps] : state.open_alias_deps) {
                const Slot* nh = map_slot(holder);
                llvm::SmallVector<const Slot*, 2> nd;
                nd.reserve(deps.size());
                for (const Slot* d : deps) nd.push_back(map_slot(d));
                CfgState::normalize_dep_list(nh, nd);
                if (!nd.empty()) new_deps[nh] = std::move(nd);
            }
            state.open_alias_deps = std::move(new_deps);
        }

        // 4. Remap bool_guards.
        if (!state.bool_guards.empty()) {
            llvm::DenseMap<const Slot*, GuardInfo> new_guards;
            new_guards.reserve(state.bool_guards.size());
            for (const auto& [gs, gi] : state.bool_guards) {
                const Slot* mapped_gs = map_slot(gs);
                if (is_bool_guard_trackable_slot(mapped_gs, fn) &&
                    !state.is_bool_slot_aliased(mapped_gs)) {
                    GuardInfo ngi = gi;
                    for (const Slot*& t : ngi.targets) {
                        t = map_slot(t);
                    }
                    ngi.normalize_targets();
                    if (!ngi.empty()) {
                        new_guards[mapped_gs] = std::move(ngi);
                    }
                }
            }
            state.bool_guards = std::move(new_guards);
        }

        // 5. Remap adopted_from.
        if (!state.adopted_from.empty()) {
            llvm::DenseMap<const Slot*, AdoptedInfo> new_adopted;
            new_adopted.reserve(state.adopted_from.size());
            for (const auto& [wrapper, info] : state.adopted_from) {
                AdoptedInfo ninfo = info;
                if (ninfo.src_fd) ninfo.src_fd = map_slot(ninfo.src_fd);
                new_adopted[map_slot(wrapper)] = ninfo;
            }
            state.adopted_from = std::move(new_adopted);
        }

        // 6. Remap pending_rebinds (preserving id-sorted saved_states and normalized deps).
        if (!state.pending_rebinds.empty()) {
            llvm::DenseMap<const Slot*, PendingRebindInfo> new_rebinds;
            new_rebinds.reserve(state.pending_rebinds.size());
            for (auto& [k, info] : state.pending_rebinds) {
                PendingRebindInfo ninfo = std::move(info);
                if (ninfo.target) ninfo.target = map_slot(ninfo.target);
                if (ninfo.overwritten_slot) {
                    ninfo.overwritten_slot = map_slot(ninfo.overwritten_slot);
                }
                for (auto& [sv, _] : ninfo.saved_states) {
                    sv = map_slot(sv);
                }
                std::sort(ninfo.saved_states.begin(), ninfo.saved_states.end(),
                          [](const auto& x, const auto& y) {
                              return CfgState::slot_less(x.first, y.first);
                          });
                for (const Slot*& d : ninfo.saved_open_deps) {
                    d = map_slot(d);
                }
                if (ninfo.target) {
                    CfgState::normalize_dep_list(ninfo.target, ninfo.saved_open_deps);
                }
                new_rebinds[map_slot(k)] = std::move(ninfo);
            }
            state.pending_rebinds = std::move(new_rebinds);
        }
    }

    // Escape a tracked slot swapped with an untracked/escaping lvalue (e.g. `this->fd_`,
    // global, `*ptr`, `arr[i]`, ref param), then reset the slot (and sub-slots) to Unowned.
    void escape_and_reset_swapped_slot(const Slot* slot,
                                       const Expr* arg_expr,
                                       SourceLocation loc,
                                       CfgState& state,
                                       bool diagnose) {
        if (!slot) return;
        escape_lambda_releases_in_expr(arg_expr, state);
        escape_slot(slot, loc, state, diagnose);
        llvm::SmallVector<const Slot*, 8> targets = state.all_slots_with_prefix(slot);
        if (targets.empty()) targets.push_back(slot);
        for (const Slot* cur : targets) {
            state.invalidate_adoptions_for(cur);
            state.invalidate_pending_rebinds_for(cur);
            state.break_aliases_for(cur);
            state.invalidate_guards_for(cur);
            state.bool_guards.erase(cur);
            if (cur == slot) {
                state.vars[cur] = ResourceValue::unowned();
            } else {
                state.vars.erase(cur);
            }
        }
    }

    // Extract the pointee lvalue expression from an `iter_swap` argument (`&x` or comma -> `&x`).
    // Returns nullptr if the iterator does not directly take the address of an lvalue (in which
    // case the iterator expression itself is evaluated and its pointee is treated as escaping).
    const Expr* extract_iter_swap_target(const Expr* arg,
                                         const FunctionDecl* fn,
                                         CfgState& state,
                                         bool diagnose,
                                         const llvm::DenseSet<const Stmt*>& cfg_stmts,
                                         const llvm::DenseSet<const Stmt*>& unevaluated,
                                         const llvm::DenseSet<const CallExpr*>& consumed_calls) {
        const Expr* cur = strip_wrappers(arg);
        while (cur) {
            if (const auto* bin = dyn_cast<BinaryOperator>(cur);
                bin && bin->getOpcode() == BO_Comma) {
                eval_stmt(bin->getLHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false);
                cur = strip_wrappers(bin->getRHS());
                continue;
            }
            if (const auto* cond = dyn_cast<ConditionalOperator>(cur)) {
                bool cond_val = false;
                if (eval_const_bool_cond(cond->getCond(), context, cond_val)) {
                    eval_stmt(cond->getCond(), fn, state, diagnose, cfg_stmts, unevaluated,
                              consumed_calls, false, true);
                    cur = strip_wrappers(cond_val ? cond->getTrueExpr() : cond->getFalseExpr());
                    continue;
                }
            }
            if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(cur)) {
                bool cond_val = false;
                if (eval_const_bool_cond(bcond->getCommon(), context, cond_val)) {
                    if (!cond_val) {
                        eval_stmt(bcond->getCommon(), fn, state, diagnose, cfg_stmts, unevaluated,
                                  consumed_calls, false, true);
                        cur = strip_wrappers(bcond->getFalseExpr());
                    } else {
                        cur = strip_wrappers(bcond->getCommon());
                    }
                    continue;
                }
            }
            break;
        }
        if (const auto* un = dyn_cast_or_null<UnaryOperator>(cur);
            un && un->getOpcode() == UO_AddrOf) {
            return un->getSubExpr();
        }
        eval_stmt(arg, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
        return nullptr;
    }

    void eval_swap_operands(const Expr* t0,
                            const Expr* t1,
                            SourceLocation call_loc,
                            const FunctionDecl* fn,
                            CfgState& state,
                            bool diagnose,
                            const llvm::DenseSet<const Stmt*>& cfg_stmts,
                            const llvm::DenseSet<const Stmt*>& unevaluated,
                            const llvm::DenseSet<const CallExpr*>& consumed_calls,
                            unsigned depth = 0) {
        if (depth < 4) {
            if (const auto* cond0 = dyn_cast_or_null<ConditionalOperator>(strip_wrappers(t0));
                cond0 && !resolve_result_slot(t0, fn, &state, true)) {
                bool cond_val = false;
                if (eval_const_bool_cond(cond0->getCond(), context, cond_val)) {
                    eval_stmt(cond0->getCond(), fn, state, diagnose, cfg_stmts, unevaluated,
                              consumed_calls, false, true);
                    eval_swap_operands(cond_val ? cond0->getTrueExpr() : cond0->getFalseExpr(), t1,
                                       call_loc, fn, state, diagnose, cfg_stmts, unevaluated,
                                       consumed_calls, depth + 1);
                    return;
                }
                eval_stmt(cond0->getCond(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, true);
                CfgState t_state = state;
                CfgState f_state = state;
                refine_cond_branch(cond0->getCond(), true, fn, t_state, false);
                refine_cond_branch(cond0->getCond(), false, fn, f_state, false);
                eval_swap_operands(cond0->getTrueExpr(), t1, call_loc, fn, t_state, diagnose,
                                   cfg_stmts, unevaluated, consumed_calls, depth + 1);
                eval_swap_operands(cond0->getFalseExpr(), t1, call_loc, fn, f_state, diagnose,
                                   cfg_stmts, unevaluated, consumed_calls, depth + 1);
                state = std::move(t_state);
                state.join_from(f_state);
                return;
            }
            if (const auto* bcond0 =
                    dyn_cast_or_null<BinaryConditionalOperator>(strip_wrappers(t0));
                bcond0 && !resolve_result_slot(t0, fn, &state, true)) {
                bool cond_val = false;
                if (eval_const_bool_cond(bcond0->getCommon(), context, cond_val)) {
                    if (!cond_val) {
                        eval_stmt(bcond0->getCommon(), fn, state, diagnose, cfg_stmts, unevaluated,
                                  consumed_calls, false, true);
                    }
                    eval_swap_operands(cond_val ? bcond0->getCommon() : bcond0->getFalseExpr(), t1,
                                       call_loc, fn, state, diagnose, cfg_stmts, unevaluated,
                                       consumed_calls, depth + 1);
                    return;
                }
                eval_stmt(bcond0->getCommon(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, false);
                CfgState t_state = state;
                CfgState f_state = state;
                refine_cond_branch(bcond0->getCommon(), true, fn, t_state, false);
                refine_cond_branch(bcond0->getCommon(), false, fn, f_state, false);
                eval_swap_operands(bcond0->getCommon(), t1, call_loc, fn, t_state, diagnose,
                                   cfg_stmts, unevaluated, consumed_calls, depth + 1);
                eval_swap_operands(bcond0->getFalseExpr(), t1, call_loc, fn, f_state, diagnose,
                                   cfg_stmts, unevaluated, consumed_calls, depth + 1);
                state = std::move(t_state);
                state.join_from(f_state);
                return;
            }
            if (const auto* cond1 = dyn_cast_or_null<ConditionalOperator>(strip_wrappers(t1));
                cond1 && !resolve_result_slot(t1, fn, &state, true)) {
                bool cond_val = false;
                if (eval_const_bool_cond(cond1->getCond(), context, cond_val)) {
                    eval_stmt(cond1->getCond(), fn, state, diagnose, cfg_stmts, unevaluated,
                              consumed_calls, false, true);
                    eval_swap_operands(t0, cond_val ? cond1->getTrueExpr() : cond1->getFalseExpr(),
                                       call_loc, fn, state, diagnose, cfg_stmts, unevaluated,
                                       consumed_calls, depth + 1);
                    return;
                }
                eval_stmt(cond1->getCond(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, true);
                CfgState t_state = state;
                CfgState f_state = state;
                refine_cond_branch(cond1->getCond(), true, fn, t_state, false);
                refine_cond_branch(cond1->getCond(), false, fn, f_state, false);
                eval_swap_operands(t0, cond1->getTrueExpr(), call_loc, fn, t_state, diagnose,
                                   cfg_stmts, unevaluated, consumed_calls, depth + 1);
                eval_swap_operands(t0, cond1->getFalseExpr(), call_loc, fn, f_state, diagnose,
                                   cfg_stmts, unevaluated, consumed_calls, depth + 1);
                state = std::move(t_state);
                state.join_from(f_state);
                return;
            }
            if (const auto* bcond1 =
                    dyn_cast_or_null<BinaryConditionalOperator>(strip_wrappers(t1));
                bcond1 && !resolve_result_slot(t1, fn, &state, true)) {
                bool cond_val = false;
                if (eval_const_bool_cond(bcond1->getCommon(), context, cond_val)) {
                    if (!cond_val) {
                        eval_stmt(bcond1->getCommon(), fn, state, diagnose, cfg_stmts, unevaluated,
                                  consumed_calls, false, true);
                    }
                    eval_swap_operands(t0, cond_val ? bcond1->getCommon() : bcond1->getFalseExpr(),
                                       call_loc, fn, state, diagnose, cfg_stmts, unevaluated,
                                       consumed_calls, depth + 1);
                    return;
                }
                eval_stmt(bcond1->getCommon(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, false);
                CfgState t_state = state;
                CfgState f_state = state;
                refine_cond_branch(bcond1->getCommon(), true, fn, t_state, false);
                refine_cond_branch(bcond1->getCommon(), false, fn, f_state, false);
                eval_swap_operands(t0, bcond1->getCommon(), call_loc, fn, t_state, diagnose,
                                   cfg_stmts, unevaluated, consumed_calls, depth + 1);
                eval_swap_operands(t0, bcond1->getFalseExpr(), call_loc, fn, f_state, diagnose,
                                   cfg_stmts, unevaluated, consumed_calls, depth + 1);
                state = std::move(t_state);
                state.join_from(f_state);
                return;
            }
        }

        const Slot* s0 = t0 ? resolve_result_slot(t0, fn, &state, true) : nullptr;
        if (s0 && s0->is_exchange_result()) s0 = nullptr;
        const Slot* s1 = t1 ? resolve_result_slot(t1, fn, &state, true) : nullptr;
        if (s1 && s1->is_exchange_result()) s1 = nullptr;

        auto eval_side = [&](const Expr* t, const Slot* s) {
            if (!t) return;
            if (s) {
                if (!resolve_direct_slot(t, fn)) {
                    eval_release_arg(t, fn, state, diagnose, cfg_stmts, unevaluated,
                                     consumed_calls);
                }
            } else if (is_escaping_lhs(t, fn, *current_slots, current_dmi_this_slot)) {
                eval_lhs_subexprs(t, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls);
            } else {
                eval_stmt(t, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
            }
        };
        eval_side(t0, s0);
        eval_side(t1, s1);

        if (s0 && s1) {
            swap_tracked_slots(s0, s1, fn, state);
        } else if (s0) {
            const SourceLocation loc =
                (t0 && t0->getBeginLoc().isValid()) ? t0->getBeginLoc() : call_loc;
            escape_and_reset_swapped_slot(s0, t0, loc, state, diagnose);
        } else if (s1) {
            const SourceLocation loc =
                (t1 && t1->getBeginLoc().isValid()) ? t1->getBeginLoc() : call_loc;
            escape_and_reset_swapped_slot(s1, t1, loc, state, diagnose);
        }
    }

    void eval_swap_call(const CallExpr* call,
                        const SwapCallInfo& swap_info,
                        const FunctionDecl* fn,
                        CfgState& state,
                        bool diagnose,
                        const llvm::DenseSet<const Stmt*>& cfg_stmts,
                        const llvm::DenseSet<const Stmt*>& unevaluated,
                        const llvm::DenseSet<const CallExpr*>& consumed_calls) {
        const Expr* t0 = swap_info.is_iter_swap
                             ? extract_iter_swap_target(swap_info.arg0, fn, state, diagnose,
                                                        cfg_stmts, unevaluated, consumed_calls)
                             : swap_info.arg0;
        const Expr* t1 = swap_info.is_iter_swap
                             ? extract_iter_swap_target(swap_info.arg1, fn, state, diagnose,
                                                        cfg_stmts, unevaluated, consumed_calls)
                             : swap_info.arg1;
        eval_swap_operands(t0, t1, call->getBeginLoc(), fn, state, diagnose, cfg_stmts, unevaluated,
                           consumed_calls);
    }

    // Evaluate a statement/expression in CFG order.
    // `is_root` is true for the top-level CFGStmt being evaluated; subexpressions that are
    // themselves in `cfg_stmts` were already evaluated by the CFG and are not re-evaluated.
    void eval_stmt(const Stmt* s,
                   const FunctionDecl* fn,
                   CfgState& state,
                   bool diagnose,
                   const llvm::DenseSet<const Stmt*>& cfg_stmts,
                   const llvm::DenseSet<const Stmt*>& unevaluated,
                   const llvm::DenseSet<const CallExpr*>& consumed_calls,
                   bool is_root,
                   bool in_comparison = false) {
        if (!s || unevaluated.count(s)) return;
        if (!is_root && cfg_stmts.count(s)) return;

        // Do not descend into nested lambda bodies; RecursiveASTVisitor analyzes them separately.
        if (const auto* lam = dyn_cast<LambdaExpr>(s)) {
            auto cap_it = lam->capture_begin();
            auto init_it = lam->capture_init_begin();
            for (; cap_it != lam->capture_end() && init_it != lam->capture_init_end();
                 ++cap_it, ++init_it) {
                const LambdaCapture& cap = *cap_it;
                const Expr* init = *init_it;
                if (!init) continue;
                if (cap.capturesVariable() && cap.getCaptureKind() == LCK_ByRef) {
                    // Capturing a local resource by reference does not transfer ownership and
                    // does not read the handle value yet (matching `int& r = fd;`).
                    if (!resolve_direct_slot(init, fn)) {
                        eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                                  false);
                    }
                    if (!init->getType().isConstQualified()) {
                        invalidate_bool_guards_in_lvalue(init, fn, state, /*mark_aliased=*/true);
                    }
                    continue;
                }
                eval_release_arg(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls);
                if (const Slot* slot = resolve_result_slot(init, fn, &state)) {
                    escape_slot(slot, init->getBeginLoc(), state, diagnose);
                } else {
                    escape_return_expr(init, fn, state, diagnose);
                }
            }
            return;
        }

        if (const auto* ne = dyn_cast<CXXNewExpr>(s)) {
            if (const Expr* init = ne->getInitializer()) {
                eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
                escape_return_expr(init, fn, state, diagnose);
                retire_consumed_init_obj_slots(init, fn, state);
            }
            for (const Expr* arg : ne->placement_arguments()) {
                eval_stmt(arg, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
            }
            if (const Expr* arr_sz = ne->getArraySize().value_or(nullptr)) {
                eval_stmt(arr_sz, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                          false);
            }
            return;
        }

        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
            for (const Decl* d : ds->decls()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) continue;
                if (!is_local_tracked_var(vd, fn)) {
                    const Expr* init = vd->getInit();
                    if (is_local_ref_var(vd, fn)) {
                        if (init && !resolve_direct_slot(init, fn)) {
                            eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated,
                                      consumed_calls, false);
                        }
                    }
                    if (init && vd->getType()->isReferenceType() &&
                        !vd->getType().getNonReferenceType().isConstQualified()) {
                        invalidate_bool_guards_in_lvalue(init, fn, state, /*mark_aliased=*/true);
                    }
                    continue;
                }
                const Slot* dst = current_slots->get_root(vd);
                const Expr* init = vd->getInit();
                if (init) {
                    if (!resolve_direct_slot(init, fn, &state)) {
                        eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated,
                                  consumed_calls, false);
                    }
                    assign_to_slot(dst, init, vd->getLocation(), fn, state, diagnose, true);
                } else {
                    state.vars[dst] = ResourceValue::unowned();
                }
                if (const CXXRecordDecl* rec =
                        vd->getType().getNonReferenceType()->getAsCXXRecordDecl();
                    rec && is_raii_class(rec) && !rec->isLambda()) {
                    llvm::SmallVector<const Slot*, 2> guarded;
                    collect_lambda_releases_in_record(rec, guarded);
                    if (!guarded.empty()) {
                        std::sort(guarded.begin(), guarded.end(), CfgState::slot_less);
                        state.raii_guards[vd] = std::move(guarded);
                    }
                }
            }
            return;
        }

        if (const auto* ret = dyn_cast<ReturnStmt>(s)) {
            if (const Expr* rv = ret->getRetValue()) {
                // Evaluate inner side effects first (e.g., `return read(fd, ...);`).
                eval_stmt(rv, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false,
                          false);
                // If Clang applies NRVO to the returned local variable, the copy/move constructor
                // is elided and the variable itself escapes directly into the caller's return slot.
                if (const VarDecl* nrvo = ret->getNRVOCandidate();
                    nrvo && nrvo->isNRVOVariable() && is_local_tracked_var(nrvo, fn)) {
                    escape_slot(current_slots->get_root(nrvo), rv->getBeginLoc(), state, diagnose);
                }
                // Escape directly returned handles / wrapper-constructed return values.
                escape_return_expr(rv, fn, state, diagnose);
            }
            return;
        }

        // Assignment `lhs = rhs`
        if (const auto* bin = dyn_cast<BinaryOperator>(s)) {
            if (bin->getOpcode() == BO_Assign) {
                const Expr* lhs = bin->getLHS();
                const Expr* rhs = bin->getRHS();

                // Evaluate RHS first (skipping direct bare/member slot to avoid duplicate UAC).
                const Slot* rhs_slot = resolve_direct_slot(rhs, fn, &state);
                if (!rhs_slot) {
                    eval_stmt(rhs, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }

                if (const Slot* dst = resolve_result_slot(lhs, fn, &state, lhs->isLValue());
                    dst && !dst->is_exchange_result()) {
                    if (!resolve_direct_slot(lhs, fn)) {
                        eval_release_arg(lhs, fn, state, diagnose, cfg_stmts, unevaluated,
                                         consumed_calls);
                    }
                    assign_to_slot(dst, rhs, bin->getOperatorLoc(), fn, state, diagnose, false);
                    if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(bin)) {
                        escape_slot(dst, bin->getBeginLoc(), state, diagnose);
                    }
                } else {
                    // Evaluate LHS subexpressions (e.g., `arr[i]` or `*ptr`).
                    eval_lhs_subexprs(lhs, fn, state, diagnose, cfg_stmts, unevaluated,
                                      consumed_calls);
                    invalidate_bool_guards_in_lvalue(lhs, fn, state);
                    if (is_escaping_lhs(lhs, fn, *current_slots, current_dmi_this_slot)) {
                        escape_lambda_releases_in_expr(rhs, state);
                        if (is_expr_guard_preserving_for_lhs(rhs, lhs, context, fn, current_slots,
                                                             &state, current_dmi_this_slot)) {
                            if (rhs_slot) {
                                escape_slot(rhs_slot, rhs->getBeginLoc(), state, diagnose);
                            } else {
                                escape_return_expr(rhs, fn, state, diagnose);
                            }
                        } else if (rhs_slot) {
                            check_use_after_close(rhs_slot, rhs->getBeginLoc(), state, diagnose);
                        }
                    } else if (rhs_slot) {
                        check_use_after_close(rhs_slot, rhs->getBeginLoc(), state, diagnose);
                    }
                }
                return;
            }

            if (bin->isCompoundAssignmentOp()) {
                eval_stmt(bin->getRHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, false);
                eval_stmt(bin->getLHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, false);
                if (!is_identity_compound_assign(bin)) {
                    mutate_lvalue_expr(bin->getLHS(), bin->getOperatorLoc(),
                                       /*postfix_expr=*/nullptr, /*postfix_consumed=*/false,
                                       /*whole_slot_only=*/false, fn, state, diagnose);
                }
                return;
            }

            if (bin->getOpcode() == BO_Comma) {
                if (current_release_arg_commas && current_release_arg_commas->count(bin)) {
                    eval_stmt(bin->getLHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                              consumed_calls, false);
                    eval_release_arg(bin->getRHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                                     consumed_calls);
                    return;
                }
                eval_stmt(bin->getLHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, in_comparison);
                eval_stmt(bin->getRHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, in_comparison);
                return;
            }

            const bool is_cmp = bin->isComparisonOp() || bin->isLogicalOp();
            eval_stmt(bin->getLHS(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false, is_cmp);
            if (bin->isLogicalOp()) {
                bool lhs_val = false;
                if (eval_const_bool_cond(bin->getLHS(), context, lhs_val)) {
                    const bool rhs_executed = (bin->getOpcode() == BO_LAnd) ? lhs_val : !lhs_val;
                    if (rhs_executed) {
                        eval_stmt(bin->getRHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                                  consumed_calls, false, is_cmp);
                    }
                    return;
                }
                if (in_inline_eval) {
                    const bool rhs_on_true = (bin->getOpcode() == BO_LAnd);
                    CfgState rhs_state = state;
                    refine_cond_branch(bin->getLHS(), rhs_on_true, fn, rhs_state, false);
                    eval_stmt(bin->getRHS(), fn, rhs_state, diagnose, cfg_stmts, unevaluated,
                              consumed_calls, false, is_cmp);
                    CfgState sc_state = state;
                    refine_cond_branch(bin->getLHS(), !rhs_on_true, fn, sc_state, false);
                    state = std::move(rhs_state);
                    state.join_from(sc_state);
                    return;
                }
            }
            eval_stmt(bin->getRHS(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false, is_cmp);
            return;
        }

        // Overloaded `operator=` for custom handle structs / trivial aggregates
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(s);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            const Expr* lhs = op->getArg(0);
            const Expr* rhs = op->getArg(1);
            const auto* assign_md = dyn_cast_or_null<CXXMethodDecl>(op->getDirectCallee());
            const bool is_user_copy_or_move_assign =
                assign_md &&
                (assign_md->isCopyAssignmentOperator() || assign_md->isMoveAssignmentOperator()) &&
                !is_raii_class(assign_md->getParent()) &&
                !is_fieldwise_identity_copy_or_move_assign(assign_md);
            const Slot* rhs_slot = resolve_direct_slot(rhs, fn, &state);
            if (!rhs_slot) {
                eval_stmt(rhs, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
            }
            if (const Slot* dst = resolve_result_slot(lhs, fn, &state, lhs->isLValue());
                dst && !dst->is_exchange_result()) {
                if (!resolve_direct_slot(lhs, fn)) {
                    eval_release_arg(lhs, fn, state, diagnose, cfg_stmts, unevaluated,
                                     consumed_calls);
                }
                const bool dst_has_subs = !state.slots_with_prefix(dst, /*strict=*/true).empty();
                bool rhs_has_subs = false;
                if (is_user_copy_or_move_assign) {
                    if (rhs_slot && !state.slots_with_prefix(rhs_slot, /*strict=*/true).empty()) {
                        rhs_has_subs = true;
                    } else if (!compute_rhs(rhs, fn, state).has_resource &&
                               is_trackable_aggregate_type(dst->type)) {
                        llvm::SmallVector<FieldStep, 4> tmp_prefix;
                        llvm::SmallVector<SubSlotRhs, 4> tmp_subs;
                        if (collect_aggregate_rhs(rhs, fn, state, tmp_prefix, tmp_subs) &&
                            !tmp_subs.empty()) {
                            rhs_has_subs = true;
                        }
                    }
                }
                if (is_user_copy_or_move_assign && (dst_has_subs || rhs_has_subs)) {
                    // Do not blindly fieldwise-alias tracked sub-slots across a user-provided
                    // copy/move assignment operator (which may close, dup, or null fields).
                    escape_slot_if_open(dst, state);
                    drop_old_sub_slots(dst, op->getOperatorLoc(), state, diagnose,
                                       /*is_init=*/true);
                    if (assign_md->isMoveAssignmentOperator()) {
                        if (rhs_slot) {
                            escape_slot_if_open(rhs_slot, state);
                            state.erase_bool_guards_under(rhs_slot);
                        } else {
                            escape_return_expr(rhs, fn, state, diagnose);
                        }
                    }
                } else {
                    assign_to_slot(dst, rhs, op->getOperatorLoc(), fn, state, diagnose, false);
                    if (is_user_copy_or_move_assign && assign_md->isMoveAssignmentOperator() &&
                        rhs_slot) {
                        state.erase_bool_guards_under(rhs_slot);
                    }
                }
                if (const CXXRecordDecl* dst_rec =
                        !dst->type.isNull() ? dst->type->getAsCXXRecordDecl() : nullptr;
                    dst_rec && is_raii_class(dst_rec) && !dst_rec->isLambda()) {
                    escape_lambda_releases_in_expr(rhs, state);
                }
                if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(op)) {
                    escape_slot(dst, op->getBeginLoc(), state, diagnose);
                }
            } else {
                eval_lhs_subexprs(lhs, fn, state, diagnose, cfg_stmts, unevaluated,
                                  consumed_calls);
                invalidate_bool_guards_in_lvalue(lhs, fn, state);
                if (is_escaping_lhs(lhs, fn, *current_slots, current_dmi_this_slot)) {
                    escape_lambda_releases_in_expr(rhs, state);
                    if (rhs_slot) escape_slot(rhs_slot, rhs->getBeginLoc(), state, diagnose);
                    else escape_return_expr(rhs, fn, state, diagnose);
                } else if (rhs_slot) {
                    check_use_after_close(rhs_slot, rhs->getBeginLoc(), state, diagnose);
                }
            }
            return;
        }

        // Function / method call
        if (const auto* call = dyn_cast<CallExpr>(s)) {
            if (is_std_move_or_forward(call)) {
                const bool wrapper_consumed =
                    !in_comparison && current_consumed_move_wrappers &&
                    current_consumed_move_wrappers->count(call);
                eval_stmt(call->getArg(0), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, /*in_comparison=*/!wrapper_consumed);
                return;
            }
            if (is_std_exchange(call)) {
                eval_std_exchange(call, fn, state, diagnose, cfg_stmts, unevaluated,
                                  consumed_calls);
                return;
            }
            if (is_std_addressof(call)) {
                const Expr* arg0 = call->getArg(0);
                eval_release_arg(arg0, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls);
                if (!arg0->getType().isConstQualified()) {
                    invalidate_bool_guards_in_lvalue(arg0, fn, state, /*mark_aliased=*/true);
                }
                return;
            }
            SwapCallInfo swap_info;
            if (classify_swap_call(call, swap_info)) {
                eval_swap_call(call, swap_info, fn, state, diagnose, cfg_stmts, unevaluated,
                               consumed_calls);
                return;
            }

            const FunctionDecl* callee = call->getDirectCallee();
            const unsigned offset = callee ? call_arg_offset(call, callee) : 0;

            const LambdaCaptureSummary* direct_lam_call_sum = find_lambda_call_summary(call);
            const bool is_direct_lam_mcall =
                direct_lam_call_sum && isa<CXXMemberCallExpr>(call);
            const bool is_direct_lam_opcall =
                direct_lam_call_sum && isa<CXXOperatorCallExpr>(call);

            // Evaluate callee expression (for indirect calls / member receiver).
            const bool persist_bool_alias = call_may_persist_bool_alias(call, callee);
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                eval_stmt(mcall->getImplicitObjectArgument(), fn, state, diagnose, cfg_stmts,
                          unevaluated, consumed_calls, false);
                if (is_direct_lam_mcall) {
                    for (const Slot* s : direct_lam_call_sum->ref_releasing_slots) {
                        escape_slot_if_open(s, state);
                    }
                } else {
                    escape_lambda_releases_in_expr(mcall->getImplicitObjectArgument(), state);
                    if (const CXXMethodDecl* md = mcall->getMethodDecl();
                        md && !md->isConst() && !md->isStatic()) {
                        invalidate_bool_guards_in_lvalue(mcall->getImplicitObjectArgument(), fn,
                                                         state, persist_bool_alias);
                    }
                }
            } else if (!callee) {
                eval_stmt(call->getCallee(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false);
            }
            if (const auto* op_call = dyn_cast<CXXOperatorCallExpr>(call);
                op_call && !is_direct_lam_opcall && op_call->getNumArgs() >= 1) {
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                    md && !md->isConst() && !md->isStatic()) {
                    invalidate_bool_guards_in_lvalue(op_call->getArg(0), fn, state,
                                                     persist_bool_alias);
                }
            }

            // Invoking a lambda (including `cleanup()` / `[&fd]{ close(fd); }()`) or handing a
            // releasing lambda to a helper/callback/defer function may release its captured vars.
            for (unsigned a = 0; a < call->getNumArgs(); ++a) {
                if (a == 0 && is_direct_lam_opcall) {
                    for (const Slot* s : direct_lam_call_sum->ref_releasing_slots) {
                        escape_slot_if_open(s, state);
                    }
                } else {
                    escape_lambda_releases_in_expr(call->getArg(a), state);
                }
            }
            if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(call)) {
                if (const LambdaCaptureSummary* sum = find_lambda_call_summary(call)) {
                    for (const Slot* s : sum->ref_returned_slots) {
                        escape_slot(s, call->getBeginLoc(), state, diagnose);
                    }
                }
            }

            // Track which argument indices receive special lifecycle treatment.
            llvm::SmallVector<bool, 8> handled_arg(call->getNumArgs(), false);

            // Built-in releasers (`close`, `fclose`, `pclose`, `closedir`, `dlclose`).
            if (callee && call->getNumArgs() >= 1) {
                const llvm::StringRef rel_kind = builtin_release_kind(callee);
                if (!rel_kind.empty()) {
                    const Expr* arg0 = call->getArg(0);
                    eval_release_arg(arg0, fn, state, diagnose, cfg_stmts, unevaluated,
                                     consumed_calls);
                    handle_release(arg0, rel_kind, call->getBeginLoc(), fn, state, diagnose);
                    handled_arg[0] = true;
                }
            }

            // Built-in `fdopen(fd, mode)` / `fdopendir(fd)` conditionally adopt arg 0 (`fd`):
            // ownership transfers to the returned wrapper only when it succeeds (non-null).
            if (callee && is_fd_taking_wrapper(callee) && call->getNumArgs() >= 1) {
                const Expr* arg0 = call->getArg(0);
                eval_release_arg(arg0, fn, state, diagnose, cfg_stmts, unevaluated,
                                 consumed_calls);
                bool needs_temp_slot = false;
                if (const Slot* fd_slot =
                        resolve_existing_adopted_fd_slot(arg0, fn, state, needs_temp_slot)) {
                    check_use_after_close(fd_slot, arg0->getBeginLoc(), state, diagnose);
                } else if (needs_temp_slot && consumed_calls.count(call)) {
                    const Expr* temp_loc_expr =
                        current_inline_eval_expr ? current_inline_eval_expr : arg0;
                    const Slot* temp_slot =
                        current_slots->get_temp_fd(call, temp_loc_expr, context.IntTy);
                    if (state.get_slot(temp_slot).may_be_open() && diagnose) {
                        emit_slot(temp_slot->temp_expr->getBeginLoc(), DiagKind::Leak, kDiagLeak,
                                  temp_slot);
                    }
                    state.invalidate_adoptions_for(temp_slot);
                    state.invalidate_pending_rebinds_for(temp_slot);
                    state.break_aliases_for(temp_slot);
                    state.invalidate_guards_for(temp_slot);
                    state.vars[temp_slot] = ResourceValue::open("fd", context.IntTy);
                }
                handled_arg[0] = true;
            }

            // Built-in `dup2(src, dst)` / `dup3(src, dst, flags)` replace destination descriptor
            // arg 1 on success (atomically closing any prior fd in dst) and preserve dst on failure.
            if (callee && is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
                // Evaluate arg 0 (src) first so dup2(fd, fd) after close(fd) still reports UAC.
                eval_stmt(call->getArg(0), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false);
                if (const Slot* src_cslot = find_const_fd_slot_for_expr(call->getArg(0))) {
                    check_use_after_close(src_cslot, call->getArg(0)->getBeginLoc(), state,
                                          diagnose);
                }
                handled_arg[0] = true;

                const Expr* arg1 = call->getArg(1);
                const Slot* dst_slot = nullptr;
                int64_t cval = 0;
                if (eval_int_const(arg1, cval)) {
                    handled_arg[1] = true;
                    int64_t src_cval = 0;
                    const bool same_const_fd =
                        eval_int_const(call->getArg(0), src_cval) && src_cval == cval;
                    // Track nonstandard constant destinations (>= 3) via a synthetic constant-fd
                    // slot; stdio descriptors 0..2 and no-op self-dup remain exempt.
                    if (cval >= 3 && !same_const_fd) {
                        dst_slot = current_slots->get_const_fd(cval, context.IntTy);
                    }
                } else {
                    eval_release_arg(arg1, fn, state, diagnose, cfg_stmts, unevaluated,
                                     consumed_calls);
                    handled_arg[1] = true;
                    dst_slot = resolve_result_slot(arg1, fn, &state);
                }
                if (dst_slot && !is_same_dup_target(call, fn, state, dst_slot)) {
                    const auto saved = capture_group_states(dst_slot, state);
                    state.invalidate_guards_for(dst_slot);
                    state.invalidate_pending_rebinds_for(dst_slot);
                    const auto group = state.alias_group(dst_slot);
                    bool any_open = false;
                    for (const Slot* m : group) {
                        if (state.get_slot(m).may_be_open()) any_open = true;
                    }
                    if (any_open) {
                        for (const Slot* m : group) {
                            auto it = state.vars.find(m);
                            if (it != state.vars.end()) {
                                it->second.bits = static_cast<uint8_t>(
                                    it->second.bits & ~ResourceValue::BitClosed);
                                if (it->second.bits == 0) {
                                    it->second.bits = ResourceValue::BitEscaped;
                                }
                                if (it->second.kind.empty()) it->second.kind = "fd";
                            }
                        }
                    } else if (is_borrowed_param_slot(dst_slot, state)) {
                        for (const Slot* m : group) {
                            auto it = state.vars.find(m);
                            if (it != state.vars.end()) {
                                if (it->second.may_be_closed()) {
                                    it->second.bits = static_cast<uint8_t>(
                                        (it->second.bits & ~ResourceValue::BitClosed) |
                                        ResourceValue::BitUnowned);
                                }
                                if (it->second.kind.empty()) it->second.kind = "fd";
                            }
                        }
                    } else {
                        for (const Slot* m : group) {
                            if (m == dst_slot) {
                                state.vars[m] = ResourceValue::open("fd", context.IntTy);
                            } else {
                                state.vars[m] = ResourceValue::escaped("fd");
                            }
                        }
                    }
                    state.pending_rebinds[dst_slot] = PendingRebindInfo{
                        dst_slot, RebindFailureAction::RestoreTarget, saved, {},
                        /*direct_call=*/true, /*overwritten_slot=*/nullptr, SourceLocation()};
                }
            }

            // Built-in `signalfd(fd, mask, flags)`:
            // - `fd == -1` (or a nonconstant local that may be unowned/-1) creates a new fd.
            // - An existing open/borrowed `fd` reconfigures it in place and preserves `fd` on
            //   failure.
            const Slot* sfd_slot = nullptr;
            const SignalfdMode sfd_mode =
                (callee && is_signalfd_fn(callee))
                    ? classify_signalfd_call(call, fn, state, sfd_slot)
                    : SignalfdMode::None;
            if ((sfd_mode == SignalfdMode::ReconfigSlot ||
                 sfd_mode == SignalfdMode::MaybeAcquireReconfigSlot) &&
                sfd_slot) {
                const Expr* arg0 = call->getArg(0);
                eval_release_arg(arg0, fn, state, diagnose, cfg_stmts, unevaluated,
                                 consumed_calls);
                handled_arg[0] = true;
                check_use_after_close(sfd_slot, arg0->getBeginLoc(), state, diagnose);
                if (sfd_mode == SignalfdMode::MaybeAcquireReconfigSlot ||
                    state.get_slot(sfd_slot).bits != ResourceValue::BitClosed) {
                    const auto saved = capture_group_states(sfd_slot, state);
                    llvm::SmallVector<const Slot*, 2> saved_deps;
                    if (auto dep_it = state.open_alias_deps.find(sfd_slot);
                        dep_it != state.open_alias_deps.end()) {
                        saved_deps = dep_it->second;
                    }
                    state.invalidate_pending_rebinds_for(sfd_slot);
                    for (const Slot* m : state.alias_group(sfd_slot)) {
                        auto it = state.vars.find(m);
                        if (it != state.vars.end() && it->second.kind.empty()) {
                            it->second.kind = "fd";
                        }
                    }
                    state.pending_rebinds[sfd_slot] = PendingRebindInfo{
                        sfd_slot, RebindFailureAction::RestoreTarget, saved, saved_deps,
                        /*direct_call=*/true, /*overwritten_slot=*/nullptr, SourceLocation()};
                }
            }

            // Built-in `freopen(path, mode, stream)` reopens arg 2 (`stream`, must be FILE) in
            // place, returning `stream` on success and closing `stream` on failure.
            if (callee && is_freopen_fn(callee) && call->getNumArgs() >= 3) {
                const Expr* arg2 = call->getArg(2);
                eval_release_arg(arg2, fn, state, diagnose, cfg_stmts, unevaluated,
                                 consumed_calls);
                handled_arg[2] = true;
                if (const Slot* stream_slot = resolve_result_slot(arg2, fn, &state)) {
                    const ResourceValue rv = state.get_slot(stream_slot);
                    if (rv.may_be_closed()) {
                        check_use_after_close(stream_slot, arg2->getBeginLoc(), state, diagnose);
                    } else if (!rv.kind.empty() && rv.kind != "FILE") {
                        if (diagnose) {
                            emit_slot(call->getBeginLoc(), DiagKind::Mismatch, kDiagMismatch,
                                      stream_slot);
                        }
                    }
                    if (rv.bits != ResourceValue::BitClosed) {
                        // freopen closes any underlying fd adopted via fdopen (even on failure)
                        // and disassociates the stream from that old descriptor.
                        bool adopted_already_closed = false;
                        llvm::SmallVector<std::pair<const Slot*, bool>, 2> adopted_to_close;
                        for (const Slot* m : state.alias_group(stream_slot)) {
                            if (auto it = state.adopted_from.find(m);
                                it != state.adopted_from.end()) {
                                if (it->second.src_closed) adopted_already_closed = true;
                                if (it->second.src_fd) {
                                    adopted_to_close.push_back(
                                        {it->second.src_fd, it->second.confirmed});
                                }
                                state.adopted_from.erase(it);
                            }
                        }
                        if (adopted_already_closed && diagnose) {
                            emit_slot(call->getBeginLoc(), DiagKind::DoubleRelease,
                                      kDiagDoubleRelease, stream_slot);
                        }
                        for (const auto& [src_fd, confirmed] : adopted_to_close) {
                            close_adopted_fd_group(src_fd, confirmed, state);
                        }

                        const auto saved = capture_group_states(stream_slot, state);
                        state.invalidate_guards_for(stream_slot);
                        state.invalidate_pending_rebinds_for(stream_slot);
                        for (const Slot* m : state.alias_group(stream_slot)) {
                            auto it = state.vars.find(m);
                            if (it != state.vars.end()) {
                                if (it->second.may_be_open() && it->second.may_be_closed()) {
                                    it->second.bits = static_cast<uint8_t>(
                                        it->second.bits & ~ResourceValue::BitClosed);
                                }
                                if (!it->second.kind.empty() || it->second.may_be_open()) {
                                    it->second.kind = "FILE";
                                }
                            }
                        }
                        state.pending_rebinds[stream_slot] = PendingRebindInfo{
                            stream_slot, RebindFailureAction::CloseTarget, saved, {},
                            /*direct_call=*/true, /*overwritten_slot=*/nullptr, SourceLocation()};
                    }
                } else if (diagnose) {
                    const RhsInfo rhs = compute_rhs(arg2, fn, state);
                    if (rhs.has_resource && !rhs.value.kind.empty() && rhs.value.kind != "FILE") {
                        emit(call->getBeginLoc(), DiagKind::Mismatch, kDiagMismatch,
                             call->getBeginLoc());
                    }
                }
            }

            // User-extensible parameter annotations: release, escape, out-param acquire.
            if (callee) {
                for (unsigned p = 0;
                     p < callee->getNumParams() && (p + offset) < call->getNumArgs(); ++p) {
                    const unsigned a = p + offset;
                    if (handled_arg[a]) continue;
                    const Expr* arg = call->getArg(a);
                    const ParmVarDecl* param = callee->getParamDecl(p);

                    const llvm::StringRef rel_ann = find_param_annotation(callee, p, kReleasePrefix);
                    if (!rel_ann.empty()) {
                        eval_release_arg(arg, fn, state, diagnose, cfg_stmts, unevaluated,
                                         consumed_calls);
                        handle_release(arg, rel_ann, call->getBeginLoc(), fn, state, diagnose);
                        handled_arg[a] = true;
                        continue;
                    }

                    const llvm::StringRef esc_ann = find_param_annotation(callee, p, kEscapePrefix);
                    if (!esc_ann.empty()) {
                        eval_release_arg(arg, fn, state, diagnose, cfg_stmts, unevaluated,
                                         consumed_calls);
                        if (const Slot* slot = resolve_result_slot(arg, fn, &state)) {
                            check_use_after_close(slot, arg->getBeginLoc(), state, diagnose);
                            const ResourceValue rv = state.get_slot(slot);
                            if (esc_ann.empty() || rv.kind.empty() || rv.kind == esc_ann) {
                                escape_slot(slot, arg->getBeginLoc(), state, diagnose);
                            }
                        } else {
                            escape_return_expr(arg, fn, state, diagnose);
                        }
                        handled_arg[a] = true;
                        continue;
                    }

                    const llvm::StringRef acq_ann = find_param_annotation(callee, p, kAcquirePrefix);
                    if (!acq_ann.empty()) {
                        if (const Slot* slot = extract_out_param_slot(arg, param, fn)) {
                            drop_old_sub_slots(slot, call->getBeginLoc(), state, diagnose, false);
                            if (!state.transfer_open_to_surviving_alias(slot)) {
                                if (state.get_slot(slot).may_be_open() && diagnose) {
                                    emit_slot(call->getBeginLoc(), DiagKind::Overwrite,
                                              kDiagOverwrite, slot);
                                }
                            }
                            state.invalidate_adoptions_for(slot);
                            state.invalidate_pending_rebinds_for(slot);
                            state.break_aliases_for(slot);
                            state.invalidate_guards_for(slot);
                            state.erase_bool_guards_under(slot);
                            state.vars[slot] = ResourceValue::open(acq_ann, slot->type);
                            handled_arg[a] = true;
                            continue;
                        }
                    }
                }
            }

            // Check if this call is a mutating overloaded compound assignment or inc/dec
            // operator on a non-RAII whole-slot handle (e.g. custom handle struct or enum).
            const CXXOperatorCallExpr* mutating_op_call = nullptr;
            bool op_is_postfix = false;
            bool op_is_escaped_cond = false;
            bool op_is_consumed = false;
            if (const auto* op_call = dyn_cast<CXXOperatorCallExpr>(call);
                op_call && !is_direct_lam_opcall && op_call->getNumArgs() >= 1 && !handled_arg[0]) {
                const OverloadedOperatorKind ok = op_call->getOperator();
                const bool is_compound_op = op_call->isAssignmentOp() && ok != OO_Equal;
                const bool is_inc_dec_op = (ok == OO_PlusPlus || ok == OO_MinusMinus);
                if (is_compound_op || is_inc_dec_op) {
                    bool mutates_arg0 = false;
                    if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee)) {
                        mutates_arg0 =
                            !md->isConst() && !md->isStatic() && !is_raii_class(md->getParent());
                    } else if (callee && callee->getNumParams() >= 1) {
                        const QualType p0 = callee->getParamDecl(0)->getType();
                        mutates_arg0 =
                            p0->isLValueReferenceType() &&
                            !p0.getNonReferenceType().isConstQualified() &&
                            !is_raii_class(p0.getNonReferenceType()->getAsCXXRecordDecl());
                    }
                    if (mutates_arg0) {
                        mutating_op_call = op_call;
                        const Expr* arg0 = op_call->getArg(0);
                        op_is_postfix = is_inc_dec_op && op_call->getNumArgs() == 2;
                        op_is_escaped_cond = op_is_postfix && current_escaped_cond_exprs &&
                                             current_escaped_cond_exprs->count(op_call);
                        const bool returns_same_type =
                            op_is_postfix && !op_call->getType().isNull() &&
                            !arg0->getType().isNull() &&
                            op_call->getType()
                                    .getNonReferenceType()
                                    .getCanonicalType()
                                    .getUnqualifiedType() == arg0->getType()
                                                                 .getNonReferenceType()
                                                                 .getCanonicalType()
                                                                 .getUnqualifiedType();
                        op_is_consumed =
                            returns_same_type &&
                            (op_is_escaped_cond ||
                             (current_consumed_inits && current_consumed_inits->count(op_call)));
                    }
                }
            }

            // Evaluate remaining regular arguments (checking for use-after-close!).
            const FunctionProtoType* indirect_fpt = nullptr;
            if (!callee) {
                QualType cty = call->getCallee()->getType();
                if (!cty.isNull()) {
                    if (cty->isPointerType()) cty = cty->getPointeeType();
                    indirect_fpt = cty->getAs<FunctionProtoType>();
                }
            }
            for (unsigned a = 0; a < call->getNumArgs(); ++a) {
                if (handled_arg[a]) continue;
                const Expr* arg = call->getArg(a);
                if (a == 0 && mutating_op_call && op_is_consumed) {
                    if (!resolve_direct_slot(arg, fn)) {
                        eval_release_arg(arg, fn, state, diagnose, cfg_stmts, unevaluated,
                                         consumed_calls);
                    }
                    continue;
                }
                QualType param_ty;
                if (callee && a >= offset && (a - offset) < callee->getNumParams()) {
                    param_ty = callee->getParamDecl(a - offset)->getType();
                } else if (indirect_fpt && a < indirect_fpt->getNumParams()) {
                    param_ty = indirect_fpt->getParamType(a);
                }
                // Passing `&v` / `&h.fd` to a non-const pointer param may be an unannotated
                // out-param; do not report use-after-close on `&v`.
                if (const auto* un = dyn_cast<UnaryOperator>(strip_wrappers(arg));
                    un && un->getOpcode() == UO_AddrOf) {
                    const bool is_const_ptr_param = !param_ty.isNull() &&
                                                    param_ty->isPointerType() &&
                                                    param_ty->getPointeeType().isConstQualified();
                    if (!is_const_ptr_param && !un->getSubExpr()->getType().isConstQualified()) {
                        invalidate_bool_guards_in_lvalue(un->getSubExpr(), fn, state,
                                                         persist_bool_alias);
                    }
                    if (resolve_direct_slot(un->getSubExpr(), fn)) continue;
                }
                eval_stmt(arg, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
                if (!param_ty.isNull()) {
                    if (param_ty->isReferenceType() &&
                        !param_ty.getNonReferenceType().isConstQualified()) {
                        invalidate_bool_guards_in_lvalue(arg, fn, state, persist_bool_alias);
                    }
                } else if (!callee && !indirect_fpt && arg->isGLValue() &&
                           !arg->getType().isConstQualified()) {
                    invalidate_bool_guards_in_lvalue(arg, fn, state, persist_bool_alias);
                }
                if (const Slot* ex = resolve_result_slot(arg, fn, &state);
                    ex && ex->is_exchange_result()) {
                    check_use_after_close(ex, arg->getBeginLoc(), state, diagnose);
                } else if (const auto* ctor =
                               dyn_cast_or_null<CXXConstructExpr>(strip_wrappers(arg));
                           ctor && ctor->getNumArgs() == 1) {
                    const CXXConstructorDecl* cdecl = ctor->getConstructor();
                    if (cdecl && !is_raii_class(cdecl->getParent()) &&
                        is_fieldwise_identity_copy_or_move_ctor(cdecl)) {
                        if (const Slot* direct_slot = resolve_direct_slot(ctor->getArg(0), fn)) {
                            const Expr* leaf = strip_wrappers(ctor->getArg(0));
                            check_use_after_close(
                                direct_slot,
                                (leaf && leaf->getBeginLoc().isValid()) ? leaf->getBeginLoc()
                                                                        : arg->getBeginLoc(),
                                state, diagnose);
                        }
                    }
                }
            }

            if (mutating_op_call) {
                if (op_is_postfix) {
                    clear_exchange_slot(mutating_op_call, state);
                }
                mutate_lvalue_expr(mutating_op_call->getArg(0), mutating_op_call->getOperatorLoc(),
                                   op_is_consumed ? mutating_op_call : nullptr, op_is_consumed,
                                   /*whole_slot_only=*/true, fn, state, diagnose);
                if (op_is_escaped_cond) {
                    if (const Slot* ex_root = current_slots->find_exchange_slot(mutating_op_call)) {
                        escape_slot(ex_root, mutating_op_call->getBeginLoc(), state, diagnose);
                    }
                }
            }

            // Check discarded return value of an acquirer call.
            const bool is_discarded_signalfd_acquire =
                sfd_mode == SignalfdMode::Acquire ||
                sfd_mode == SignalfdMode::MaybeAcquireReconfigSlot;
            const bool is_discarded_freopen_temp =
                callee && is_freopen_fn(callee) && call->getNumArgs() >= 3 &&
                !resolve_result_slot(call->getArg(2), fn, &state) &&
                compute_rhs(call->getArg(2), fn, state).has_resource;
            if (callee &&
                (!acquire_return_kind(call, context).empty() || is_discarded_signalfd_acquire ||
                 is_discarded_freopen_temp) &&
                !consumed_calls.count(call)) {
                if (diagnose) {
                    emit(call->getBeginLoc(), DiagKind::Leak, kDiagLeak, call->getBeginLoc());
                }
            }
            if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(call)) {
                if (callee && ((is_freopen_fn(callee) && call->getNumArgs() >= 3) ||
                               (is_dup_replace_fn(callee) && call->getNumArgs() >= 2))) {
                    escape_return_expr(call, fn, state, diagnose);
                }
            }
            return;
        }

        // Constructor call (RAII escape or regular constructor).
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            const bool raii = decl && is_raii_class(decl->getParent());
            const bool is_lambda_copy_or_move = decl && decl->getParent() &&
                                                decl->getParent()->isLambda() &&
                                                decl->isCopyOrMoveConstructor();
            const bool is_identity_copy_or_move =
                decl && !raii && is_fieldwise_identity_copy_or_move_ctor(decl);
            const CtorParamSummary* ctor_summary =
                (!raii && decl && !is_identity_copy_or_move)
                    ? &summarize_ctor_params(decl, ctor_param_cache)
                    : nullptr;
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const Expr* arg = ctor->getArg(i);
                const Slot* direct_slot = resolve_direct_slot(arg, fn);
                if (!is_lambda_copy_or_move) {
                    escape_lambda_releases_in_expr(arg, state);
                }
                if (decl) {
                    const llvm::StringRef rel_ann = find_param_annotation(decl, i, kReleasePrefix);
                    if (!rel_ann.empty()) {
                        eval_release_arg(arg, fn, state, diagnose, cfg_stmts, unevaluated,
                                         consumed_calls);
                        handle_release(arg, rel_ann, ctor->getBeginLoc(), fn, state, diagnose);
                        continue;
                    }
                    const llvm::StringRef esc_ann = find_param_annotation(decl, i, kEscapePrefix);
                    if (!esc_ann.empty()) {
                        eval_release_arg(arg, fn, state, diagnose, cfg_stmts, unevaluated,
                                         consumed_calls);
                        if (const Slot* slot = resolve_result_slot(arg, fn, &state)) {
                            check_use_after_close(slot, arg->getBeginLoc(), state, diagnose);
                            const ResourceValue rv = state.get_slot(slot);
                            if (esc_ann.empty() || rv.kind.empty() || rv.kind == esc_ann) {
                                escape_slot(slot, arg->getBeginLoc(), state, diagnose);
                            }
                        } else {
                            escape_return_expr(arg, fn, state, diagnose);
                        }
                        continue;
                    }
                }
                if (raii || (ctor_summary && ctor_summary->is_param_consumed(i))) {
                    eval_release_arg(arg, fn, state, diagnose, cfg_stmts, unevaluated,
                                     consumed_calls);
                    if (const Slot* slot = resolve_result_slot(arg, fn, &state)) {
                        escape_slot(slot, arg->getBeginLoc(), state, diagnose);
                    } else {
                        escape_return_expr(arg, fn, state, diagnose);
                    }
                } else if (is_identity_copy_or_move && ctor->getNumArgs() == 1 && direct_slot) {
                    if (current_escaped_cond_exprs &&
                        current_escaped_cond_exprs->count(strip_wrappers(arg))) {
                        escape_slot(direct_slot, arg->getBeginLoc(), state, diagnose);
                    }
                    // Copy/move of a non-RAII handle is handled by VarDecl init / assignment.
                    continue;
                } else {
                    eval_stmt(arg, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }
                if (decl && !is_lambda_copy_or_move && !is_identity_copy_or_move &&
                    i < decl->getNumParams()) {
                    const QualType pty = decl->getParamDecl(i)->getType();
                    if (pty->isReferenceType() && !pty.getNonReferenceType().isConstQualified()) {
                        invalidate_bool_guards_in_lvalue(arg, fn, state, /*mark_aliased=*/true);
                    }
                }
            }
            // Evaluate default/explicit member initializers (and their side effects /
            // sibling-field effects) for trivial-empty-body constructors (including defaulted
            // constructors and RAII classes with defaulted constructors).
            const bool has_zero_arg_member_inits =
                decl && !is_identity_copy_or_move && ctor->getNumArgs() == 0 &&
                ctor_has_trivial_empty_body(decl) &&
                decl->getDefinition() &&
                !cast<CXXConstructorDecl>(decl->getDefinition())->inits().empty();
            if (decl && !is_identity_copy_or_move &&
                (ctor_has_default_member_inits(decl) || has_zero_arg_member_inits)) {
                clear_init_obj_slot(ctor, state);
                const Slot* obj_slot =
                    current_slots->get_init_obj_slot(ctor, {}, ctor->getType());
                state.vars.try_emplace(obj_slot, ResourceValue::unowned());
                const SourceLocation use_loc = ctor->getBeginLoc();
                eval_ctor_member_inits_into(decl, ctor, obj_slot, fn, state, diagnose, use_loc);
                const llvm::SmallVector<const FieldDecl*, 2>* consumed_fields = nullptr;
                if (current_consumed_ctor_fields) {
                    if (auto it = current_consumed_ctor_fields->find(ctor);
                        it != current_consumed_ctor_fields->end()) {
                        consumed_fields = &it->second;
                    }
                }
                finalize_init_obj(ctor, ctor->getType(), obj_slot, use_loc, consumed_fields, state,
                                  diagnose);
                return;
            }
            // Check discarded non-RAII constructor temporaries whose member initializers
            // acquire an open resource (for constructors without default member initializers).
            if (diagnose && decl && !raii && !is_identity_copy_or_move &&
                (!current_consumed_inits || !current_consumed_inits->count(ctor))) {
                llvm::SmallVector<FieldStep, 4> prefix;
                llvm::SmallVector<SubSlotRhs, 4> subs;
                collect_ctor_member_inits(decl, fn, state, prefix, subs, 0, nullptr, nullptr);
                const llvm::SmallVector<const FieldDecl*, 2>* consumed_fields = nullptr;
                if (current_consumed_ctor_fields) {
                    if (auto it = current_consumed_ctor_fields->find(ctor);
                        it != current_consumed_ctor_fields->end()) {
                        consumed_fields = &it->second;
                    }
                }
                for (const SubSlotRhs& sub : subs) {
                    if (!sub.info.value.may_be_open()) continue;
                    if (consumed_fields && sub.suffix.size() == 1 && sub.suffix[0].field &&
                        std::find(consumed_fields->begin(), consumed_fields->end(),
                                  sub.suffix[0].field) != consumed_fields->end()) {
                        continue;
                    }
                    emit(ctor->getBeginLoc(), DiagKind::Leak, kDiagLeak, ctor->getBeginLoc());
                    break;
                }
            }
            return;
        }

        // Default argument expression: `CXXDefaultArgExpr::children()` is empty and the caller's
        // CFG does not expand `getExpr()`, so explicitly unwrap and evaluate it at the call site.
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            eval_default_arg(dae, fn, state, diagnose, in_comparison);
            return;
        }

        // Conditional operator (`cond ? t : f`): prune constant-boolean dead branches and
        // fork/join state when evaluating inline outside the CFG (e.g. inside default arguments
        // or default member initializers).
        if (const auto* cond_op = dyn_cast<ConditionalOperator>(s)) {
            bool cond_val = false;
            if (eval_const_bool_cond(cond_op->getCond(), context, cond_val)) {
                eval_stmt(cond_op->getCond(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, true);
                eval_stmt(cond_val ? cond_op->getTrueExpr() : cond_op->getFalseExpr(), fn, state,
                          diagnose, cfg_stmts, unevaluated, consumed_calls, false, in_comparison);
                return;
            }
            eval_stmt(cond_op->getCond(), fn, state, diagnose, cfg_stmts, unevaluated,
                      consumed_calls, false, true);
            if (!in_inline_eval) {
                eval_stmt(cond_op->getTrueExpr(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, in_comparison);
                eval_stmt(cond_op->getFalseExpr(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, in_comparison);
            } else {
                CfgState t_state = state;
                CfgState f_state = state;
                refine_cond_branch(cond_op->getCond(), true, fn, t_state, false);
                refine_cond_branch(cond_op->getCond(), false, fn, f_state, false);
                eval_stmt(cond_op->getTrueExpr(), fn, t_state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, in_comparison);
                eval_stmt(cond_op->getFalseExpr(), fn, f_state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, in_comparison);
                state = std::move(t_state);
                state.join_from(f_state);
            }
            return;
        }

        // GNU binary conditional operator (`common ?: f`): prune constant-boolean dead branches
        // and fork/join state during inline evaluation.
        if (const auto* bcond_op = dyn_cast<BinaryConditionalOperator>(s)) {
            bool cond_val = false;
            if (eval_const_bool_cond(bcond_op->getCommon(), context, cond_val)) {
                eval_stmt(bcond_op->getCommon(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, cond_val ? in_comparison : true);
                if (!cond_val) {
                    eval_stmt(bcond_op->getFalseExpr(), fn, state, diagnose, cfg_stmts,
                              unevaluated, consumed_calls, false, in_comparison);
                }
                return;
            }
            eval_stmt(bcond_op->getCommon(), fn, state, diagnose, cfg_stmts, unevaluated,
                      consumed_calls, false, in_comparison);
            if (!in_inline_eval) {
                eval_stmt(bcond_op->getFalseExpr(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, in_comparison);
            } else {
                CfgState t_state = state;
                CfgState f_state = state;
                refine_cond_branch(bcond_op->getCommon(), true, fn, t_state, false);
                refine_cond_branch(bcond_op->getCommon(), false, fn, f_state, false);
                eval_stmt(bcond_op->getFalseExpr(), fn, f_state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, in_comparison);
                state = std::move(t_state);
                state.join_from(f_state);
            }
            return;
        }

        // Inline `if` statement (e.g. inside GNU statement expressions in default arguments or
        // default member initializers): evaluate init/condition side effects, then prune
        // constant-boolean dead branches or fork/join state when unknown.
        if (const auto* ifs = dyn_cast<IfStmt>(s)) {
            if (!ifs->isConsteval()) {
                if (const Stmt* init = ifs->getInit()) {
                    eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }
                if (const Stmt* cond_var = ifs->getConditionVariableDeclStmt()) {
                    eval_stmt(cond_var, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }
                if (const Expr* cond = ifs->getCond()) {
                    eval_stmt(cond, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false, true);
                }
            }
            const ConstBranch branch = classify_if_stmt(ifs, fn, context);
            if (branch == ConstBranch::ThenOnly) {
                if (const Stmt* th = ifs->getThen()) {
                    eval_stmt(th, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }
                return;
            }
            if (branch == ConstBranch::ElseOnly) {
                if (const Stmt* el = ifs->getElse()) {
                    eval_stmt(el, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }
                return;
            }
            if (in_inline_eval) {
                CfgState t_state = state;
                CfgState f_state = state;
                if (const Expr* cond = ifs->getCond()) {
                    refine_cond_branch(cond, true, fn, t_state, false);
                    refine_cond_branch(cond, false, fn, f_state, false);
                }
                if (const Stmt* th = ifs->getThen()) {
                    eval_stmt(th, fn, t_state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }
                if (const Stmt* el = ifs->getElse()) {
                    eval_stmt(el, fn, f_state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }
                state = std::move(t_state);
                state.join_from(f_state);
            } else {
                if (const Stmt* th = ifs->getThen()) {
                    eval_stmt(th, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }
                if (const Stmt* el = ifs->getElse()) {
                    eval_stmt(el, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }
            }
            return;
        }

        // Default member initializer expression: `CXXDefaultInitExpr::children()` is empty and
        // the caller's CFG does not expand `getExpr()`, so evaluate its underlying expression
        // with consumption tracking and object-relative `this` context.
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
            if (current_dmi_parents) {
                if (auto pit = current_dmi_parents->find(die); pit != current_dmi_parents->end()) {
                    AggregateInitInfo agg;
                    if (get_aggregate_init_info(pit->second.agg_init, agg)) {
                        const unsigned elem_idx = pit->second.elem_idx;
                        const Slot* obj_slot =
                            current_slots->get_init_obj_slot(agg.expr, {}, agg.type);
                        unsigned progress = 0;
                        if (auto it = state.init_obj_progress.find(agg.expr);
                            it != state.init_obj_progress.end()) {
                            progress = it->second;
                        } else {
                            clear_init_obj_slot(agg.expr, state);
                            state.vars.try_emplace(obj_slot, ResourceValue::unowned());
                        }
                        for (unsigned i = progress; i < elem_idx && i < agg.inits.size(); ++i) {
                            populate_agg_init_elem(obj_slot, agg, i, fn, state, diagnose);
                        }
                        eval_default_init(die, obj_slot, /*result_consumed=*/true, fn, state,
                                          diagnose, false);
                        populate_agg_init_elem(obj_slot, agg, elem_idx, fn, state, diagnose);
                        state.init_obj_progress[agg.expr] = elem_idx + 1;
                        return;
                    }
                }
            }
            const bool die_consumed = current_consumed_inits && current_consumed_inits->count(die);
            eval_default_init(die, current_dmi_this_slot, die_consumed, fn, state, diagnose,
                              in_comparison);
            return;
        }

        // Aggregate / initializer list (`InitListExpr` or C++20 `CXXParenListInitExpr`).
        if (isa<InitListExpr>(s) || isa<CXXParenListInitExpr>(s)) {
            AggregateInitInfo agg;
            get_aggregate_init_info(cast<Expr>(s), agg);
            const CXXRecordDecl* rec = !agg.type.isNull() ? agg.type->getAsCXXRecordDecl() : nullptr;
            const bool escapes =
                is_raii_class(rec) || (!agg.type.isNull() && agg.type->isArrayType());
            const bool has_dmi_obj =
                state.has_init_obj(agg.expr) ||
                (!agg.type.isNull() && agg.type->isRecordType() && agg_has_direct_dmi(agg));
            if (has_dmi_obj) {
                const Slot* obj_slot = current_slots->get_init_obj_slot(agg.expr, {}, agg.type);
                unsigned progress = 0;
                if (auto it = state.init_obj_progress.find(agg.expr);
                    it != state.init_obj_progress.end()) {
                    progress = it->second;
                } else {
                    clear_init_obj_slot(agg.expr, state);
                    state.vars.try_emplace(obj_slot, ResourceValue::unowned());
                }
                for (unsigned i = progress; i < agg.inits.size(); ++i) {
                    const Expr* init = agg.inits[i];
                    if (isa_and_nonnull<CXXDefaultInitExpr>(strip_wrappers(init))) {
                        eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                                  false);
                        // Refresh progress if eval_stmt already populated element `i`.
                        if (auto it = state.init_obj_progress.find(agg.expr);
                            it != state.init_obj_progress.end() && it->second > i) {
                            continue;
                        }
                    } else {
                        eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                                  false);
                    }
                    populate_agg_init_elem(obj_slot, agg, i, fn, state, diagnose);
                    state.init_obj_progress[agg.expr] = i + 1;
                }
                if (escapes) {
                    for (const Expr* init : agg.inits) {
                        escape_lambda_releases_in_expr(init, state);
                    }
                }
                const llvm::SmallVector<const FieldDecl*, 2>* consumed_fields = nullptr;
                if (current_consumed_agg_fields) {
                    if (auto it = current_consumed_agg_fields->find(agg.expr);
                        it != current_consumed_agg_fields->end()) {
                        consumed_fields = &it->second;
                    }
                }
                invalidate_non_const_ref_agg_fields(agg, fn, state);
                const SourceLocation diag_loc =
                    agg.expr->getBeginLoc().isValid() ? agg.expr->getBeginLoc() : s->getBeginLoc();
                finalize_init_obj(agg.expr, agg.type, obj_slot, diag_loc, consumed_fields, state,
                                  diagnose);
                return;
            }
            for (unsigned i = 0; i < agg.inits.size(); ++i) {
                const Expr* init = agg.inits[i];
                if (escapes) {
                    const FieldDecl* field = resolve_agg_init_elem_field(agg, i);
                    escape_lambda_releases_in_expr(init, state);
                    if (!field || !field->isBitField() ||
                        is_expr_guard_preserving_for_field(init, field, context, fn, current_slots,
                                                           &state, current_dmi_this_slot)) {
                        eval_release_arg(init, fn, state, diagnose, cfg_stmts, unevaluated,
                                         consumed_calls);
                        if (const Slot* slot = resolve_result_slot(init, fn, &state)) {
                            escape_slot(slot, init->getBeginLoc(), state, diagnose);
                        } else {
                            escape_return_expr(init, fn, state, diagnose);
                        }
                    } else {
                        eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                                  false);
                    }
                    continue;
                }
                eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
            }
            invalidate_non_const_ref_agg_fields(agg, fn, state);
            if (agg.array_filler && !agg.type.isNull() && agg.type->isArrayType()) {
                eval_stmt(agg.array_filler, fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false);
                escape_return_expr(agg.array_filler, fn, state, diagnose);
                retire_consumed_init_obj_slots(agg.array_filler, fn, state);
            }
            return;
        }

        // Explicit cast to void: `(void)fd;` / `(void)s.fd;` is not a handle-value use, but
        // side-effecting subexpressions beneath a void cast (such as comma, ternary, assignment,
        // call, or discarded temporary construction) must still be evaluated.
        // Explicit cast to bool: `static_cast<bool>(f)` is a check, not a resource use.
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(s)) {
            if (cast_expr->getType()->isVoidType()) {
                eval_stmt(cast_expr->getSubExpr(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, true);
                return;
            }
            const bool cmp_cast = in_comparison || is_boolean_converting_cast(cast_expr);
            eval_stmt(cast_expr->getSubExpr(), fn, state, diagnose, cfg_stmts, unevaluated,
                      consumed_calls, false, cmp_cast);
            return;
        }

        // Unary operators
        if (const auto* un = dyn_cast<UnaryOperator>(s)) {
            if (un->getOpcode() == UO_LNot) {
                eval_stmt(un->getSubExpr(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, true);
                return;
            }
            if (un->getOpcode() == UO_Deref) {
                if (const Slot* slot = resolve_direct_slot(un->getSubExpr(), fn)) {
                    check_use_after_close(slot, un->getBeginLoc(), state, diagnose);
                    return;
                }
            }
            if (un->isIncrementDecrementOp()) {
                const Expr* sub = un->getSubExpr();
                const bool is_postfix = un->isPostfix();
                const bool is_escaped_cond =
                    is_postfix && current_escaped_cond_exprs &&
                    current_escaped_cond_exprs->count(un);
                const bool is_consumed =
                    is_postfix &&
                    (is_escaped_cond ||
                     (current_consumed_inits && current_consumed_inits->count(un)));
                if (is_postfix) {
                    clear_exchange_slot(un, state);
                }
                if (is_consumed) {
                    if (!resolve_direct_slot(sub, fn)) {
                        eval_release_arg(sub, fn, state, diagnose, cfg_stmts, unevaluated,
                                         consumed_calls);
                    }
                } else {
                    eval_stmt(sub, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false, false);
                }
                mutate_lvalue_expr(sub, un->getOperatorLoc(), is_postfix ? un : nullptr,
                                   is_consumed, /*whole_slot_only=*/false, fn, state, diagnose);
                if (is_escaped_cond) {
                    if (const Slot* ex_root = current_slots->find_exchange_slot(un)) {
                        escape_slot(ex_root, un->getBeginLoc(), state, diagnose);
                    }
                }
                return;
            }
            if (un->getOpcode() == UO_AddrOf) {
                eval_stmt(un->getSubExpr(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, false);
                if (!un->getSubExpr()->getType().isConstQualified()) {
                    invalidate_bool_guards_in_lvalue(un->getSubExpr(), fn, state,
                                                     /*mark_aliased=*/true);
                }
                return;
            }
            eval_stmt(un->getSubExpr(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false, false);
            return;
        }

        // Member access (`f->field` or tracked local aggregate `h.fd` / `o.inner.fd` / `this->a`)
        if (const auto* mem = dyn_cast<MemberExpr>(s)) {
            if (const Slot* slot = resolve_direct_slot(mem, fn)) {
                if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(mem)) {
                    escape_slot(slot, mem->getBeginLoc(), state, diagnose);
                } else if (current_release_arg_commas && current_release_arg_commas->count(mem)) {
                    // Direct handle operand of a releaser/dup2 dst; double-close is checked
                    // by the consumer without emitting a redundant use-after-close warning.
                } else if (!in_comparison) {
                    check_use_after_close(slot, mem->getBeginLoc(), state, diagnose);
                    if (slot->var) {
                        if (const Slot* root = current_slots->get_root(slot->var); root != slot) {
                            check_use_after_close(root, mem->getBeginLoc(), state, diagnose);
                        }
                    }
                }
                return;
            }
            if (mem->isArrow()) {
                if (const Slot* slot = resolve_direct_slot(mem->getBase(), fn)) {
                    check_use_after_close(slot, mem->getBeginLoc(), state, diagnose);
                    return;
                }
            } else if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(mem)) {
                if (const Slot* slot = resolve_result_slot(mem, fn, &state);
                    slot && slot->is_exchange_result()) {
                    escape_slot(slot, mem->getBeginLoc(), state, diagnose);
                    return;
                }
            }
            eval_stmt(mem->getBase(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false);
            return;
        }

        // Subscript (`f[0]`)
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(s)) {
            if (const Slot* slot = resolve_direct_slot(sub->getBase(), fn)) {
                check_use_after_close(slot, sub->getBeginLoc(), state, diagnose);
            } else {
                eval_stmt(sub->getBase(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false);
            }
            eval_stmt(sub->getIdx(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false);
            return;
        }

        // Bare DeclRefExpr (rvalue read of a closed variable outside comparisons/null checks,
        // or selected branch handle inside an escaping ConditionalOperator).
        if (const auto* ref = dyn_cast<DeclRefExpr>(s)) {
            if (const Slot* slot = resolve_direct_slot(ref, fn)) {
                if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(ref)) {
                    escape_slot(slot, ref->getBeginLoc(), state, diagnose);
                } else if (current_release_arg_commas && current_release_arg_commas->count(ref)) {
                    // Direct handle operand of a releaser/dup2 dst; double-close is checked
                    // by the consumer without emitting a redundant use-after-close warning.
                } else if (!in_comparison) {
                    check_use_after_close(slot, ref->getBeginLoc(), state, diagnose);
                }
            }
            return;
        }

        // Implicit cast to bool (e.g., `if (f)`): treat as comparison/check, not resource use.
        if (const auto* imp = dyn_cast<ImplicitCastExpr>(s)) {
            const bool cmp_cast = in_comparison || is_boolean_converting_cast(imp) ||
                                  imp->getCastKind() == CK_ToVoid || imp->getType()->isVoidType();
            eval_stmt(imp->getSubExpr(), fn, state, diagnose, cfg_stmts, unevaluated,
                      consumed_calls, false, cmp_cast);
            return;
        }

        // Default: recurse into children.
        for (const Stmt* child : s->children()) {
            if (child) {
                eval_stmt(child, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false,
                          in_comparison);
            }
        }
    }

    void eval_lhs_subexprs(const Expr* lhs,
                           const FunctionDecl* fn,
                           CfgState& state,
                           bool diagnose,
                           const llvm::DenseSet<const Stmt*>& cfg_stmts,
                           const llvm::DenseSet<const Stmt*>& unevaluated,
                           const llvm::DenseSet<const CallExpr*>& consumed_calls) {
        lhs = strip_wrappers(lhs);
        if (!lhs) return;
        if (const auto* cond = dyn_cast<ConditionalOperator>(lhs)) {
            bool cond_val = false;
            if (eval_const_bool_cond(cond->getCond(), context, cond_val)) {
                eval_stmt(cond->getCond(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false, true);
                eval_lhs_subexprs(cond_val ? cond->getTrueExpr() : cond->getFalseExpr(), fn, state,
                                  diagnose, cfg_stmts, unevaluated, consumed_calls);
                return;
            }
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(lhs)) {
            bool cond_val = false;
            if (eval_const_bool_cond(bcond->getCommon(), context, cond_val)) {
                if (!cond_val) {
                    eval_stmt(bcond->getCommon(), fn, state, diagnose, cfg_stmts, unevaluated,
                              consumed_calls, false, true);
                }
                eval_lhs_subexprs(cond_val ? bcond->getCommon() : bcond->getFalseExpr(), fn, state,
                                  diagnose, cfg_stmts, unevaluated, consumed_calls);
                return;
            }
        }
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(lhs)) {
            eval_stmt(sub->getBase(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false);
            eval_stmt(sub->getIdx(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false);
        } else if (const auto* un = dyn_cast<UnaryOperator>(lhs); un && un->getOpcode() == UO_Deref) {
            eval_stmt(un->getSubExpr(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false);
        } else if (const auto* mem = dyn_cast<MemberExpr>(lhs)) {
            eval_stmt(mem->getBase(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false);
        }
    }

    void handle_lifetime_end(const CFGLifetimeEnds& le,
                             const FunctionDecl* fn,
                             CfgState& state,
                             bool diagnose) {
        const VarDecl* vd = le.getVarDecl();
        if (!vd || !is_local_tracked_var(vd, fn)) return;
        if (auto guard_it = state.raii_guards.find(vd); guard_it != state.raii_guards.end()) {
            const auto guarded_targets = guard_it->second;
            state.raii_guards.erase(guard_it);
            for (const Slot* target : guarded_targets) {
                escape_slot_if_open(target, state);
            }
        }
        const Stmt* trigger = le.getTriggerStmt();
        SourceLocation loc = vd->getLocation();
        if (trigger) {
            if (isa<ReturnStmt>(trigger) || isa<BreakStmt>(trigger) ||
                isa<ContinueStmt>(trigger) || isa<GotoStmt>(trigger)) {
                loc = trigger->getBeginLoc();
            } else {
                loc = trigger->getEndLoc();
            }
        }
        const auto var_slots = state.all_slots_for_var(vd);
        for (const Slot* slot : var_slots) {
            if (!state.transfer_open_to_surviving_alias(slot, /*skip_var=*/vd)) {
                auto it = state.vars.find(slot);
                if (it != state.vars.end() && it->second.may_be_open()) {
                    if (diagnose) {
                        emit_slot(loc, DiagKind::Leak, kDiagLeak, slot);
                    }
                }
            }
        }
        for (const Slot* slot : var_slots) {
            state.invalidate_adoptions_for(slot, /*skip_var=*/vd);
            state.invalidate_pending_rebinds_for(slot);
            state.break_aliases_for(slot, /*skip_var=*/vd);
            state.invalidate_guards_for(slot);
            state.bool_guards.erase(slot);
            state.vars.erase(slot);
        }
        if (!state.aliased_bool_slots.empty()) {
            llvm::SmallVector<const Slot*, 4> drop_aliased;
            for (const Slot* as : state.aliased_bool_slots) {
                if (as && as->var == vd) drop_aliased.push_back(as);
            }
            for (const Slot* as : drop_aliased) {
                state.aliased_bool_slots.erase(as);
            }
        }
    }

    void apply_single_guard_target(const Slot* target,
                                   bool from_direct_call,
                                   bool is_valid_branch,
                                   const FunctionDecl* fn,
                                   CfgState& edge_state,
                                   bool diagnose = false,
                                   SourceLocation fallback_loc = SourceLocation()) {
        if (!target) return;

        const auto group = edge_state.alias_group(target);

        // Handle pending conditional rebind (dup2/dup3, signalfd reconfig, freopen) BEFORE
        // normal alias-group refinement, because on failure the return variable does NOT
        // alias the target variable.
        if (auto rb_it = edge_state.pending_rebinds.find(target);
            rb_it != edge_state.pending_rebinds.end() &&
            (!rb_it->second.direct_call || from_direct_call)) {
            const PendingRebindInfo info = rb_it->second;
            for (const Slot* m : group) {
                edge_state.pending_rebinds.erase(m);
            }
            edge_state.pending_rebinds.erase(target);

            if (!is_valid_branch) {
                if (!info.direct_call) {
                    llvm::SmallVector<const Slot*, 4> ret_slots;
                    for (const Slot* m : group) {
                        if (!info.has_saved_slot(m) || m == info.overwritten_slot) {
                            ret_slots.push_back(m);
                        }
                    }
                    for (const Slot* rv_slot : ret_slots) {
                        edge_state.break_aliases_for(rv_slot);
                        edge_state.invalidate_guards_for(rv_slot);
                        if (edge_state.vars.count(rv_slot)) {
                            edge_state.vars[rv_slot] = ResourceValue::unowned();
                        }
                    }
                }

                if (info.on_failure == RebindFailureAction::RestoreTarget) {
                    bool lost_open = false;
                    std::string lost_kind;
                    const Slot* surviving_target = nullptr;
                    for (const auto& [sv, saved_rv] : info.saved_states) {
                        if (!info.direct_call && sv == info.overwritten_slot) {
                            if (saved_rv.may_be_open()) {
                                lost_open = true;
                                lost_kind = saved_rv.kind;
                            }
                            continue;
                        }
                        if (edge_state.vars.count(sv)) {
                            edge_state.vars[sv] = saved_rv;
                            if (!surviving_target) surviving_target = sv;
                        }
                    }
                    if (lost_open) {
                        bool covered_by_saved_deps = false;
                        if (!surviving_target && !info.saved_open_deps.empty()) {
                            covered_by_saved_deps = true;
                            for (const Slot* d : info.saved_open_deps) {
                                if (!d || !edge_state.vars.count(d)) {
                                    covered_by_saved_deps = false;
                                    break;
                                }
                            }
                            if (covered_by_saved_deps) {
                                for (const Slot* d : info.saved_open_deps) {
                                    ResourceValue& dst_rv = edge_state.vars[d];
                                    dst_rv.bits = static_cast<uint8_t>(
                                        dst_rv.bits | ResourceValue::BitOpen);
                                    if (!lost_kind.empty() && dst_rv.kind.empty()) {
                                        dst_rv.kind = lost_kind;
                                    }
                                }
                            }
                        }
                        if (surviving_target) {
                            ResourceValue& dst_rv = edge_state.vars[surviving_target];
                            dst_rv.bits =
                                static_cast<uint8_t>(dst_rv.bits | ResourceValue::BitOpen);
                            if (!lost_kind.empty() && dst_rv.kind.empty()) {
                                dst_rv.kind = lost_kind;
                            }
                        } else if (!covered_by_saved_deps && diagnose) {
                            const SourceLocation diag_loc =
                                info.assign_loc.isValid() ? info.assign_loc : fallback_loc;
                            const Slot* key_slot =
                                info.overwritten_slot ? info.overwritten_slot : target;
                            emit_slot(diag_loc, DiagKind::Overwrite, kDiagOverwrite, key_slot);
                        }
                    }
                } else {
                    llvm::SmallVector<const Slot*, 4> closed_slots;
                    for (const auto& [sv, _] : info.saved_states) {
                        if (!info.direct_call && sv == info.overwritten_slot) {
                            continue;
                        }
                        if (edge_state.vars.count(sv)) {
                            edge_state.vars[sv] = ResourceValue::closed("FILE");
                            edge_state.invalidate_guards_for(sv);
                            closed_slots.push_back(sv);
                        }
                    }
                    edge_state.satisfy_open_alias_deps(
                        closed_slots, CfgState::DepSatisfyKind::Close, "FILE");
                }
                return;
            }
        }

        llvm::SmallVector<const Slot*, 4> invalidated_slots;
        for (const Slot* member : group) {
            auto it = edge_state.vars.find(member);
            if (it == edge_state.vars.end()) continue;
            if (is_valid_branch) {
                it->second.refine_valid();
                if (it->second.bits == ResourceValue::BitOpen) {
                    if (auto dep_it = edge_state.open_alias_deps.find(member);
                        dep_it != edge_state.open_alias_deps.end() && dep_it->second.size() == 1) {
                        const Slot* dep_target = dep_it->second[0];
                        if (dep_target && dep_target != member &&
                            edge_state.vars.count(dep_target)) {
                            edge_state.open_alias_deps.erase(dep_it);
                            edge_state.add_alias(member, dep_target);
                        }
                    }
                }
            } else {
                it->second.refine_invalid();
                if (!it->second.may_be_open()) {
                    edge_state.open_alias_deps.erase(member);
                    invalidated_slots.push_back(member);
                }
            }
        }
        if (!invalidated_slots.empty()) {
            edge_state.satisfy_open_alias_deps(invalidated_slots,
                                               CfgState::DepSatisfyKind::Invalidate);
        }

        // Resolve conditional ownership transfer for fdopen/fdopendir wrappers:
        // on the valid branch (non-null), transition the source fd to Escaped and retain the
        // confirmed adoption link so releasing the wrapper closes the underlying fd;
        // on the invalid branch (null), drop the adoption so the source fd retains Open ownership.
        llvm::SmallVector<const Slot*, 2> adopted_sources;
        for (const Slot* member : group) {
            if (auto ad_it = edge_state.adopted_from.find(member);
                ad_it != edge_state.adopted_from.end()) {
                if (is_valid_branch) {
                    if (!ad_it->second.confirmed) {
                        ad_it->second.confirmed = true;
                        if (ad_it->second.src_fd) {
                            adopted_sources.push_back(ad_it->second.src_fd);
                        }
                    }
                } else {
                    edge_state.adopted_from.erase(ad_it);
                }
            }
        }
        for (const Slot* src_fd : adopted_sources) {
            for (const Slot* fd_member : edge_state.alias_group(src_fd)) {
                auto it = edge_state.vars.find(fd_member);
                if (it != edge_state.vars.end() && it->second.may_be_open()) {
                    it->second.bits = static_cast<uint8_t>(
                        (it->second.bits & ~ResourceValue::BitOpen) |
                        ResourceValue::BitEscaped);
                }
            }
        }
    }

    void apply_guard_refinement(const GuardInfo& guard,
                                bool is_valid_branch,
                                const FunctionDecl* fn,
                                CfgState& edge_state,
                                bool diagnose = false,
                                SourceLocation fallback_loc = SourceLocation()) {
        for (const Slot* target : guard.targets) {
            apply_single_guard_target(target, guard.from_direct_call, is_valid_branch, fn,
                                      edge_state, diagnose, fallback_loc);
        }
    }

    void refine_cond_branch(const Expr* cond,
                            bool branch_is_true,
                            const FunctionDecl* fn,
                            CfgState& edge_state,
                            bool diagnose = false,
                            SourceLocation fallback_loc = SourceLocation()) {
        if (!cond) return;

        const Expr* stripped_cond = strip_non_cast_wrappers(cond);
        if (const auto* bin = dyn_cast_or_null<BinaryOperator>(stripped_cond)) {
            if ((bin->getOpcode() == BO_LAnd && branch_is_true) ||
                (bin->getOpcode() == BO_LOr && !branch_is_true)) {
                const SourceLocation loc =
                    fallback_loc.isValid() ? fallback_loc : bin->getBeginLoc();
                refine_cond_branch(bin->getLHS(), branch_is_true, fn, edge_state, diagnose, loc);
                refine_cond_branch(bin->getRHS(), branch_is_true, fn, edge_state, diagnose, loc);
                return;
            }
        }

        GuardInfo guard;
        if (!extract_guard(cond, fn, edge_state, guard) || guard.empty()) return;

        const bool is_valid_branch = (branch_is_true == guard.true_means_valid);
        const SourceLocation loc = fallback_loc.isValid() ? fallback_loc : cond->getBeginLoc();
        apply_guard_refinement(guard, is_valid_branch, fn, edge_state, diagnose, loc);
    }

    void refine_switch_edge(const SwitchStmt* sw,
                            const CFGBlock* succ_block,
                            const FunctionDecl* fn,
                            CfgState& edge_state,
                            bool diagnose = false) {
        if (!sw || !succ_block) return;
        const Expr* cond = sw->getCond();
        if (!cond) return;

        const SwitchCase* edge_case = find_switch_case_for_succ(sw, succ_block);
        const llvm::APSInt zero = llvm::APSInt::get(0);
        const llvm::APSInt one = llvm::APSInt::get(1);
        const llvm::APSInt neg_one = llvm::APSInt::get(-1);

        // 1. Boolean / comparison / saved boolean validity guard switch:
        //    `switch (bool(p))`, `switch (p != nullptr)`, `switch (fd >= 0)`, `switch (ok)`, etc.
        if (const Expr* bool_cond = unwrap_bool_switch_cond(cond, context)) {
            if (const auto* cs = dyn_cast_or_null<CaseStmt>(edge_case)) {
                llvm::APSInt lo, hi;
                if (!eval_switch_case_range(cs, context, lo, hi) ||
                    llvm::APSInt::compareValues(lo, hi) > 0) {
                    return;
                }
                const bool has_zero = llvm::APSInt::compareValues(lo, zero) <= 0 &&
                                      llvm::APSInt::compareValues(hi, zero) >= 0;
                const bool has_one = llvm::APSInt::compareValues(lo, one) <= 0 &&
                                     llvm::APSInt::compareValues(hi, one) >= 0;
                if (has_zero && !has_one) {
                    refine_cond_branch(bool_cond, /*branch_is_true=*/false, fn, edge_state,
                                       diagnose, sw->getBeginLoc());
                } else if (has_one && !has_zero) {
                    refine_cond_branch(bool_cond, /*branch_is_true=*/true, fn, edge_state, diagnose,
                                       sw->getBeginLoc());
                }
                return;
            }
            // DefaultStmt or implicit fallthrough: if exactly one of {0, 1} is covered by explicit
            // cases, the remaining boolean value is implied on this edge.
            bool all_eval = true;
            bool covers_zero = false;
            bool covers_one = false;
            for (const SwitchCase* sc = sw->getSwitchCaseList(); sc; sc = sc->getNextSwitchCase()) {
                const auto* cs = dyn_cast<CaseStmt>(sc);
                if (!cs) continue;
                llvm::APSInt lo, hi;
                if (!eval_switch_case_range(cs, context, lo, hi)) {
                    all_eval = false;
                    break;
                }
                if (llvm::APSInt::compareValues(lo, hi) > 0) continue;
                if (llvm::APSInt::compareValues(lo, zero) <= 0 &&
                    llvm::APSInt::compareValues(hi, zero) >= 0) {
                    covers_zero = true;
                }
                if (llvm::APSInt::compareValues(lo, one) <= 0 &&
                    llvm::APSInt::compareValues(hi, one) >= 0) {
                    covers_one = true;
                }
            }
            if (all_eval) {
                if (covers_zero && !covers_one) {
                    refine_cond_branch(bool_cond, /*branch_is_true=*/true, fn, edge_state, diagnose,
                                       sw->getBeginLoc());
                } else if (covers_one && !covers_zero) {
                    refine_cond_branch(bool_cond, /*branch_is_true=*/false, fn, edge_state,
                                       diagnose, sw->getBeginLoc());
                }
            }
            return;
        }

        // 2. Integer handle switch: `switch (fd)`, `switch (int fd = open(...); fd)`,
        //    `switch (s.fd)`, `switch (dup2(src, dst))`, or custom integer handles.
        if (!is_value_preserving_int_switch_expr(cond, context)) return;
        bool direct_call = false;
        const Slot* slot = extract_checked_slot(cond, fn, &edge_state, &direct_call);
        if (!slot || slot->type.isNull()) return;
        const QualType slot_ty = slot->type.getNonReferenceType();
        if (!slot_ty->isIntegerType() || slot_ty->isBooleanType()) return;
        if (!edge_state.vars.count(slot) && !edge_state.pending_rebinds.count(slot)) return;

        const ResourceValue rv = edge_state.get_slot(slot);
        // For POSIX fds (or mixed/unknown kinds), 0 (stdin) is valid and only negative values are
        // failure sentinels. For non-fd custom integer handles, 0 is also an invalid sentinel.
        const bool zero_is_valid = (rv.kind == "fd" || rv.kind == kMixedKind || rv.kind.empty());
        const GuardInfo guard{slot, /*true_means_valid=*/true, direct_call};

        if (const auto* cs = dyn_cast_or_null<CaseStmt>(edge_case)) {
            llvm::APSInt lo, hi;
            if (!eval_switch_case_range(cs, context, lo, hi) ||
                llvm::APSInt::compareValues(lo, hi) > 0) {
                return;
            }
            const bool all_invalid = zero_is_valid ? (llvm::APSInt::compareValues(hi, zero) < 0)
                                                   : (llvm::APSInt::compareValues(hi, zero) <= 0);
            const bool all_valid = zero_is_valid ? (llvm::APSInt::compareValues(lo, zero) >= 0)
                                                 : (llvm::APSInt::compareValues(lo, zero) > 0);
            if (all_invalid) {
                apply_guard_refinement(guard, /*is_valid_branch=*/false, fn, edge_state, diagnose,
                                       sw->getBeginLoc());
            } else if (all_valid) {
                apply_guard_refinement(guard, /*is_valid_branch=*/true, fn, edge_state, diagnose,
                                       sw->getBeginLoc());
            }
            return;
        }

        // DefaultStmt or implicit fallthrough: keep Open ownership intact, and confirm valid
        // rebinds/aliases when the invalid sentinel is explicitly excluded by a case label.
        bool all_eval = true;
        bool covers_neg_one = false;
        bool covers_zero = false;
        for (const SwitchCase* sc = sw->getSwitchCaseList(); sc; sc = sc->getNextSwitchCase()) {
            const auto* cs = dyn_cast<CaseStmt>(sc);
            if (!cs) continue;
            llvm::APSInt lo, hi;
            if (!eval_switch_case_range(cs, context, lo, hi)) {
                all_eval = false;
                break;
            }
            if (llvm::APSInt::compareValues(lo, hi) > 0) continue;
            if (llvm::APSInt::compareValues(lo, neg_one) <= 0 &&
                llvm::APSInt::compareValues(hi, neg_one) >= 0) {
                covers_neg_one = true;
            }
            if (llvm::APSInt::compareValues(lo, zero) <= 0 &&
                llvm::APSInt::compareValues(hi, zero) >= 0) {
                covers_zero = true;
            }
        }
        if (all_eval) {
            const bool sentinel_excluded =
                zero_is_valid ? covers_neg_one
                              : (covers_zero &&
                                 (slot_ty->isUnsignedIntegerType() || covers_neg_one));
            if (sentinel_excluded) {
                apply_guard_refinement(guard, /*is_valid_branch=*/true, fn, edge_state, diagnose,
                                       sw->getBeginLoc());
            }
        }
    }

    void refine_edge(const CFGBlock* block,
                     unsigned succ_idx,
                     const CFGBlock* succ_block,
                     const FunctionDecl* fn,
                     CfgState& edge_state,
                     bool diagnose = false) {
        const Stmt* term_stmt = block->getTerminatorStmt();
        if (!term_stmt) return;
        if (const auto* sw = dyn_cast<SwitchStmt>(term_stmt)) {
            refine_switch_edge(sw, succ_block, fn, edge_state, diagnose);
            return;
        }
        // Two-branch conditional terminators have succ[0] = true branch, succ[1] = false branch.
        const bool is_two_way = isa<IfStmt>(term_stmt) || isa<WhileStmt>(term_stmt) ||
                                isa<ForStmt>(term_stmt) || isa<DoStmt>(term_stmt) ||
                                isa<ConditionalOperator>(term_stmt) ||
                                isa<BinaryConditionalOperator>(term_stmt) ||
                                (isa<BinaryOperator>(term_stmt) &&
                                 cast<BinaryOperator>(term_stmt)->isLogicalOp());
        if (!is_two_way || succ_idx > 1) return;

        const Expr* cond = nullptr;
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(term_stmt)) {
            cond = bcond->getCommon();
        } else {
            cond = dyn_cast_or_null<Expr>(block->getTerminatorCondition());
        }
        if (!cond) return;
        refine_cond_branch(cond, succ_idx == 0, fn, edge_state, diagnose,
                           term_stmt->getBeginLoc());
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(term_stmt);
            bcond && succ_idx == 0 && current_escaped_cond_exprs &&
            current_escaped_cond_exprs->count(bcond)) {
            escape_return_expr(bcond->getCommon(), fn, edge_state, diagnose);
        }
    }

    void analyze_function(const FunctionDecl* fn) {
        Stmt* body = fn->getBody();
        if (!body) return;

        SlotPool slots;
        struct SlotPoolGuard {
            SlotPool*& slot;
            SlotPool* prev;
            SlotPoolGuard(SlotPool*& slot, SlotPool* next) : slot(slot), prev(slot) { slot = next; }
            ~SlotPoolGuard() { slot = prev; }
        } slot_pool_guard(current_slots, &slots);

        llvm::DenseSet<const Stmt*> unevaluated;
        UnevaluatedStmtCollector(unevaluated).TraverseStmt(body);

        llvm::DenseSet<const CallExpr*> consumed_calls;
        llvm::DenseSet<const Stmt*> consumed_inits;
        llvm::DenseMap<const CXXConstructExpr*, llvm::SmallVector<const FieldDecl*, 2>>
            consumed_ctor_fields;
        llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>> consumed_agg_fields;
        llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo> dmi_parents;
        llvm::DenseSet<const Stmt*> release_arg_commas;
        ConsumedAcquirerCollector consumed_collector(
            context, fn, slots, ctor_param_cache, consumed_calls, consumed_inits,
            consumed_ctor_fields, consumed_agg_fields, dmi_parents, release_arg_commas,
            unevaluated);
        consumed_collector.TraverseStmt(body);
        llvm::DenseSet<const Stmt*> escaped_cond_exprs;
        EscapedCondBranchCollector(context, fn, slots, ctor_param_cache, escaped_cond_exprs,
                                   unevaluated)
            .TraverseStmt(body);
        llvm::DenseSet<const CallExpr*> consumed_move_wrappers;
        ConsumedMoveWrapperCollector move_wrapper_collector(
            context, fn, slots, ctor_param_cache, consumed_move_wrappers, unevaluated);
        move_wrapper_collector.collect(body, false);
        if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fn)) {
            for (const CXXCtorInitializer* init : ctor->inits()) {
                if (const Expr* e = init ? init->getInit() : nullptr) {
                    const bool is_ref_field =
                        init->isAnyMemberInitializer() && init->getAnyMember() &&
                        init->getAnyMember()->getType()->isReferenceType();
                    move_wrapper_collector.collect(e, !is_ref_field);
                }
            }
        }
        llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary> lambda_summaries;
        LambdaSummaryCollector(context, fn, slots, lambda_summaries, unevaluated)
            .TraverseStmt(body);
        struct EscapedCondGuard {
            const llvm::DenseSet<const Stmt*>*& slot;
            const llvm::DenseSet<const Stmt*>* prev;
            EscapedCondGuard(const llvm::DenseSet<const Stmt*>*& slot,
                             const llvm::DenseSet<const Stmt*>* next)
                : slot(slot), prev(slot) {
                slot = next;
            }
            ~EscapedCondGuard() { slot = prev; }
        } escaped_cond_guard(current_escaped_cond_exprs, &escaped_cond_exprs),
            release_arg_commas_guard(current_release_arg_commas, &release_arg_commas),
            consumed_inits_guard(current_consumed_inits, &consumed_inits);
        struct ConsumedMoveWrappersGuard {
            const llvm::DenseSet<const CallExpr*>*& slot;
            const llvm::DenseSet<const CallExpr*>* prev;
            ConsumedMoveWrappersGuard(const llvm::DenseSet<const CallExpr*>*& slot,
                                      const llvm::DenseSet<const CallExpr*>* next)
                : slot(slot), prev(slot) {
                slot = next;
            }
            ~ConsumedMoveWrappersGuard() { slot = prev; }
        } consumed_move_wrappers_guard(current_consumed_move_wrappers, &consumed_move_wrappers);
        struct ConsumedCtorFieldsGuard {
            const llvm::DenseMap<const CXXConstructExpr*, llvm::SmallVector<const FieldDecl*, 2>>*&
                slot;
            const llvm::DenseMap<const CXXConstructExpr*, llvm::SmallVector<const FieldDecl*, 2>>*
                prev;
            ConsumedCtorFieldsGuard(
                const llvm::DenseMap<const CXXConstructExpr*,
                                     llvm::SmallVector<const FieldDecl*, 2>>*& slot,
                const llvm::DenseMap<const CXXConstructExpr*,
                                     llvm::SmallVector<const FieldDecl*, 2>>* next)
                : slot(slot), prev(slot) {
                slot = next;
            }
            ~ConsumedCtorFieldsGuard() { slot = prev; }
        } consumed_ctor_fields_guard(current_consumed_ctor_fields, &consumed_ctor_fields);
        struct ConsumedAggFieldsGuard {
            const llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>>*& slot;
            const llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>>* prev;
            ConsumedAggFieldsGuard(
                const llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>>*& slot,
                const llvm::DenseMap<const Expr*, llvm::SmallVector<const FieldDecl*, 2>>* next)
                : slot(slot), prev(slot) {
                slot = next;
            }
            ~ConsumedAggFieldsGuard() { slot = prev; }
        } consumed_agg_fields_guard(current_consumed_agg_fields, &consumed_agg_fields);
        struct DmiParentsGuard {
            const llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo>*& slot;
            const llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo>* prev;
            DmiParentsGuard(
                const llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo>*& slot,
                const llvm::DenseMap<const CXXDefaultInitExpr*, DmiParentInfo>* next)
                : slot(slot), prev(slot) {
                slot = next;
            }
            ~DmiParentsGuard() { slot = prev; }
        } dmi_parents_guard(current_dmi_parents, &dmi_parents);
        struct LambdaSummaryGuard {
            const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>*& slot;
            const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>* prev;
            LambdaSummaryGuard(
                const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>*& slot,
                const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>* next)
                : slot(slot), prev(slot) {
                slot = next;
            }
            ~LambdaSummaryGuard() { slot = prev; }
        } lambda_summary_guard(current_lambda_summaries, &lambda_summaries);
        // Constructor member initializers escape any acquired resource into the initialized field.
        if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fn)) {
            for (const CXXCtorInitializer* init : ctor->inits()) {
                if (const Expr* e = init ? init->getInit() : nullptr) {
                    if (init->isAnyMemberInitializer()) {
                        consumed_collector.mark_consumed_expr_for_field(e, init->getAnyMember());
                    } else {
                        consumed_collector.mark_consumed_expr(e);
                    }
                }
            }
        }

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = false;
        opts.AddTemporaryDtors = false;
        opts.AddLifetime = true;
        opts.AddInitializers = false;
        opts.setAlwaysAdd(Stmt::CXXDefaultInitExprClass);
        const std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, body, &context, opts);
        if (!cfg) return;

        const unsigned num_blocks = cfg->getNumBlockIDs();
        if (num_blocks == 0 || num_blocks > 4096) return;

        auto is_const_pruned_cond_edge = [&](const CFGBlock* b, unsigned succ_idx,
                                             const CFGBlock* succ_block) -> bool {
            if (!b) return false;
            const Stmt* term_stmt = b->getTerminatorStmt();
            if (!term_stmt) return false;
            if (const auto* sw = dyn_cast<SwitchStmt>(term_stmt)) {
                if (!succ_block) return true;
                const SwitchCase* edge_case = find_switch_case_for_succ(sw, succ_block);
                llvm::APSInt cond_val;
                if (eval_const_int(sw->getCond(), context, cond_val)) {
                    bool all_eval = false;
                    const SwitchCase* target =
                        find_matching_switch_case(sw, cond_val, context, all_eval);
                    if (all_eval) return edge_case != target;
                }
                const llvm::APSInt zero = llvm::APSInt::get(0);
                const llvm::APSInt one = llvm::APSInt::get(1);
                if (const auto* cs = dyn_cast_or_null<CaseStmt>(edge_case)) {
                    llvm::APSInt lo, hi;
                    if (eval_switch_case_range(cs, context, lo, hi)) {
                        if (llvm::APSInt::compareValues(lo, hi) > 0) return true;
                        if (unwrap_bool_switch_cond(sw->getCond(), context)) {
                            const bool has_zero = llvm::APSInt::compareValues(lo, zero) <= 0 &&
                                                  llvm::APSInt::compareValues(hi, zero) >= 0;
                            const bool has_one = llvm::APSInt::compareValues(lo, one) <= 0 &&
                                                 llvm::APSInt::compareValues(hi, one) >= 0;
                            if (!has_zero && !has_one) return true;
                        }
                    }
                    return false;
                }
                if (unwrap_bool_switch_cond(sw->getCond(), context)) {
                    bool all_eval = true;
                    bool covers_zero = false;
                    bool covers_one = false;
                    for (const SwitchCase* sc = sw->getSwitchCaseList(); sc;
                         sc = sc->getNextSwitchCase()) {
                        const auto* cs = dyn_cast<CaseStmt>(sc);
                        if (!cs) continue;
                        llvm::APSInt lo, hi;
                        if (!eval_switch_case_range(cs, context, lo, hi)) {
                            all_eval = false;
                            break;
                        }
                        if (llvm::APSInt::compareValues(lo, hi) > 0) continue;
                        if (llvm::APSInt::compareValues(lo, zero) <= 0 &&
                            llvm::APSInt::compareValues(hi, zero) >= 0) {
                            covers_zero = true;
                        }
                        if (llvm::APSInt::compareValues(lo, one) <= 0 &&
                            llvm::APSInt::compareValues(hi, one) >= 0) {
                            covers_one = true;
                        }
                    }
                    if (all_eval && covers_zero && covers_one) return true;
                }
                return false;
            }
            if (succ_idx > 1) return false;
            bool cond_val = false;
            if (const auto* cond = dyn_cast<ConditionalOperator>(term_stmt)) {
                if (eval_const_bool_cond(cond->getCond(), context, cond_val)) {
                    return (succ_idx == 0) != cond_val;
                }
            } else if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(term_stmt)) {
                if (eval_const_bool_cond(bcond->getCommon(), context, cond_val)) {
                    return (succ_idx == 0) != cond_val;
                }
            } else if (const auto* bin = dyn_cast<BinaryOperator>(term_stmt);
                       bin && bin->isLogicalOp()) {
                if (eval_const_bool_cond(bin->getLHS(), context, cond_val)) {
                    return (succ_idx == 0) != cond_val;
                }
            } else if (const auto* ifs = dyn_cast<IfStmt>(term_stmt)) {
                const ConstBranch branch = classify_if_stmt(ifs, fn, context);
                if (branch == ConstBranch::ThenOnly) return succ_idx == 1;
                if (branch == ConstBranch::ElseOnly) return succ_idx == 0;
            } else if (const auto* ws = dyn_cast<WhileStmt>(term_stmt)) {
                if (eval_const_bool_cond(ws->getCond(), context, cond_val)) {
                    return (succ_idx == 0) != cond_val;
                }
            } else if (const auto* fs = dyn_cast<ForStmt>(term_stmt)) {
                if (fs->getCond() && eval_const_bool_cond(fs->getCond(), context, cond_val)) {
                    return (succ_idx == 0) != cond_val;
                }
            } else if (const auto* ds = dyn_cast<DoStmt>(term_stmt)) {
                if (eval_const_bool_cond(ds->getCond(), context, cond_val)) {
                    return (succ_idx == 0) != cond_val;
                }
            }
            return false;
        };

        // Compute reachable blocks from entry.
        llvm::BitVector reachable(num_blocks, false);
        llvm::SmallVector<const CFGBlock*, 64> stack;
        stack.push_back(&cfg->getEntry());
        reachable.set(cfg->getEntry().getBlockID());
        while (!stack.empty()) {
            const CFGBlock* b = stack.pop_back_val();
            unsigned succ_idx = 0;
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                const CFGBlock* s = succ.getReachableBlock();
                if (s && !is_const_pruned_cond_edge(b, succ_idx, s)) {
                    if (!reachable.test(s->getBlockID())) {
                        reachable.set(s->getBlockID());
                        stack.push_back(s);
                    }
                }
                ++succ_idx;
            }
        }

        llvm::DenseSet<const Stmt*> cfg_stmts;
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            for (const CFGElement& elem : *b) {
                if (const auto cfg_stmt = elem.getAs<CFGStmt>()) {
                    cfg_stmts.insert(cfg_stmt->getStmt());
                }
            }
        }

        std::vector<CfgState> in_states(num_blocks);
        const unsigned entry_bid = cfg->getEntry().getBlockID();
        in_states[entry_bid].initialized = true;
        for (const ParmVarDecl* param : fn->parameters()) {
            if (param && is_local_tracked_var(param, fn)) {
                in_states[entry_bid].vars[slots.get_root(param)] = ResourceValue::unowned();
            }
        }

        llvm::BitVector in_worklist(num_blocks, false);
        std::deque<const CFGBlock*> worklist;
        worklist.push_back(&cfg->getEntry());
        in_worklist.set(entry_bid);

        const unsigned max_steps = num_blocks * 16 + 64;
        unsigned steps = 0;
        while (!worklist.empty() && steps < max_steps) {
            ++steps;
            const CFGBlock* b = worklist.front();
            worklist.pop_front();
            const unsigned bid = b->getBlockID();
            in_worklist.reset(bid);
            if (!in_states[bid].initialized) continue;

            CfgState cur = in_states[bid];
            for (const CFGElement& elem : *b) {
                if (const auto cfg_stmt = elem.getAs<CFGStmt>()) {
                    eval_stmt(cfg_stmt->getStmt(), fn, cur, false, cfg_stmts, unevaluated,
                              consumed_calls, true);
                } else if (const auto le = elem.getAs<CFGLifetimeEnds>()) {
                    handle_lifetime_end(*le, fn, cur, false);
                }
            }
            if (const Stmt* term_cond = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(term_cond) && !unevaluated.count(term_cond)) {
                    eval_stmt(term_cond, fn, cur, false, cfg_stmts, unevaluated, consumed_calls,
                              true, true);
                }
            }

            if (!b->hasNoReturnElement()) {
                unsigned succ_idx = 0;
                for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                    const CFGBlock* s = succ.getReachableBlock();
                    if (s && !is_const_pruned_cond_edge(b, succ_idx, s) &&
                        reachable.test(s->getBlockID())) {
                        CfgState edge = cur;
                        refine_edge(b, succ_idx, s, fn, edge);
                        const unsigned sid = s->getBlockID();
                        if (in_states[sid].join_from(edge)) {
                            if (!in_worklist.test(sid)) {
                                in_worklist.set(sid);
                                worklist.push_back(s);
                            }
                        }
                    }
                    ++succ_idx;
                }
            }
        }

        // Diagnostic pass over converged block states.
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            if (!in_states[b->getBlockID()].initialized) continue;

            const bool is_noreturn = b->hasNoReturnElement();
            size_t last_stmt_idx = 0;
            if (is_noreturn) {
                for (size_t i = 0; i < b->size(); ++i) {
                    if ((*b)[i].getAs<CFGStmt>()) last_stmt_idx = i;
                }
            }

            CfgState cur = in_states[b->getBlockID()];
            for (size_t i = 0; i < b->size(); ++i) {
                const CFGElement& elem = (*b)[i];
                if (const auto cfg_stmt = elem.getAs<CFGStmt>()) {
                    eval_stmt(cfg_stmt->getStmt(), fn, cur, true, cfg_stmts, unevaluated,
                              consumed_calls, true);
                } else if (const auto le = elem.getAs<CFGLifetimeEnds>()) {
                    const bool diagnose_le = !is_noreturn || i < last_stmt_idx;
                    handle_lifetime_end(*le, fn, cur, diagnose_le);
                }
            }
            if (const Stmt* term_cond = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(term_cond) && !unevaluated.count(term_cond)) {
                    eval_stmt(term_cond, fn, cur, true, cfg_stmts, unevaluated, consumed_calls,
                              true, true);
                }
            }

            if (!is_noreturn) {
                unsigned succ_idx = 0;
                for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                    const CFGBlock* s = succ.getReachableBlock();
                    if (s && !is_const_pruned_cond_edge(b, succ_idx, s) &&
                        reachable.test(s->getBlockID())) {
                        CfgState edge = cur;
                        refine_edge(b, succ_idx, s, fn, edge, !s->hasNoReturnElement());
                    }
                    ++succ_idx;
                }
            }

            // Safety net at CFG Exit block for any open local slot or by-value parameter
            // without CFGLifetimeEnds. Incoming parameters start Unowned, so a by-value
            // ParmVarDecl can only carry BitOpen if a resource was acquired or transferred into
            // it inside the function; reference parameters escape to the caller.
            if (b == &cfg->getExit()) {
                llvm::SmallVector<const Slot*, 8> open_slots;
                for (const auto& [slot, rv] : cur.vars) {
                    if (slot->is_init_obj()) continue;
                    if (slot->has_param_root() && slot->var->getType()->isReferenceType()) continue;
                    if (rv.may_be_open()) open_slots.push_back(slot);
                }
                std::sort(open_slots.begin(), open_slots.end(), CfgState::slot_less);
                for (const Slot* slot : open_slots) {
                    const SourceLocation loc =
                        (slot->is_temp_fd() || slot->is_exchange_result())
                            ? slot->temp_expr->getBeginLoc()
                            : body->getEndLoc();
                    emit_slot(loc, DiagKind::Leak, kDiagLeak, slot);
                }
            }
        }
    }
};

using ResourceLeakGateAction = safecpp_plugin::GateAction<ResourceLeakGateVisitor>;

}  // namespace

static clang::FrontendPluginRegistry::Add<ResourceLeakGateAction>
    safecpp_resource_leak_gate_registration(
        "safecpp-resource-leak-gate",
        "Detect intraprocedural resource handle leaks, double close, mismatched releasers, and "
        "use-after-close via Clang CFG");
