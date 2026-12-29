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

    static ResourceValue unowned() { return ResourceValue{BitUnowned, {}}; }
    static ResourceValue open(llvm::StringRef k) { return ResourceValue{BitOpen, k.str()}; }
    static ResourceValue closed(llvm::StringRef k) { return ResourceValue{BitClosed, k.str()}; }
    static ResourceValue escaped(llvm::StringRef k) { return ResourceValue{BitEscaped, k.str()}; }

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

struct GuardInfo {
    const VarDecl* target = nullptr;
    bool true_means_valid = true;
    bool from_direct_call = false;

    bool operator==(const GuardInfo& other) const {
        return target == other.target && true_means_valid == other.true_means_valid &&
               from_direct_call == other.from_direct_call;
    }
    bool operator!=(const GuardInfo& other) const { return !(*this == other); }
};

enum class RebindFailureAction : uint8_t {
    RestoreTarget,  // dup2/dup3, signalfd(existing_fd): failure preserves pre-call target state
    CloseTarget,    // freopen: failure closes the original stream (and all its prior aliases)
};

struct PendingRebindInfo {
    const VarDecl* target = nullptr;
    RebindFailureAction on_failure = RebindFailureAction::RestoreTarget;
    // Canonical (pointer-sorted) pre-call ResourceValue for each var in target's alias group.
    llvm::SmallVector<std::pair<const VarDecl*, ResourceValue>, 4> saved_states;
    // True when keyed on `target` itself for a direct call in a condition
    // (e.g. `if (dup2(src, dst) < 0)` or `if (!freopen(..., f))`).
    bool direct_call = false;
    // Non-null when the return value overwrote a member of `target`'s own alias group
    // (e.g. `dst = dup2(src, dst)` or `f = freopen(..., f)`).
    const VarDecl* overwritten_var = nullptr;
    // Source location of the self-overwriting assignment (for diagnostics on failure).
    SourceLocation assign_loc;

    bool has_saved_var(const VarDecl* v) const {
        for (const auto& [sv, _] : saved_states) {
            if (sv == v) return true;
        }
        return false;
    }

    bool operator==(const PendingRebindInfo& other) const {
        if (target != other.target || on_failure != other.on_failure ||
            direct_call != other.direct_call || overwritten_var != other.overwritten_var ||
            assign_loc.getRawEncoding() != other.assign_loc.getRawEncoding() ||
            saved_states.size() != other.saved_states.size()) {
            return false;
        }
        for (size_t i = 0; i < saved_states.size(); ++i) {
            if (saved_states[i].first != other.saved_states[i].first ||
                saved_states[i].second.bits != other.saved_states[i].second.bits ||
                saved_states[i].second.kind != other.saved_states[i].second.kind) {
                return false;
            }
        }
        return true;
    }
    bool operator!=(const PendingRebindInfo& other) const { return !(*this == other); }
};

struct AdoptedInfo {
    // Adopted underlying descriptor variable (or nullptr if overwritten/dead after being closed).
    const VarDecl* src_fd = nullptr;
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
    llvm::DenseMap<const VarDecl*, ResourceValue> vars;
    // Canonical must-alias map: maps each non-root member of an alias group to the minimum
    // VarDecl* representative of its group. Roots are not present as keys.
    llvm::DenseMap<const VarDecl*, const VarDecl*> alias_of;
    // Boolean guard variable tracking: e.g., bool ok = (fd >= 0); or bool ok = try_acquire(&h);
    llvm::DenseMap<const VarDecl*, GuardInfo> bool_guards;
    // Lifecycle adoption from fdopen/fdopendir: wrapper -> adopted source fd info.
    // Pending until the wrapper is validated non-null, then retained until release or overwrite.
    llvm::DenseMap<const VarDecl*, AdoptedInfo> adopted_from;
    // Pending conditional rebind/alias results (dup2/dup3, signalfd reconfig, freopen).
    llvm::DenseMap<const VarDecl*, PendingRebindInfo> pending_rebinds;
    // Active local RAII scope-guard variables (e.g. `ScopeGuard g([&fd] { if (fd >= 0) close(fd); });`)
    // mapped to the local variables their wrapped lambda may release when `~g()` runs.
    llvm::DenseMap<const VarDecl*, llvm::SmallVector<const VarDecl*, 2>> raii_guards;
    // Tracked local handles stored inside a local trivial aggregate / non-RAII wrapper variable.
    // Each entry is `(field, var)` where `field` is the direct FieldDecl of the aggregate when
    // known (e.g. from InitListExpr), or nullptr for constructors / nested / joined entries.
    using ContainedList = llvm::SmallVector<std::pair<const FieldDecl*, const VarDecl*>, 4>;
    llvm::DenseMap<const VarDecl*, ContainedList> contained_vars;

    static void canonicalize_contained(ContainedList& list, const VarDecl* self = nullptr) {
        list.erase(
            std::remove_if(list.begin(), list.end(),
                           [self](const std::pair<const FieldDecl*, const VarDecl*>& e) {
                               return !e.second || (e.second == self && e.first == nullptr);
                           }),
            list.end());
        std::sort(list.begin(), list.end(),
                  [](const std::pair<const FieldDecl*, const VarDecl*>& a,
                     const std::pair<const FieldDecl*, const VarDecl*>& b) {
                      const std::less<const void*> lt;
                      if (a.second != b.second) return lt(a.second, b.second);
                      return lt(a.first, b.first);
                  });
        list.erase(std::unique(list.begin(), list.end()), list.end());
    }

    bool any_alias_open(const VarDecl* var) const {
        if (!var) return false;
        for (const VarDecl* m : alias_group(var)) {
            if (get_var(m).may_be_open()) return true;
        }
        return false;
    }

    static bool dense_ptr_maps_equal(
        const llvm::DenseMap<const VarDecl*, const VarDecl*>& a,
        const llvm::DenseMap<const VarDecl*, const VarDecl*>& b) {
        if (a.size() != b.size()) return false;
        for (const auto& [k, v] : a) {
            auto it = b.find(k);
            if (it == b.end() || it->second != v) return false;
        }
        return true;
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
            llvm::SmallPtrSet<const VarDecl*, 4> wrappers;
            for (const auto& [w, _] : adopted_from) wrappers.insert(w);
            for (const auto& [w, _] : other.adopted_from) wrappers.insert(w);

            for (const VarDecl* w : wrappers) {
                const bool this_unowned = (get_var(w).bits == ResourceValue::BitUnowned);
                const bool other_unowned = (other.get_var(w).bits == ResourceValue::BitUnowned);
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
                    const VarDecl* common_src = nullptr;
                    if (a.src_fd == b.src_fd) {
                        common_src = a.src_fd;
                    } else if (a.src_fd && b.src_fd) {
                        const bool aliased_here = are_aliased(a.src_fd, b.src_fd);
                        const bool aliased_there = other.are_aliased(a.src_fd, b.src_fd);
                        if (aliased_here && aliased_there) {
                            common_src = std::less<const VarDecl*>{}(a.src_fd, b.src_fd)
                                             ? a.src_fd
                                             : b.src_fd;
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

        // Lattice join for aggregate contained handles (must run before mutating vars/alias_of):
        // A path where a handle is not open acts as Bottom for that handle in the aggregate;
        // a path where it is open and absent from the aggregate acts as Top (drops the entry).
        if (!contained_vars.empty() || !other.contained_vars.empty()) {
            llvm::SmallPtrSet<const VarDecl*, 4> aggs;
            for (const auto& [agg, _] : contained_vars) aggs.insert(agg);
            for (const auto& [agg, _] : other.contained_vars) aggs.insert(agg);

            for (const VarDecl* agg : aggs) {
                auto it_this = contained_vars.find(agg);
                auto it_other = other.contained_vars.find(agg);
                const ContainedList* list_this =
                    (it_this != contained_vars.end()) ? &it_this->second : nullptr;
                const ContainedList* list_other =
                    (it_other != other.contained_vars.end()) ? &it_other->second : nullptr;

                llvm::SmallPtrSet<const VarDecl*, 4> members;
                if (list_this) {
                    for (const auto& [f, v] : *list_this) {
                        if (v) members.insert(v);
                    }
                }
                if (list_other) {
                    for (const auto& [f, v] : *list_other) {
                        if (v) members.insert(v);
                    }
                }

                ContainedList merged;
                for (const VarDecl* v : members) {
                    llvm::SmallVector<const FieldDecl*, 2> this_fields;
                    bool has_this = false;
                    if (list_this) {
                        for (const auto& [f, m] : *list_this) {
                            if (m == v) {
                                has_this = true;
                                if (f) this_fields.push_back(f);
                            }
                        }
                    }
                    llvm::SmallVector<const FieldDecl*, 2> other_fields;
                    bool has_other = false;
                    if (list_other) {
                        for (const auto& [f, m] : *list_other) {
                            if (m == v) {
                                has_other = true;
                                if (f) other_fields.push_back(f);
                            }
                        }
                    }

                    if (has_this && has_other) {
                        bool any_common_field = false;
                        for (const FieldDecl* f : this_fields) {
                            if (std::find(other_fields.begin(), other_fields.end(), f) !=
                                other_fields.end()) {
                                merged.push_back({f, v});
                                any_common_field = true;
                            }
                        }
                        if (!any_common_field) {
                            merged.push_back({nullptr, v});
                        }
                    } else if (has_this) {
                        if (!other.any_alias_open(v)) {
                            merged.push_back({nullptr, v});
                        }
                    } else if (has_other) {
                        if (!any_alias_open(v)) {
                            merged.push_back({nullptr, v});
                        }
                    }
                }

                canonicalize_contained(merged, agg);
                if (merged.empty()) {
                    if (list_this) {
                        contained_vars.erase(agg);
                        changed = true;
                    }
                } else if (!list_this || *list_this != merged) {
                    contained_vars[agg] = std::move(merged);
                    changed = true;
                }
            }
        }

        for (const auto& [var, val] : other.vars) {
            auto it = vars.find(var);
            if (it == vars.end()) {
                ResourceValue merged = ResourceValue::unowned();
                merged.join_from(val);
                vars.try_emplace(var, std::move(merged));
                changed = true;
            } else {
                changed |= it->second.join_from(val);
            }
        }
        for (auto& [var, val] : vars) {
            if (!other.vars.count(var)) {
                changed |= val.join_from(ResourceValue::unowned());
            }
        }

        // Intersection join for must-alias equivalence classes.
        if (!alias_of.empty()) {
            llvm::SmallPtrSet<const VarDecl*, 8> participants;
            for (const auto& [member, rep] : alias_of) {
                participants.insert(member);
                participants.insert(rep);
            }
            llvm::DenseMap<std::pair<const VarDecl*, const VarDecl*>,
                           llvm::SmallVector<const VarDecl*, 4>>
                buckets;
            for (const VarDecl* v : participants) {
                buckets[{alias_root(v), other.alias_root(v)}].push_back(v);
            }
            llvm::DenseMap<const VarDecl*, const VarDecl*> new_aliases;
            const std::less<const VarDecl*> lt;
            for (const auto& [key, members] : buckets) {
                if (members.size() < 2) continue;
                const VarDecl* new_root = members[0];
                for (size_t i = 1; i < members.size(); ++i) {
                    if (lt(members[i], new_root)) new_root = members[i];
                }
                for (const VarDecl* m : members) {
                    if (m != new_root) new_aliases[m] = new_root;
                }
            }
            if (!dense_ptr_maps_equal(new_aliases, alias_of)) {
                alias_of = std::move(new_aliases);
                changed = true;
            }
        }

        // Intersection join for boolean guards.
        llvm::SmallVector<const VarDecl*, 4> drop_guards;
        for (const auto& [gv, gi] : bool_guards) {
            auto it = other.bool_guards.find(gv);
            if (it == other.bool_guards.end() || it->second != gi) {
                drop_guards.push_back(gv);
            }
        }
        for (const VarDecl* gv : drop_guards) {
            bool_guards.erase(gv);
            changed = true;
        }

        // Intersection join for pending conditional rebinds.
        llvm::SmallVector<const VarDecl*, 4> drop_rebinds;
        for (const auto& [rv, ri] : pending_rebinds) {
            auto it = other.pending_rebinds.find(rv);
            if (it == other.pending_rebinds.end() || it->second != ri) {
                drop_rebinds.push_back(rv);
            }
        }
        for (const VarDecl* rv : drop_rebinds) {
            pending_rebinds.erase(rv);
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

    ResourceValue get_var(const VarDecl* var) const {
        auto it = vars.find(var);
        if (it == vars.end()) return ResourceValue::unowned();
        return it->second;
    }

    const VarDecl* alias_root(const VarDecl* var) const {
        if (auto it = alias_of.find(var); it != alias_of.end()) {
            return it->second;
        }
        return var;
    }

    bool are_aliased(const VarDecl* a, const VarDecl* b) const {
        return a && b && (a == b || alias_root(a) == alias_root(b));
    }

    void add_alias(const VarDecl* a, const VarDecl* b) {
        if (!a || !b) return;
        const VarDecl* ra = alias_root(a);
        const VarDecl* rb = alias_root(b);
        if (ra == rb) return;
        const std::less<const VarDecl*> lt;
        const VarDecl* new_root = lt(ra, rb) ? ra : rb;
        const VarDecl* old_root = (new_root == ra) ? rb : ra;
        alias_of[old_root] = new_root;
        for (auto& [member, rep] : alias_of) {
            if (rep == old_root) rep = new_root;
        }
    }

    void invalidate_guards_for(const VarDecl* target) {
        llvm::SmallVector<const VarDecl*, 4> drop;
        for (const auto& [gv, gi] : bool_guards) {
            if (gi.target == target) drop.push_back(gv);
        }
        for (const VarDecl* gv : drop) bool_guards.erase(gv);
    }

    void invalidate_pending_rebinds_for(const VarDecl* var) {
        if (!var || pending_rebinds.empty()) return;
        llvm::SmallVector<const VarDecl*, 4> drop;
        for (const auto& [k, info] : pending_rebinds) {
            if (k == var || info.target == var || info.has_saved_var(var)) {
                drop.push_back(k);
            }
        }
        for (const VarDecl* k : drop) pending_rebinds.erase(k);
    }

    void invalidate_adoptions_for(const VarDecl* var) {
        if (!var || adopted_from.empty()) return;
        const VarDecl* replacement = nullptr;
        const std::less<const VarDecl*> lt;
        for (const VarDecl* m : alias_group(var)) {
            if (m != var && vars.count(m) && (!replacement || lt(m, replacement))) {
                replacement = m;
            }
        }
        if (auto it = adopted_from.find(var); it != adopted_from.end()) {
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
        llvm::SmallVector<const VarDecl*, 4> drop;
        for (auto& [wrapper, info] : adopted_from) {
            if (info.src_fd == var) {
                if (replacement) {
                    info.src_fd = replacement;
                } else if (info.src_closed) {
                    info.src_fd = nullptr;
                } else {
                    drop.push_back(wrapper);
                }
            }
        }
        for (const VarDecl* w : drop) adopted_from.erase(w);
    }

    void break_aliases_for(const VarDecl* var) {
        if (!var) return;
        if (alias_of.erase(var)) return;
        llvm::SmallVector<const VarDecl*, 4> children;
        for (const auto& [member, rep] : alias_of) {
            if (rep == var) children.push_back(member);
        }
        if (children.empty()) return;
        const std::less<const VarDecl*> lt;
        const VarDecl* new_root = children[0];
        for (size_t i = 1; i < children.size(); ++i) {
            if (lt(children[i], new_root)) new_root = children[i];
        }
        alias_of.erase(new_root);
        for (const VarDecl* child : children) {
            if (child != new_root) alias_of[child] = new_root;
        }
    }

    llvm::SmallVector<const VarDecl*, 4> alias_group(const VarDecl* var) const {
        const VarDecl* root = alias_root(var);
        llvm::SmallVector<const VarDecl*, 4> group;
        group.push_back(root);
        for (const auto& [member, rep] : alias_of) {
            if (rep == root) group.push_back(member);
        }
        return group;
    }

    // If `vd` currently holds Open ownership and another live variable remains in its
    // alias group, transfer Open ownership to a surviving alias and return true.
    bool transfer_open_to_surviving_alias(const VarDecl* vd) {
        if (!vd) return false;
        auto it = vars.find(vd);
        if (it == vars.end() || !it->second.may_be_open()) return false;

        const VarDecl* target = nullptr;
        const std::less<const VarDecl*> lt;
        for (const VarDecl* m : alias_group(vd)) {
            if (m == vd || !vars.count(m)) continue;
            if (!target) {
                target = m;
                continue;
            }
            const bool m_is_param = isa<ParmVarDecl>(m);
            const bool t_is_param = isa<ParmVarDecl>(target);
            if (m_is_param != t_is_param) {
                if (!m_is_param) target = m;
            } else if (lt(m, target)) {
                target = m;
            }
        }
        if (!target) return false;

        ResourceValue& dst_rv = vars[target];
        dst_rv.bits = static_cast<uint8_t>(dst_rv.bits | ResourceValue::BitOpen);
        if (!it->second.kind.empty() && dst_rv.kind != kMixedKind) {
            if (dst_rv.kind.empty()) {
                dst_rv.kind = it->second.kind;
            } else if (dst_rv.kind != it->second.kind) {
                dst_rv.kind = kMixedKind.str();
            }
        }
        it->second.bits = static_cast<uint8_t>(it->second.bits & ~ResourceValue::BitOpen);
        return true;
    }

    // If `vd` currently holds Open ownership and a live local aggregate holds `vd`,
    // transfer Open ownership to a surviving aggregate and return it.
    const VarDecl* transfer_open_to_containing_aggregate(const VarDecl* vd) {
        if (!vd || contained_vars.empty()) return nullptr;
        auto it = vars.find(vd);
        if (it == vars.end() || !it->second.may_be_open()) return nullptr;

        const VarDecl* target = nullptr;
        const std::less<const VarDecl*> lt;
        for (const auto& [agg, entries] : contained_vars) {
            if (agg == vd || !vars.count(agg)) continue;
            bool contains = false;
            for (const auto& [field, member] : entries) {
                if (member == vd) {
                    contains = true;
                    break;
                }
            }
            if (contains && (!target || lt(agg, target))) {
                target = agg;
            }
        }
        if (!target) return nullptr;

        ResourceValue& dst_rv = vars[target];
        dst_rv.bits = static_cast<uint8_t>(dst_rv.bits | ResourceValue::BitOpen);
        if (!it->second.kind.empty() && dst_rv.kind != kMixedKind) {
            if (dst_rv.kind.empty()) {
                dst_rv.kind = it->second.kind;
            } else if (dst_rv.kind != it->second.kind) {
                dst_rv.kind = kMixedKind.str();
            }
        }
        it->second.bits = static_cast<uint8_t>(it->second.bits & ~ResourceValue::BitOpen);
        return target;
    }

    void invalidate_contained_for(const VarDecl* var, const VarDecl* transferred_agg = nullptr) {
        if (!var || contained_vars.empty()) return;
        contained_vars.erase(var);

        const VarDecl* replacement = nullptr;
        const std::less<const VarDecl*> lt;
        for (const VarDecl* m : alias_group(var)) {
            if (m != var && vars.count(m) && (!replacement || lt(m, replacement))) {
                replacement = m;
            }
        }
        if (!replacement) replacement = transferred_agg;

        llvm::SmallVector<const VarDecl*, 4> drop_aggs;
        for (auto& [agg, entries] : contained_vars) {
            bool modified = false;
            ContainedList updated;
            updated.reserve(entries.size());
            for (const auto& [field, member] : entries) {
                if (member != var) {
                    updated.push_back({field, member});
                    continue;
                }
                modified = true;
                if (replacement) {
                    if (agg != replacement || field != nullptr) {
                        updated.push_back({field, replacement});
                    }
                }
            }
            if (modified) {
                canonicalize_contained(updated, agg);
                if (updated.empty()) {
                    drop_aggs.push_back(agg);
                } else {
                    entries = std::move(updated);
                }
            }
        }
        for (const VarDecl* agg : drop_aggs) contained_vars.erase(agg);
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
bool is_global_or_std_ns(const FunctionDecl* fn) {
    if (!fn || isa<CXXMethodDecl>(fn)) return false;
    const DeclContext* dc = fn->getDeclContext();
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
    if (name != "move" && name != "forward") return false;
    return is_global_or_std_ns(fn);
}

const Expr* strip_wrappers(const Expr* expr) {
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
        if (const auto* imp = dyn_cast<ImplicitCastExpr>(expr)) {
            expr = imp->getSubExpr();
            continue;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr); call && is_std_move_or_forward(call)) {
            expr = call->getArg(0);
            continue;
        }
        break;
    }
    return expr;
}

bool is_raii_class(const CXXRecordDecl* record) {
    if (!record || !record->hasDefinition()) return false;
    return !record->hasTrivialDestructor();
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

bool is_local_tracked_var(const VarDecl* var, const FunctionDecl* current_fn) {
    if (!var || var->getType()->isReferenceType()) return false;
    return is_in_current_fn(var, current_fn);
}

bool is_local_ref_var(const VarDecl* var, const FunctionDecl* current_fn) {
    if (!var || isa<ParmVarDecl>(var) || !var->getType()->isReferenceType()) return false;
    return is_in_current_fn(var, current_fn);
}

const VarDecl* resolve_local_ref_expr(const Expr* expr,
                                      const FunctionDecl* fn,
                                      llvm::SmallPtrSetImpl<const VarDecl*>& visited) {
    while (expr) {
        expr = expr->IgnoreParens();
        if (const auto* clean = dyn_cast<ExprWithCleanups>(expr)) {
            expr = clean->getSubExpr();
            continue;
        }
        if (const auto* cast_expr = dyn_cast<CastExpr>(expr);
            cast_expr && cast_expr->isGLValue() && cast_expr->getCastKind() == CK_NoOp) {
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
        const auto* vd = dyn_cast<VarDecl>(ref->getDecl());
        if (!vd) return nullptr;
        if (is_local_tracked_var(vd, fn)) return vd;
        if (is_local_ref_var(vd, fn) && vd->hasInit() && visited.insert(vd).second) {
            return resolve_local_ref_expr(vd->getInit(), fn, visited);
        }
        return nullptr;
    }
    if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
        if (bin->getOpcode() == BO_Assign) {
            return resolve_local_ref_expr(bin->getLHS(), fn, visited);
        }
        if (bin->getOpcode() == BO_Comma) {
            return resolve_local_ref_expr(bin->getRHS(), fn, visited);
        }
        return nullptr;
    }
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
        op && op->getOperator() == OO_Equal && op->isGLValue() && op->getNumArgs() >= 1) {
        return resolve_local_ref_expr(op->getArg(0), fn, visited);
    }
    if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
        llvm::SmallPtrSet<const VarDecl*, 4> visited_true(visited.begin(), visited.end());
        llvm::SmallPtrSet<const VarDecl*, 4> visited_false(visited.begin(), visited.end());
        const VarDecl* t = resolve_local_ref_expr(cond->getTrueExpr(), fn, visited_true);
        if (!t) return nullptr;
        const VarDecl* f = resolve_local_ref_expr(cond->getFalseExpr(), fn, visited_false);
        return (t == f) ? t : nullptr;
    }
    return nullptr;
}

const VarDecl* extract_local_var(const Expr* expr, const FunctionDecl* fn) {
    expr = strip_wrappers(expr);
    if (!expr) return nullptr;
    if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
        if (const auto* vd = dyn_cast<VarDecl>(ref->getDecl())) {
            if (is_local_tracked_var(vd, fn)) return vd;
            if (is_local_ref_var(vd, fn) && vd->hasInit()) {
                llvm::SmallPtrSet<const VarDecl*, 4> visited;
                visited.insert(vd);
                return resolve_local_ref_expr(vd->getInit(), fn, visited);
            }
        }
    }
    return nullptr;
}

// Resolve the local variable whose handle/value is produced by `expr` after its side effects
// have been evaluated. Unlike `extract_local_var`, this unwraps side-effecting expressions
// (`BO_Assign`, `OO_Equal`, `BO_Comma`), non-void explicit casts, `ConditionalOperator` when
// both branches resolve to the same or must-aliased local variable, and non-RAII copy/move
// constructors. When `resolve_member` is true (rvalue handle consumers only, never lvalue
// targets), also resolves `base.field` through `state->contained_vars`.
const VarDecl* extract_result_local_var(const Expr* expr,
                                        const FunctionDecl* fn,
                                        const CfgState* state = nullptr,
                                        bool resolve_member = false) {
    expr = strip_wrappers(expr);
    if (!expr) return nullptr;
    if (const VarDecl* vd = extract_local_var(expr, fn)) return vd;
    if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
        if (!cast_expr->getType()->isVoidType()) {
            return extract_result_local_var(cast_expr->getSubExpr(), fn, state, resolve_member);
        }
        return nullptr;
    }
    if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
        if (bin->getOpcode() == BO_Assign) {
            return extract_result_local_var(bin->getLHS(), fn, state, /*resolve_member=*/false);
        }
        if (bin->getOpcode() == BO_Comma) {
            return extract_result_local_var(bin->getRHS(), fn, state, resolve_member);
        }
        return nullptr;
    }
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
        op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
        return extract_result_local_var(op->getArg(0), fn, state, /*resolve_member=*/false);
    }
    if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
        const VarDecl* t =
            extract_result_local_var(cond->getTrueExpr(), fn, state, resolve_member);
        if (!t) return nullptr;
        const VarDecl* f =
            extract_result_local_var(cond->getFalseExpr(), fn, state, resolve_member);
        if (!f) return nullptr;
        if (t == f || (state && state->are_aliased(t, f))) return t;
        return nullptr;
    }
    if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
        const CXXConstructorDecl* decl = ctor->getConstructor();
        if (decl && !is_raii_class(decl->getParent()) && ctor->getNumArgs() == 1 &&
            decl->isCopyOrMoveConstructor()) {
            return extract_result_local_var(ctor->getArg(0), fn, state, resolve_member);
        }
        return nullptr;
    }
    if (resolve_member && state) {
        if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
            if (const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl())) {
                if (const VarDecl* base =
                        extract_result_local_var(mem->getBase(), fn, state,
                                                 /*resolve_member=*/false)) {
                    if (auto it = state->contained_vars.find(base);
                        it != state->contained_vars.end()) {
                        const VarDecl* matched = nullptr;
                        for (const auto& [f, v] : it->second) {
                            if (f == field) {
                                if (matched && !state->are_aliased(matched, v)) {
                                    return nullptr;
                                }
                                matched = v;
                            }
                        }
                        if (matched) return matched;
                    }
                }
            }
        }
    }
    return nullptr;
}

// Check if an expression is an assignment LHS that escapes (non-local, field, *ptr, array, ref).
bool is_escaping_lhs(const Expr* lhs, const FunctionDecl* fn) {
    lhs = strip_wrappers(lhs);
    if (!lhs) return false;
    if (isa<MemberExpr>(lhs) || isa<ArraySubscriptExpr>(lhs)) return true;
    if (const auto* un = dyn_cast<UnaryOperator>(lhs); un && un->getOpcode() == UO_Deref) {
        return true;
    }
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(lhs)) {
        const OverloadedOperatorKind ok = op->getOperator();
        if (ok == OO_Subscript || ok == OO_Star || ok == OO_Arrow) return true;
    }
    if (const auto* ref = dyn_cast<DeclRefExpr>(lhs)) {
        if (isa<VarDecl>(ref->getDecl())) {
            if (!extract_local_var(ref, fn)) return true;
        }
    }
    return false;
}

bool eval_int_const_expr(const Expr* expr, ASTContext& ctx, int64_t& out) {
    if (!expr) return false;
    expr = expr->IgnoreParenImpCasts();
    Expr::EvalResult res;
    if (expr->EvaluateAsInt(res, ctx)) {
        const llvm::APSInt val = res.Val.getInt();
        if (val.isSignedIntN(64)) {
            out = val.getSExtValue();
            return true;
        }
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

// Pre-collect acquirer CallExprs whose return value is consumed (not discarded).
class ConsumedAcquirerCollector : public RecursiveASTVisitor<ConsumedAcquirerCollector> {
    ASTContext& context;
    const FunctionDecl* fn;
    llvm::DenseSet<const CallExpr*>& consumed;
    llvm::DenseSet<const Stmt*>& release_arg_commas;
    const llvm::DenseSet<const Stmt*>& unevaluated;

    void mark_release_arg_commas(const Expr* expr) {
        expr = strip_wrappers(expr);
        if (!expr || unevaluated.count(expr)) return;
        if (isa<DeclRefExpr>(expr)) {
            release_arg_commas.insert(expr);
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType()) {
                mark_release_arg_commas(cast_expr->getSubExpr());
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr); bin && bin->getOpcode() == BO_Comma) {
            release_arg_commas.insert(bin);
            mark_release_arg_commas(bin->getRHS());
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            const VarDecl* t = extract_result_local_var(cond->getTrueExpr(), fn);
            const VarDecl* f = extract_result_local_var(cond->getFalseExpr(), fn);
            if (t && t == f) {
                mark_release_arg_commas(cond->getTrueExpr());
                mark_release_arg_commas(cond->getFalseExpr());
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent()) && ctor->getNumArgs() == 1 &&
                decl->isCopyOrMoveConstructor()) {
                mark_release_arg_commas(ctor->getArg(0));
            }
            return;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr); mem && !mem->isArrow()) {
            mark_release_arg_commas(mem->getBase());
            return;
        }
    }

    void mark_consumed_expr(const Expr* expr) {
        expr = strip_wrappers(expr);
        if (!expr) return;
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (!acquire_return_kind(call, context).empty() ||
                is_freopen_fn(call->getDirectCallee())) {
                consumed.insert(call);
            }
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            mark_consumed_expr(cond->getTrueExpr());
            mark_consumed_expr(cond->getFalseExpr());
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                mark_consumed_expr(bin->getRHS());
            } else if (bin->getOpcode() == BO_Assign) {
                mark_consumed_expr(bin->getRHS());
            }
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType()) {
                mark_consumed_expr(cast_expr->getSubExpr());
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            for (const Expr* arg : ctor->arguments()) mark_consumed_expr(arg);
            return;
        }
        if (const auto* init_list = dyn_cast<InitListExpr>(expr)) {
            for (const Expr* init : init_list->inits()) mark_consumed_expr(init);
            return;
        }
    }

public:
    ConsumedAcquirerCollector(ASTContext& context,
                              const FunctionDecl* fn,
                              llvm::DenseSet<const CallExpr*>& consumed,
                              llvm::DenseSet<const Stmt*>& release_arg_commas,
                              const llvm::DenseSet<const Stmt*>& unevaluated)
        : context(context),
          fn(fn),
          consumed(consumed),
          release_arg_commas(release_arg_commas),
          unevaluated(unevaluated) {}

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
            mark_consumed_expr(op->getRHS());
        }
        return true;
    }

    bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr* op) {
        if (op && !unevaluated.count(op) && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            mark_consumed_expr(op->getArg(1));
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
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const bool is_rel = !find_param_annotation(decl, i, kReleasePrefix).empty();
                const bool is_esc = !find_param_annotation(decl, i, kEscapePrefix).empty();
                if (is_rel) mark_release_arg_commas(ctor->getArg(i));
                if (is_esc || is_rel) {
                    mark_consumed_expr(ctor->getArg(i));
                }
            }
        }
        return true;
    }

    bool VisitInitListExpr(InitListExpr* init_list) {
        if (!init_list || unevaluated.count(init_list)) return true;
        if (init_list->getType()->isRecordType() || init_list->getType()->isArrayType()) {
            for (const Expr* init : init_list->inits()) mark_consumed_expr(init);
        }
        return true;
    }

    bool VisitCallExpr(CallExpr* call) {
        if (!call || unevaluated.count(call)) return true;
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
    const FunctionDecl* fn;
    llvm::DenseSet<const Stmt*>& escaped_exprs;
    const llvm::DenseSet<const Stmt*>& unevaluated;

    void collect_expr(const Expr* expr, bool in_cond) {
        expr = strip_wrappers(expr);
        if (!expr || unevaluated.count(expr)) return;
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            collect_expr(cond->getTrueExpr(), true);
            collect_expr(cond->getFalseExpr(), true);
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType()) {
                collect_expr(cast_expr->getSubExpr(), in_cond);
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            for (const Expr* arg : ctor->arguments()) {
                collect_expr(arg, in_cond);
            }
            return;
        }
        if (const auto* init_list = dyn_cast<InitListExpr>(expr)) {
            for (const Expr* init : init_list->inits()) {
                collect_expr(init, in_cond);
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                collect_expr(bin->getRHS(), in_cond);
                return;
            }
            if (bin->getOpcode() == BO_Assign && in_cond) {
                if (extract_result_local_var(bin->getLHS(), fn)) {
                    escaped_exprs.insert(bin);
                }
                return;
            }
            return;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            if (in_cond && extract_result_local_var(op->getArg(0), fn)) {
                escaped_exprs.insert(op);
            }
            return;
        }
        if (in_cond) {
            if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
                if (extract_local_var(ref, fn)) {
                    escaped_exprs.insert(ref);
                }
            } else if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
                       op && op->getOperator() == OO_Call) {
                escaped_exprs.insert(op);
            }
        }
    }

public:
    EscapedCondBranchCollector(const FunctionDecl* fn,
                               llvm::DenseSet<const Stmt*>& escaped_exprs,
                               const llvm::DenseSet<const Stmt*>& unevaluated)
        : fn(fn), escaped_exprs(escaped_exprs), unevaluated(unevaluated) {}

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
            is_escaping_lhs(op->getLHS(), fn)) {
            collect_expr(op->getRHS(), false);
        }
        return true;
    }

    bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr* op) {
        if (op && !unevaluated.count(op) && op->getOperator() == OO_Equal &&
            op->getNumArgs() >= 2 && is_escaping_lhs(op->getArg(0), fn)) {
            collect_expr(op->getArg(1), false);
        }
        return true;
    }
};

struct LambdaCaptureSummary {
    // Tracked local variables in the enclosing function captured by reference
    // that the lambda body may release or escape.
    llvm::SmallVector<const VarDecl*, 4> ref_releasing_vars;
    // Tracked local variables in the enclosing function captured by reference
    // that the lambda body directly returns (e.g., `[&fd] { return fd; }`).
    llvm::SmallVector<const VarDecl*, 4> ref_returned_vars;
};

// Analyze a lambda body to determine which by-reference captured variables of the enclosing
// function may be released, escaped, or directly returned by invoking the lambda.
class LambdaBodyEffectAnalyzer : public RecursiveASTVisitor<LambdaBodyEffectAnalyzer> {
    const FunctionDecl* current_op;
    const LambdaExpr* root_lam;
    const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& known_summaries;
    llvm::DenseMap<const VarDecl*, const VarDecl*> tracked;
    llvm::SmallPtrSet<const VarDecl*, 4> releasing;
    llvm::SmallPtrSet<const VarDecl*, 4> returned;
    unsigned nested_depth = 0;

    const LambdaCaptureSummary* lookup_lambda_summary(QualType qt) const {
        if (qt.isNull()) return nullptr;
        qt = qt.getNonReferenceType();
        if (qt->isPointerType()) qt = qt->getPointeeType();
        const CXXRecordDecl* rec = qt->getAsCXXRecordDecl();
        if (!rec || !rec->isLambda()) return nullptr;
        auto it = known_summaries.find(rec);
        return (it != known_summaries.end()) ? &it->second : nullptr;
    }

    void mark_releasing_lambda_expr(const Expr* expr) {
        if (!expr) return;
        if (const LambdaCaptureSummary* sum = lookup_lambda_summary(expr->getType())) {
            for (const VarDecl* vd : sum->ref_releasing_vars) {
                releasing.insert(vd);
            }
        }
    }

    const VarDecl* resolve_tracked(const Expr* expr) const {
        expr = strip_wrappers(expr);
        if (!expr) return nullptr;
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType()) {
                return resolve_tracked(cast_expr->getSubExpr());
            }
            return nullptr;
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* vd = dyn_cast<VarDecl>(ref->getDecl())) {
                if (auto it = tracked.find(vd); it != tracked.end()) {
                    return it->second;
                }
            }
            return nullptr;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) return resolve_tracked(bin->getRHS());
            if (bin->getOpcode() == BO_Assign) return resolve_tracked(bin->getLHS());
            return nullptr;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
            return resolve_tracked(op->getArg(0));
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && is_global_or_std_ns(callee) && callee->getIdentifier() &&
                callee->getName() == "exchange" && call->getNumArgs() >= 1) {
                return resolve_tracked(call->getArg(0));
            }
        }
        return nullptr;
    }

    void collect_tracked_in_expr(const Expr* expr,
                                 llvm::SmallVectorImpl<const VarDecl*>& out,
                                 bool allow_addr_of = false) const {
        expr = strip_wrappers(expr);
        if (!expr) return;
        if (const VarDecl* vd = resolve_tracked(expr)) {
            out.push_back(vd);
            return;
        }
        if (allow_addr_of) {
            if (const auto* un = dyn_cast<UnaryOperator>(expr);
                un && un->getOpcode() == UO_AddrOf) {
                collect_tracked_in_expr(un->getSubExpr(), out, false);
                return;
            }
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            collect_tracked_in_expr(cond->getTrueExpr(), out, allow_addr_of);
            collect_tracked_in_expr(cond->getFalseExpr(), out, allow_addr_of);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                collect_tracked_in_expr(bin->getRHS(), out, allow_addr_of);
            }
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType()) {
                collect_tracked_in_expr(cast_expr->getSubExpr(), out, allow_addr_of);
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            for (const Expr* arg : ctor->arguments()) {
                collect_tracked_in_expr(arg, out, false);
            }
            return;
        }
        if (const auto* init_list = dyn_cast<InitListExpr>(expr)) {
            for (const Expr* init : init_list->inits()) {
                collect_tracked_in_expr(init, out, false);
            }
            return;
        }
    }

    void mark_releasing_expr(const Expr* expr, bool allow_addr_of = false) {
        llvm::SmallVector<const VarDecl*, 4> vars;
        collect_tracked_in_expr(expr, vars, allow_addr_of);
        for (const VarDecl* vd : vars) {
            releasing.insert(vd);
        }
    }

    void handle_assign(const Expr* lhs, const Expr* rhs) {
        lhs = strip_wrappers(lhs);
        if (!lhs || !rhs) return;
        if (const auto* ref = dyn_cast<DeclRefExpr>(lhs)) {
            if (const auto* lhs_vd = dyn_cast<VarDecl>(ref->getDecl())) {
                if (current_op && is_in_current_fn(lhs_vd, current_op)) {
                    if (const VarDecl* outer = resolve_tracked(rhs)) {
                        tracked[lhs_vd] = outer;
                    }
                    return;
                }
                if (auto it = tracked.find(lhs_vd); it != tracked.end()) {
                    llvm::SmallVector<const VarDecl*, 4> rhs_vars;
                    collect_tracked_in_expr(rhs, rhs_vars, false);
                    for (const VarDecl* vd : rhs_vars) {
                        if (vd != it->second) releasing.insert(vd);
                    }
                    return;
                }
            }
        }
        // Assigning a captured handle into a global, member, array, dereferenced pointer,
        // or another outer captured reference transfers/escapes it.
        mark_releasing_expr(rhs, false);
        mark_releasing_lambda_expr(rhs);
    }

public:
    LambdaBodyEffectAnalyzer(
        const FunctionDecl* current_op,
        const LambdaExpr* root_lam,
        const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& known_summaries,
        const llvm::DenseMap<const VarDecl*, const VarDecl*>& initial_tracked)
        : current_op(current_op),
          root_lam(root_lam),
          known_summaries(known_summaries),
          tracked(initial_tracked) {}

    void collect_into(LambdaCaptureSummary& summary) const {
        for (const VarDecl* vd : releasing) {
            if (std::find(summary.ref_releasing_vars.begin(), summary.ref_releasing_vars.end(),
                          vd) == summary.ref_releasing_vars.end()) {
                summary.ref_releasing_vars.push_back(vd);
            }
        }
        for (const VarDecl* vd : returned) {
            if (std::find(summary.ref_returned_vars.begin(), summary.ref_returned_vars.end(),
                          vd) == summary.ref_returned_vars.end()) {
                summary.ref_returned_vars.push_back(vd);
            }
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
        auto cap_it = nested->capture_begin();
        auto init_it = nested->capture_init_begin();
        for (; cap_it != nested->capture_end() && init_it != nested->capture_init_end();
             ++cap_it, ++init_it) {
            const LambdaCapture& cap = *cap_it;
            const Expr* init = *init_it;
            if (!init) continue;
            if (cap.capturesVariable()) {
                if (const VarDecl* outer = resolve_tracked(init)) {
                    if (cap.getCaptureKind() == LCK_ByCopy) {
                        releasing.insert(outer);
                    } else if (cap.getCaptureKind() == LCK_ByRef) {
                        if (const auto* inner_vd = dyn_cast<VarDecl>(cap.getCapturedVar())) {
                            tracked[inner_vd] = outer;
                        }
                    }
                    continue;
                }
            }
            TraverseStmt(const_cast<Expr*>(init));
        }
        ++nested_depth;
        const FunctionDecl* saved_op = current_op;
        current_op = nested->getCallOperator();
        TraverseStmt(nested->getBody());
        current_op = saved_op;
        --nested_depth;
        return true;
    }

    bool VisitVarDecl(VarDecl* vd) {
        if (vd && vd->hasInit()) {
            if (const VarDecl* outer = resolve_tracked(vd->getInit())) {
                tracked[vd] = outer;
            }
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
            mark_releasing_lambda_expr(mcall->getImplicitObjectArgument());
        }
        for (const Expr* arg : call->arguments()) {
            mark_releasing_lambda_expr(arg);
        }
        const FunctionDecl* callee = call->getDirectCallee();
        if (!callee) {
            // Indirect or unresolved/dependent call (e.g., function pointer or generic callable).
            for (const Expr* arg : call->arguments()) {
                mark_releasing_expr(arg, true);
            }
            return true;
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
        for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
            if (!is_lambda_copy_or_move) {
                mark_releasing_lambda_expr(ctor->getArg(i));
            }
            const bool annotated =
                decl && (!find_param_annotation(decl, i, kReleasePrefix).empty() ||
                         !find_param_annotation(decl, i, kEscapePrefix).empty());
            if (raii || annotated) {
                mark_releasing_expr(ctor->getArg(i), annotated);
            }
        }
        return true;
    }

    bool VisitInitListExpr(InitListExpr* init_list) {
        if (!init_list) return true;
        const CXXRecordDecl* rec = init_list->getType()->getAsCXXRecordDecl();
        if (is_raii_class(rec) || init_list->getType()->isArrayType()) {
            for (const Expr* init : init_list->inits()) {
                mark_releasing_expr(init, false);
                mark_releasing_lambda_expr(init);
            }
        }
        return true;
    }

    bool VisitReturnStmt(ReturnStmt* ret) {
        if (nested_depth == 0 && ret && ret->getRetValue()) {
            mark_releasing_lambda_expr(ret->getRetValue());
            llvm::SmallVector<const VarDecl*, 4> vars;
            collect_tracked_in_expr(ret->getRetValue(), vars, false);
            for (const VarDecl* vd : vars) {
                returned.insert(vd);
            }
        }
        return true;
    }
};

// Pre-collect summaries for all lambdas constructed directly inside `fn`.
class LambdaSummaryCollector : public RecursiveASTVisitor<LambdaSummaryCollector> {
    const FunctionDecl* fn;
    llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& summaries;
    const llvm::DenseSet<const Stmt*>& unevaluated;

    bool has_known_releasing_lambda(QualType qt) const {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType();
        if (qt->isPointerType()) qt = qt->getPointeeType();
        const CXXRecordDecl* rec = qt->getAsCXXRecordDecl();
        if (!rec || !rec->isLambda()) return false;
        auto it = summaries.find(rec);
        return it != summaries.end() && !it->second.ref_releasing_vars.empty();
    }

    void summarize_lambda(const LambdaExpr* lam) {
        if (!lam || unevaluated.count(lam)) return;
        const CXXRecordDecl* cls = lam->getLambdaClass();
        if (!cls) return;

        llvm::DenseMap<const VarDecl*, const VarDecl*> tracked;
        bool captures_releasing_lambda = false;
        auto cap_it = lam->capture_begin();
        auto init_it = lam->capture_init_begin();
        for (; cap_it != lam->capture_end() && init_it != lam->capture_init_end();
             ++cap_it, ++init_it) {
            const LambdaCapture& cap = *cap_it;
            const Expr* init = *init_it;
            if (!init || !cap.capturesVariable()) continue;
            if (has_known_releasing_lambda(init->getType())) {
                captures_releasing_lambda = true;
            }
            if (cap.getCaptureKind() != LCK_ByRef) continue;
            const VarDecl* outer_vd = extract_result_local_var(init, fn);
            if (!outer_vd) continue;
            if (const auto* inner_vd = dyn_cast<VarDecl>(cap.getCapturedVar())) {
                tracked[inner_vd] = outer_vd;
            }
        }
        if (tracked.empty() && !captures_releasing_lambda) return;

        LambdaCaptureSummary summary;
        const CXXMethodDecl* op = lam->getCallOperator();
        bool analyzed_spec = false;
        if (op) {
            if (const FunctionTemplateDecl* tmpl = op->getDescribedFunctionTemplate()) {
                for (const FunctionDecl* spec : tmpl->specializations()) {
                    if (!spec || !spec->hasBody() || spec->isDependentContext()) continue;
                    LambdaBodyEffectAnalyzer analyzer(spec, lam, summaries, tracked);
                    analyzer.TraverseStmt(spec->getBody());
                    analyzer.collect_into(summary);
                    analyzed_spec = true;
                }
            }
        }
        if (!analyzed_spec && lam->getBody()) {
            LambdaBodyEffectAnalyzer analyzer(op, lam, summaries, tracked);
            analyzer.TraverseStmt(lam->getBody());
            analyzer.collect_into(summary);
        }
        summaries[cls] = std::move(summary);
    }

public:
    LambdaSummaryCollector(const FunctionDecl* fn,
                           llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>& summaries,
                           const llvm::DenseSet<const Stmt*>& unevaluated)
        : fn(fn), summaries(summaries), unevaluated(unevaluated) {}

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
    llvm::DenseSet<std::tuple<unsigned, uint8_t, unsigned>> reported;
    const llvm::DenseSet<const Stmt*>* current_escaped_cond_exprs = nullptr;
    const llvm::DenseSet<const Stmt*>* current_release_arg_commas = nullptr;
    const llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary>* current_lambda_summaries =
        nullptr;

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
    void emit(SourceLocation loc,
              DiagKind kind,
              llvm::StringRef message,
              SourceLocation key_loc = SourceLocation(),
              SourceRange range = SourceRange()) {
        if (!safecpp_plugin::is_in_scope(context, checkout, loc)) return;
        const auto& sm = context.getSourceManager();
        const SourceLocation exp = sm.getExpansionLoc(loc);
        const SourceLocation key_exp =
            key_loc.isValid() ? sm.getExpansionLoc(key_loc) : SourceLocation();
        if (!reported
                 .insert({exp.getRawEncoding(), static_cast<uint8_t>(kind),
                          key_exp.getRawEncoding()})
                 .second) {
            return;
        }
        warnings.report(context, exp, message, range);
    }

    // Extract out-param target local variable from `&v` or `v` (for pointer or reference out-param).
    const VarDecl* extract_out_param_var(const Expr* arg,
                                         const ParmVarDecl* param,
                                         const FunctionDecl* fn) const {
        arg = strip_wrappers(arg);
        if (!arg || !param) return nullptr;
        if (param->getType()->isReferenceType()) {
            return extract_local_var(arg, fn);
        }
        if (param->getType()->isPointerType()) {
            if (const auto* un = dyn_cast<UnaryOperator>(arg);
                un && un->getOpcode() == UO_AddrOf) {
                return extract_local_var(un->getSubExpr(), fn);
            }
        }
        return nullptr;
    }

    // Extract a local variable being checked in a condition, including `(fd = open(...))`,
    // `(do_log(), fd)`, `dup2(src, dst)` / `dup3(src, dst, flags)`, `signalfd(fd, ...)`, and
    // `freopen(..., f)`.
    const VarDecl* extract_checked_var(const Expr* expr,
                                       const FunctionDecl* fn,
                                       bool* from_direct_call = nullptr) const {
        expr = strip_wrappers(expr);
        if (!expr) return nullptr;
        if (const auto* vd = extract_local_var(expr, fn)) return vd;
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Assign) {
                return extract_result_local_var(bin->getLHS(), fn);
            }
            if (bin->getOpcode() == BO_Comma) {
                return extract_checked_var(bin->getRHS(), fn, from_direct_call);
            }
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
            return extract_result_local_var(op->getArg(0), fn);
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
                int64_t cval = 0;
                if (!eval_int_const(call->getArg(1), cval)) {
                    if (from_direct_call) *from_direct_call = true;
                    return extract_result_local_var(call->getArg(1), fn);
                }
            }
            if (is_signalfd_reconfig_call(call, context)) {
                if (from_direct_call) *from_direct_call = true;
                return extract_result_local_var(call->getArg(0), fn);
            }
            if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
                if (from_direct_call) *from_direct_call = true;
                return extract_result_local_var(call->getArg(2), fn);
            }
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            return extract_checked_var(cast_expr->getSubExpr(), fn, from_direct_call);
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

    bool is_fd_kind(const VarDecl* var, const CfgState& state) const {
        const ResourceValue rv = state.get_var(var);
        if (rv.kind == "fd") return true;
        return false;
    }

    // Extract a validity guard from a boolean condition expression.
    // Returns true if `cond` tests whether `out_var` is valid (true_means_valid = true)
    // or invalid (true_means_valid = false).
    bool extract_guard(const Expr* cond,
                       const FunctionDecl* fn,
                       const CfgState& state,
                       GuardInfo& out) const {
        if (!cond) return false;
        bool negate = false;
        while (cond) {
            cond = strip_wrappers(cond);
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
            if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(cond);
                cast_expr && cast_expr->getType()->isBooleanType()) {
                cond = cast_expr->getSubExpr();
                continue;
            }
            break;
        }
        if (!cond) return false;

        // Direct variable: `if (f)` / `if (!f)` or `if (ok)` (bool guard var).
        bool direct_call = false;
        if (const VarDecl* vd = extract_checked_var(cond, fn, &direct_call)) {
            if (!direct_call) {
                if (auto it = state.bool_guards.find(vd); it != state.bool_guards.end()) {
                    out = it->second;
                    if (negate) out.true_means_valid = !out.true_means_valid;
                    return true;
                }
            }
            // Pointer types (or non-fd custom handles) use truthiness for validity.
            if (vd->getType()->isPointerType() ||
                (!is_fd_kind(vd, state) && !vd->getType()->isBooleanType())) {
                // For `int` fd, `if (fd)` is NOT a valid failure check because 0 (stdin) is valid.
                if (vd->getType()->isIntegerType() && !state.vars.count(vd)) return false;
                if (is_fd_kind(vd, state)) return false;
                out = GuardInfo{vd, !negate, direct_call};
                return true;
            }
            return false;
        }

        // Direct bool-returning out-param acquirer call: `if (try_acquire(&h))` / `if (!try_acquire(&h))`
        if (const auto* call = dyn_cast<CallExpr>(cond)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && call->getType()->isBooleanType()) {
                const unsigned offset = call_arg_offset(call, callee);
                for (unsigned p = 0; p < callee->getNumParams() && (p + offset) < call->getNumArgs();
                     ++p) {
                    if (!find_param_annotation(callee, p, kAcquirePrefix).empty()) {
                        if (const VarDecl* vd = extract_out_param_var(
                                call->getArg(p + offset), callee->getParamDecl(p), fn)) {
                            out = GuardInfo{vd, !negate, false};
                            return true;
                        }
                    }
                }
            }
            return false;
        }

        // Binary comparison: `fd < 0`, `fd >= 0`, `fd == -1`, `f == nullptr`, `f != nullptr`, etc.
        if (const auto* bin = dyn_cast<BinaryOperator>(cond); bin && bin->isComparisonOp()) {
            const BinaryOperatorKind op = bin->getOpcode();
            const Expr* lhs = bin->getLHS();
            const Expr* rhs = bin->getRHS();

            bool cmp_direct_call = false;
            const VarDecl* vd = extract_checked_var(lhs, fn, &cmp_direct_call);
            const Expr* other = rhs;
            BinaryOperatorKind norm_op = op;
            if (!vd) {
                cmp_direct_call = false;
                vd = extract_checked_var(rhs, fn, &cmp_direct_call);
                other = lhs;
                switch (op) {
                    case BO_LT: norm_op = BO_GT; break;
                    case BO_LE: norm_op = BO_GE; break;
                    case BO_GT: norm_op = BO_LT; break;
                    case BO_GE: norm_op = BO_LE; break;
                    default: norm_op = op; break;
                }
            }
            if (!vd) return false;

            bool matched = false;
            bool true_is_valid = true;

            if (vd->getType()->isPointerType()) {
                if (is_null_literal(other)) {
                    if (norm_op == BO_EQ) {
                        matched = true;
                        true_is_valid = false;
                    } else if (norm_op == BO_NE) {
                        matched = true;
                        true_is_valid = true;
                    }
                }
            } else if (vd->getType()->isIntegerType()) {
                int64_t cval = 0;
                if (eval_int_const(other, cval)) {
                    if (cval == 0) {
                        if (norm_op == BO_LT) {
                            matched = true;
                            true_is_valid = false;
                        } else if (norm_op == BO_GE) {
                            matched = true;
                            true_is_valid = true;
                        } else if (!is_fd_kind(vd, state)) {
                            if (norm_op == BO_EQ) {
                                matched = true;
                                true_is_valid = false;
                            } else if (norm_op == BO_NE) {
                                matched = true;
                                true_is_valid = true;
                            }
                        }
                    } else if (cval == -1) {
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
                out = GuardInfo{vd, negate ? !true_is_valid : true_is_valid, cmp_direct_call};
                return true;
            }
        }

        return false;
    }

    void check_use_after_close(const VarDecl* var,
                               SourceLocation loc,
                               const CfgState& state,
                               bool diagnose) {
        if (!diagnose || !var) return;
        if (state.get_var(var).may_be_closed()) {
            emit(loc, DiagKind::UseAfterClose, kDiagUseAfterClose, var->getLocation());
        }
    }

    // Escape a tracked variable (mark as Escaped across its alias group if open).
    void escape_var(const VarDecl* var, SourceLocation loc, CfgState& state, bool diagnose) {
        if (!var) return;
        check_use_after_close(var, loc, state, diagnose);
        escape_var_if_open(var, state);
    }

    // Transition an open tracked variable (its aliases, and any handles contained inside a
    // local aggregate) to Escaped without emitting UAC.
    void escape_var_if_open(const VarDecl* var, CfgState& state) const {
        if (!var) return;
        llvm::SmallVector<const VarDecl*, 8> worklist;
        llvm::SmallPtrSet<const VarDecl*, 8> visited;
        worklist.push_back(var);
        while (!worklist.empty()) {
            const VarDecl* cur = worklist.pop_back_val();
            if (!visited.insert(cur).second) continue;
            const auto group = state.alias_group(cur);
            for (const VarDecl* member : group) {
                visited.insert(member);
                state.invalidate_pending_rebinds_for(member);
                auto it = state.vars.find(member);
                if (it != state.vars.end() && it->second.may_be_open()) {
                    it->second.bits = static_cast<uint8_t>(
                        (it->second.bits & ~ResourceValue::BitOpen) | ResourceValue::BitEscaped);
                }
                if (auto cit = state.contained_vars.find(member);
                    cit != state.contained_vars.end()) {
                    for (const auto& [field, contained] : cit->second) {
                        if (contained && !visited.count(contained)) {
                            worklist.push_back(contained);
                        }
                    }
                }
            }
        }
    }

    const LambdaCaptureSummary* find_lambda_summary_for_type(QualType qt) const {
        if (!current_lambda_summaries || qt.isNull()) return nullptr;
        qt = qt.getNonReferenceType();
        if (qt->isPointerType()) {
            qt = qt->getPointeeType();
        }
        const CXXRecordDecl* rec = qt->getAsCXXRecordDecl();
        if (!rec || !rec->isLambda()) return nullptr;
        auto it = current_lambda_summaries->find(rec);
        if (it == current_lambda_summaries->end()) return nullptr;
        return &it->second;
    }

    // If `expr` carries a local lambda whose body releases/escapes by-ref captured handles,
    // mark those captured handles as Escaped when the lambda is invoked or handed off.
    void escape_lambda_releases_in_expr(const Expr* expr, CfgState& state) const {
        if (!expr || !current_lambda_summaries) return;
        if (const LambdaCaptureSummary* sum = find_lambda_summary_for_type(expr->getType())) {
            for (const VarDecl* vd : sum->ref_releasing_vars) {
                escape_var_if_open(vd, state);
            }
            return;
        }
        expr = strip_wrappers(expr);
        if (!expr) return;
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            escape_lambda_releases_in_expr(cond->getTrueExpr(), state);
            escape_lambda_releases_in_expr(cond->getFalseExpr(), state);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr); bin && bin->getOpcode() == BO_Comma) {
            escape_lambda_releases_in_expr(bin->getRHS(), state);
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr);
            cast_expr && !cast_expr->getType()->isVoidType()) {
            escape_lambda_releases_in_expr(cast_expr->getSubExpr(), state);
            return;
        }
    }

    void collect_lambda_releases_in_record(const CXXRecordDecl* rec,
                                           llvm::SmallVectorImpl<const VarDecl*>& out,
                                           unsigned depth = 0) const {
        if (!rec || !rec->hasDefinition() || !current_lambda_summaries || depth > 4) return;
        if (rec->isLambda()) {
            if (auto it = current_lambda_summaries->find(rec);
                it != current_lambda_summaries->end()) {
                for (const VarDecl* vd : it->second.ref_releasing_vars) {
                    if (std::find(out.begin(), out.end(), vd) == out.end()) {
                        out.push_back(vd);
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
                collect_lambda_releases_in_record(frec, out, depth + 1);
            }
        }
        for (const CXXBaseSpecifier& base : rec->bases()) {
            if (const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl()) {
                collect_lambda_releases_in_record(brec, out, depth + 1);
            }
        }
    }

    // Recursively mark any handles returned via direct ref / wrapper ctor / init-list as escaped.
    // ConditionalOperator branches are escaped per-branch during CFG evaluation before joining.
    void escape_return_expr(const Expr* expr,
                            const FunctionDecl* fn,
                            CfgState& state,
                            bool diagnose) {
        escape_lambda_releases_in_expr(expr, state);
        expr = strip_wrappers(expr);
        if (!expr) return;
        if (const VarDecl* vd = extract_local_var(expr, fn)) {
            escape_var(vd, expr->getBeginLoc(), state, diagnose);
            return;
        }
        if (isa<MemberExpr>(expr)) {
            if (const VarDecl* vd =
                    extract_result_local_var(expr, fn, &state, /*resolve_member=*/true)) {
                escape_var(vd, expr->getBeginLoc(), state, diagnose);
            }
            return;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Call && op->getNumArgs() >= 1) {
            if (const LambdaCaptureSummary* sum =
                    find_lambda_summary_for_type(op->getArg(0)->getType())) {
                for (const VarDecl* vd : sum->ref_returned_vars) {
                    escape_var(vd, expr->getBeginLoc(), state, diagnose);
                }
            }
            return;
        }
        if (isa<ConditionalOperator>(expr)) {
            return;
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType()) {
                escape_return_expr(cast_expr->getSubExpr(), fn, state, diagnose);
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            for (const Expr* arg : ctor->arguments()) {
                escape_return_expr(arg, fn, state, diagnose);
            }
            return;
        }
        if (const auto* init_list = dyn_cast<InitListExpr>(expr)) {
            for (const Expr* init : init_list->inits()) {
                escape_return_expr(init, fn, state, diagnose);
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) {
                escape_return_expr(bin->getRHS(), fn, state, diagnose);
            } else if (bin->getOpcode() == BO_Assign) {
                if (const VarDecl* vd = extract_result_local_var(bin->getLHS(), fn, &state)) {
                    escape_var(vd, bin->getBeginLoc(), state, diagnose);
                }
            }
            return;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            if (const VarDecl* vd = extract_result_local_var(op->getArg(0), fn, &state)) {
                escape_var(vd, op->getBeginLoc(), state, diagnose);
            }
            return;
        }
    }

    void close_adopted_fd_group(const VarDecl* src_fd, bool confirmed, CfgState& state) const {
        if (!src_fd) return;
        for (const VarDecl* fd_member : state.alias_group(src_fd)) {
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
        // Any other live wrapper still linked to this descriptor must also know it is now closed.
        for (auto& [other_wrapper, other_info] : state.adopted_from) {
            if (other_info.src_fd && state.are_aliased(other_info.src_fd, src_fd)) {
                other_info.src_closed = true;
            }
        }
    }

    void handle_release(const Expr* arg,
                        llvm::StringRef expected_kind,
                        SourceLocation call_loc,
                        const FunctionDecl* fn,
                        CfgState& state,
                        bool diagnose) {
        const VarDecl* var = extract_result_local_var(arg, fn, &state, /*resolve_member=*/true);
        if (!var) return;

        const auto group = state.alias_group(var);
        bool any_closed = false;
        bool any_open = false;
        std::string active_kind;
        for (const VarDecl* member : group) {
            const ResourceValue rv = state.get_var(member);
            if (rv.may_be_closed()) any_closed = true;
            if (rv.may_be_open()) any_open = true;
            if (!rv.kind.empty()) {
                if (active_kind.empty()) active_kind = rv.kind;
                else if (active_kind != rv.kind) active_kind = kMixedKind.str();
            }
        }

        // Collect any underlying descriptors adopted by this wrapper (e.g., fdopen/fdopendir).
        bool adopted_already_closed = false;
        llvm::SmallVector<std::pair<const VarDecl*, bool>, 2> adopted_to_close;
        for (const VarDecl* member : group) {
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
                emit(call_loc, DiagKind::DoubleRelease, kDiagDoubleRelease, var->getLocation());
            }
        } else if (!expected_kind.empty() && !active_kind.empty() && active_kind != expected_kind) {
            if (diagnose) {
                emit(call_loc, DiagKind::Mismatch, kDiagMismatch, var->getLocation());
            }
        }

        for (const VarDecl* member : group) {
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

        // Releasing a wrapper also closes its adopted underlying descriptor(s) and their aliases.
        for (const auto& [src_fd, confirmed] : adopted_to_close) {
            close_adopted_fd_group(src_fd, confirmed, state);
        }

        // If a live wrapper has adopted a member of `group`, record that its underlying
        // descriptor has been directly closed so releasing the wrapper catches double-close.
        for (auto& [wrapper, info] : state.adopted_from) {
            if (info.src_fd && state.are_aliased(info.src_fd, var)) {
                info.src_closed = true;
            }
        }
    }

    llvm::SmallVector<std::pair<const VarDecl*, ResourceValue>, 4> capture_group_states(
        const VarDecl* var, const CfgState& state) const {
        llvm::SmallVector<std::pair<const VarDecl*, ResourceValue>, 4> saved;
        auto group = state.alias_group(var);
        std::sort(group.begin(), group.end(), std::less<const VarDecl*>{});
        for (const VarDecl* m : group) {
            saved.push_back({m, state.get_var(m)});
        }
        return saved;
    }

    // Compute the ResourceValue produced by an RHS expression (without re-running CFG side effects).
    struct RhsInfo {
        ResourceValue value = ResourceValue::unowned();
        const VarDecl* source_var = nullptr;
        const VarDecl* adopted_var = nullptr;
        bool has_resource = false;
        bool from_rebind_call = false;
    };

    RhsInfo compute_rhs(const Expr* rhs, const FunctionDecl* fn, const CfgState& state) const {
        rhs = strip_wrappers(rhs);
        if (!rhs) return {};

        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(rhs)) {
            if (!cast_expr->getType()->isVoidType()) {
                return compute_rhs(cast_expr->getSubExpr(), fn, state);
            }
            return {};
        }

        if (const auto* call = dyn_cast<CallExpr>(rhs)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
                const Expr* arg1 = call->getArg(1);
                int64_t cval = 0;
                if (eval_int_const(arg1, cval)) {
                    // Duplicating onto stdin/stdout/stderr (0/1/2) does not create an owned handle.
                    if (cval >= 0 && cval <= 2) return {};
                    if (cval >= 3) {
                        return RhsInfo{ResourceValue::open("fd"), nullptr, nullptr, true, false};
                    }
                    return {};
                }
                if (const VarDecl* dst_var = extract_result_local_var(arg1, fn, &state)) {
                    if (state.vars.count(dst_var)) {
                        return RhsInfo{state.get_var(dst_var), dst_var, nullptr, true, true};
                    }
                }
                return {};
            }
            if (is_signalfd_reconfig_call(call, context)) {
                if (const VarDecl* fd_var =
                        extract_result_local_var(call->getArg(0), fn, &state)) {
                    if (state.vars.count(fd_var)) {
                        const ResourceValue rv = state.get_var(fd_var);
                        if (rv.bits == ResourceValue::BitClosed) return {};
                        return RhsInfo{rv, fd_var, nullptr, true, true};
                    }
                }
                return {};
            }
            if (is_freopen_fn(callee) && call->getNumArgs() >= 3) {
                const Expr* arg2 = call->getArg(2);
                if (const VarDecl* stream_var =
                        extract_result_local_var(arg2, fn, &state, /*resolve_member=*/true)) {
                    if (state.vars.count(stream_var)) {
                        const ResourceValue rv = state.get_var(stream_var);
                        if (rv.bits == ResourceValue::BitClosed) return {};
                        return RhsInfo{rv, stream_var, nullptr, true, true};
                    }
                    return {};
                }
                if (compute_rhs(arg2, fn, state).has_resource) {
                    return RhsInfo{ResourceValue::open("FILE"), nullptr, nullptr, true, false};
                }
                return {};
            }
            const llvm::StringRef k = acquire_return_kind(call, context);
            if (!k.empty()) {
                const VarDecl* adopted = nullptr;
                if (is_fd_taking_wrapper(callee) && call->getNumArgs() >= 1) {
                    adopted =
                        extract_result_local_var(call->getArg(0), fn, &state,
                                                 /*resolve_member=*/true);
                }
                return RhsInfo{ResourceValue::open(k), nullptr, adopted, true, false};
            }
            return {};
        }

        if (const VarDecl* src = extract_local_var(rhs, fn)) {
            if (state.vars.count(src)) {
                return RhsInfo{state.get_var(src), src, nullptr, true, false};
            }
            return {};
        }

        // Copy/move constructor of a non-RAII custom handle struct: `CustomHandle h2 = h1;`
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(rhs)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent()) && ctor->getNumArgs() == 1 &&
                decl->isCopyOrMoveConstructor()) {
                return compute_rhs(ctor->getArg(0), fn, state);
            }
            return {};
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(rhs)) {
            const RhsInfo t = compute_rhs(cond->getTrueExpr(), fn, state);
            const RhsInfo f = compute_rhs(cond->getFalseExpr(), fn, state);
            if (!t.has_resource && !f.has_resource) return {};
            ResourceValue merged = t.has_resource ? t.value : ResourceValue::unowned();
            merged.join_from(f.has_resource ? f.value : ResourceValue::unowned());
            const VarDecl* source_var = nullptr;
            if (t.source_var && f.source_var && state.are_aliased(t.source_var, f.source_var)) {
                source_var = t.value.may_be_open() ? t.source_var : f.source_var;
            }
            const VarDecl* adopted = nullptr;
            if (t.adopted_var && !f.has_resource) {
                adopted = t.adopted_var;
            } else if (f.adopted_var && !t.has_resource) {
                adopted = f.adopted_var;
            } else if (t.adopted_var == f.adopted_var) {
                adopted = t.adopted_var;
            }
            return RhsInfo{merged, source_var, adopted, true};
        }

        if (const auto* bin = dyn_cast<BinaryOperator>(rhs)) {
            if (bin->getOpcode() == BO_Comma) {
                return compute_rhs(bin->getRHS(), fn, state);
            }
            if (bin->getOpcode() == BO_Assign) {
                if (const VarDecl* lhs_var = extract_result_local_var(bin->getLHS(), fn, &state)) {
                    if (state.vars.count(lhs_var)) {
                        return RhsInfo{state.get_var(lhs_var), lhs_var, nullptr, true};
                    }
                    return {};
                }
                RhsInfo rhs_info = compute_rhs(bin->getRHS(), fn, state);
                if (is_escaping_lhs(bin->getLHS(), fn) && rhs_info.value.may_be_open()) {
                    rhs_info.value.bits = static_cast<uint8_t>(
                        (rhs_info.value.bits & ~ResourceValue::BitOpen) |
                        ResourceValue::BitEscaped);
                }
                return rhs_info;
            }
        }

        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(rhs);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            if (const VarDecl* lhs_var = extract_result_local_var(op->getArg(0), fn, &state)) {
                if (state.vars.count(lhs_var)) {
                    return RhsInfo{state.get_var(lhs_var), lhs_var, nullptr, true};
                }
                return {};
            }
            RhsInfo rhs_info = compute_rhs(op->getArg(1), fn, state);
            if (is_escaping_lhs(op->getArg(0), fn) && rhs_info.value.may_be_open()) {
                rhs_info.value.bits = static_cast<uint8_t>(
                    (rhs_info.value.bits & ~ResourceValue::BitOpen) |
                    ResourceValue::BitEscaped);
            }
            return rhs_info;
        }

        return {};
    }

    static bool is_trackable_aggregate_var(const VarDecl* vd) {
        if (!vd || !vd->getType()->isRecordType()) return false;
        if (const CXXRecordDecl* rec = vd->getType()->getAsCXXRecordDecl()) {
            if (is_raii_class(rec) || rec->isLambda()) return false;
        }
        return true;
    }

    // Collect tracked local resource handles placed into a single member/argument initializer
    // of a non-RAII aggregate/wrapper.
    void collect_contained_from_member_init(const Expr* expr,
                                            const FieldDecl* field,
                                            const FunctionDecl* fn,
                                            const CfgState& state,
                                            CfgState::ContainedList& out,
                                            unsigned depth = 0) const {
        if (!expr || depth > 8) return;
        expr = strip_wrappers(expr);
        if (!expr) return;
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(expr)) {
            if (!cast_expr->getType()->isVoidType()) {
                collect_contained_from_member_init(cast_expr->getSubExpr(), field, fn, state, out,
                                                   depth + 1);
            }
            return;
        }
        if (const auto* init_list = dyn_cast<InitListExpr>(expr)) {
            for (const Expr* sub : init_list->inits()) {
                collect_contained_from_member_init(sub, nullptr, fn, state, out, depth + 1);
            }
            return;
        }
        if (const VarDecl* vd =
                extract_result_local_var(expr, fn, &state, /*resolve_member=*/true)) {
            if (auto cit = state.contained_vars.find(vd); cit != state.contained_vars.end()) {
                for (const auto& [sub_field, member] : cit->second) {
                    if (member) out.push_back({nullptr, member});
                }
            }
            if (state.vars.count(vd)) {
                const ResourceValue rv = state.get_var(vd);
                if (rv.bits != ResourceValue::BitUnowned || !rv.kind.empty() ||
                    isa<ParmVarDecl>(vd)) {
                    out.push_back({field, vd});
                }
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent())) {
                for (const Expr* arg : ctor->arguments()) {
                    collect_contained_from_member_init(arg, nullptr, fn, state, out, depth + 1);
                }
            }
            return;
        }
    }

    // Collect tracked local resource handles stored in an RHS expression initializing or
    // assigning to a non-RAII local aggregate variable.
    void collect_contained_from_rhs(const Expr* rhs,
                                    const FunctionDecl* fn,
                                    const CfgState& state,
                                    CfgState::ContainedList& out,
                                    unsigned depth = 0) const {
        if (!rhs || depth > 8) return;
        rhs = strip_wrappers(rhs);
        if (!rhs) return;
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(rhs)) {
            if (!cast_expr->getType()->isVoidType()) {
                collect_contained_from_rhs(cast_expr->getSubExpr(), fn, state, out, depth + 1);
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(rhs)) {
            if (bin->getOpcode() == BO_Comma) {
                collect_contained_from_rhs(bin->getRHS(), fn, state, out, depth + 1);
                return;
            }
            if (bin->getOpcode() == BO_Assign) {
                collect_contained_from_rhs(bin->getLHS(), fn, state, out, depth + 1);
                return;
            }
            return;
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(rhs);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
            collect_contained_from_rhs(op->getArg(0), fn, state, out, depth + 1);
            return;
        }
        if (const auto* init_list = dyn_cast<InitListExpr>(rhs)) {
            if (const RecordDecl* rd = init_list->getType()->getAsRecordDecl()) {
                if (rd->isUnion()) {
                    const FieldDecl* ufield = init_list->getInitializedFieldInUnion();
                    for (const Expr* init : init_list->inits()) {
                        collect_contained_from_member_init(init, ufield, fn, state, out,
                                                           depth + 1);
                    }
                } else {
                    unsigned idx = 0;
                    if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
                        const unsigned num_bases = cxx->getNumBases();
                        for (; idx < num_bases && idx < init_list->getNumInits(); ++idx) {
                            collect_contained_from_member_init(init_list->getInit(idx), nullptr,
                                                               fn, state, out, depth + 1);
                        }
                    }
                    auto field_it = rd->field_begin();
                    for (; idx < init_list->getNumInits(); ++idx) {
                        while (field_it != rd->field_end() && field_it->isUnnamedBitField()) {
                            ++field_it;
                        }
                        const FieldDecl* field =
                            (field_it != rd->field_end()) ? *field_it++ : nullptr;
                        collect_contained_from_member_init(init_list->getInit(idx), field, fn,
                                                           state, out, depth + 1);
                    }
                }
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(rhs)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent())) {
                if (decl->isCopyOrMoveConstructor() && ctor->getNumArgs() == 1) {
                    collect_contained_from_rhs(ctor->getArg(0), fn, state, out, depth + 1);
                } else {
                    for (const Expr* arg : ctor->arguments()) {
                        collect_contained_from_member_init(arg, nullptr, fn, state, out,
                                                           depth + 1);
                    }
                }
            }
            return;
        }
        if (const VarDecl* src = extract_result_local_var(rhs, fn, &state)) {
            if (auto cit = state.contained_vars.find(src); cit != state.contained_vars.end()) {
                for (const auto& entry : cit->second) {
                    out.push_back(entry);
                }
            }
            return;
        }
    }

    // If `lhs` overwrites a direct field `agg.field` of a local aggregate, drop any
    // previously tracked contained-handle association for that field.
    void invalidate_member_contained(const Expr* lhs,
                                     const FunctionDecl* fn,
                                     CfgState& state) const {
        lhs = strip_wrappers(lhs);
        if (!lhs) return;
        const auto* mem = dyn_cast<MemberExpr>(lhs);
        if (!mem || mem->isArrow()) return;
        const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl());
        if (!field) return;
        const VarDecl* base = extract_result_local_var(mem->getBase(), fn, &state);
        if (!base) return;
        auto it = state.contained_vars.find(base);
        if (it == state.contained_vars.end()) return;
        auto& entries = it->second;
        entries.erase(std::remove_if(entries.begin(), entries.end(),
                                     [field](const std::pair<const FieldDecl*, const VarDecl*>& e) {
                                         return e.first == field;
                                     }),
                      entries.end());
        if (entries.empty()) state.contained_vars.erase(it);
    }

    void assign_to_local(const VarDecl* dst,
                         const Expr* rhs,
                         SourceLocation assign_loc,
                         const FunctionDecl* fn,
                         CfgState& state,
                         bool diagnose,
                         bool is_init) {
        if (!dst) return;

        // Check boolean guard assignment: `bool ok = (fd >= 0);` or `bool ok = try_acquire(&h);`
        if (dst->getType()->isBooleanType() && rhs) {
            GuardInfo gi;
            if (extract_guard(rhs, fn, state, gi) && gi.target != dst) {
                state.bool_guards[dst] = gi;
            } else {
                state.bool_guards.erase(dst);
            }
        }

        CfgState::ContainedList new_contained;
        if (rhs && is_trackable_aggregate_var(dst)) {
            collect_contained_from_rhs(rhs, fn, state, new_contained);
            CfgState::canonicalize_contained(new_contained, dst);
        }

        const RhsInfo info = compute_rhs(rhs, fn, state);

        // Extract any pending conditional rebind from a direct rebind call on RHS
        // (dup2/dup3, signalfd reconfig, freopen) or from copying a pending return var.
        bool has_rebind = false;
        PendingRebindInfo rebind_info;
        if (info.source_var) {
            if (info.from_rebind_call) {
                if (auto it = state.pending_rebinds.find(info.source_var);
                    it != state.pending_rebinds.end() && it->second.direct_call) {
                    rebind_info = it->second;
                    state.pending_rebinds.erase(it);
                    rebind_info.direct_call = false;
                    has_rebind = true;
                }
            } else {
                if (auto it = state.pending_rebinds.find(info.source_var);
                    it != state.pending_rebinds.end() && !it->second.direct_call) {
                    rebind_info = it->second;
                    has_rebind = true;
                }
            }
        }

        // Self-assignment `h = h` (or `dst = dup2(src, dst)`, `fd = signalfd(fd, ...)`,
        // `f = freopen(..., f)`).
        if (info.source_var == dst) {
            if (has_rebind && info.from_rebind_call) {
                rebind_info.overwritten_var = dst;
                rebind_info.assign_loc = assign_loc;
                state.pending_rebinds[dst] = std::move(rebind_info);
            }
            return;
        }

        const bool same_alias = info.source_var && state.are_aliased(dst, info.source_var);

        // Check overwrite leak on existing open local variable (preserving ownership in any
        // surviving alias in the same alias group or live containing aggregate).
        const VarDecl* transferred_agg = nullptr;
        if (!is_init && !same_alias) {
            if (!state.transfer_open_to_surviving_alias(dst)) {
                transferred_agg = state.transfer_open_to_containing_aggregate(dst);
                if (!transferred_agg && state.get_var(dst).may_be_open() && diagnose) {
                    emit(assign_loc, DiagKind::Overwrite, kDiagOverwrite, dst->getLocation());
                }
            }
        }

        // Re-assigning from an existing must-alias preserves the handle and its alias group.
        if (same_alias) {
            if (!info.from_rebind_call && info.value.may_be_closed()) {
                check_use_after_close(info.source_var, assign_loc, state, diagnose);
            }
            if (has_rebind && info.from_rebind_call) {
                rebind_info.overwritten_var = dst;
                rebind_info.assign_loc = assign_loc;
                state.pending_rebinds[dst] = std::move(rebind_info);
            }
            if (!new_contained.empty()) {
                state.contained_vars[dst] = std::move(new_contained);
            }
            return;
        }

        state.invalidate_contained_for(dst, transferred_agg);
        state.invalidate_adoptions_for(dst);
        state.invalidate_pending_rebinds_for(dst);
        state.break_aliases_for(dst);
        state.invalidate_guards_for(dst);

        if (info.source_var) {
            // Local-to-local transfer: dst receives src's resource state.
            if (!info.from_rebind_call && info.value.may_be_closed()) {
                check_use_after_close(info.source_var, assign_loc, state, diagnose);
            }
            state.vars[dst] = info.value;
            if (info.value.may_be_open()) {
                // Mark source (and any open aliases in its group) as Escaped so only dst warns
                // if leaked, while keeping alias link so closing any alias closes all.
                for (const VarDecl* member : state.alias_group(info.source_var)) {
                    auto it = state.vars.find(member);
                    if (it != state.vars.end() && it->second.may_be_open()) {
                        it->second.bits = static_cast<uint8_t>(
                            (it->second.bits & ~ResourceValue::BitOpen) |
                            ResourceValue::BitEscaped);
                    }
                }
            }
            // Preserve alias-group membership even when src already transferred Open ownership
            // to another alias (e.g. `int b = a; int c = a; close(c); close(b);`).
            const bool track_alias = info.value.bits != ResourceValue::BitUnowned ||
                                     !info.value.kind.empty() ||
                                     isa<ParmVarDecl>(info.source_var) ||
                                     state.alias_group(info.source_var).size() > 1 ||
                                     has_rebind;
            if (track_alias) {
                state.add_alias(dst, info.source_var);
            }
            if (has_rebind) {
                state.pending_rebinds[dst] = std::move(rebind_info);
            }
        } else if (info.has_resource) {
            state.vars[dst] = info.value;
            if (info.adopted_var) {
                state.adopted_from[dst] = AdoptedInfo{info.adopted_var, false, false};
            }
        } else {
            // Resetting to sentinel (-1, nullptr) or any unowned value -> Unowned.
            if (is_init) {
                if (dst->getType()->isIntegerType() || dst->getType()->isPointerType() ||
                    dst->getType()->isRecordType()) {
                    state.vars[dst] = ResourceValue::unowned();
                }
            } else if (state.vars.count(dst)) {
                state.vars[dst] = ResourceValue::unowned();
            }
        }

        if (!new_contained.empty()) {
            state.contained_vars[dst] = std::move(new_contained);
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
        if (extract_local_var(arg, fn)) return;
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(arg)) {
            if (!cast_expr->getType()->isVoidType()) {
                eval_release_arg(cast_expr->getSubExpr(), fn, state, diagnose, cfg_stmts,
                                 unevaluated, consumed_calls);
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(arg); bin && bin->getOpcode() == BO_Comma) {
            eval_stmt(bin->getLHS(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false);
            eval_release_arg(bin->getRHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                             consumed_calls);
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(arg)) {
            const CXXConstructorDecl* decl = ctor->getConstructor();
            if (decl && !is_raii_class(decl->getParent()) && ctor->getNumArgs() == 1 &&
                decl->isCopyOrMoveConstructor()) {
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
                    if (!extract_local_var(init, fn)) {
                        eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                                  false);
                    }
                    continue;
                }
                eval_release_arg(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls);
                if (const VarDecl* vd =
                        extract_result_local_var(init, fn, &state, /*resolve_member=*/true)) {
                    escape_var(vd, init->getBeginLoc(), state, diagnose);
                } else {
                    CfgState::ContainedList captured;
                    collect_contained_from_rhs(init, fn, state, captured);
                    for (const auto& [field, member] : captured) {
                        escape_var(member, init->getBeginLoc(), state, diagnose);
                    }
                }
            }
            return;
        }

        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
            for (const Decl* d : ds->decls()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) continue;
                if (!is_local_tracked_var(vd, fn)) {
                    if (is_local_ref_var(vd, fn)) {
                        if (const Expr* init = vd->getInit();
                            init && !extract_local_var(init, fn)) {
                            eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated,
                                      consumed_calls, false);
                        }
                    }
                    continue;
                }
                const Expr* init = vd->getInit();
                if (init) {
                    if (!extract_local_var(init, fn)) {
                        eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated,
                                  consumed_calls, false);
                    }
                    assign_to_local(vd, init, vd->getLocation(), fn, state, diagnose, true);
                } else {
                    state.vars[vd] = ResourceValue::unowned();
                }
                if (const CXXRecordDecl* rec = vd->getType()->getAsCXXRecordDecl();
                    rec && is_raii_class(rec) && !rec->isLambda()) {
                    llvm::SmallVector<const VarDecl*, 2> guarded;
                    collect_lambda_releases_in_record(rec, guarded);
                    if (!guarded.empty()) {
                        std::sort(guarded.begin(), guarded.end(), std::less<const VarDecl*>{});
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

                // Evaluate RHS first (skipping direct bare DeclRefExpr to avoid duplicate UAC).
                const VarDecl* rhs_var = extract_local_var(rhs, fn);
                if (!rhs_var) {
                    eval_stmt(rhs, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }

                if (const VarDecl* dst = extract_result_local_var(lhs, fn, &state)) {
                    if (!extract_local_var(lhs, fn)) {
                        eval_release_arg(lhs, fn, state, diagnose, cfg_stmts, unevaluated,
                                         consumed_calls);
                    }
                    assign_to_local(dst, rhs, bin->getOperatorLoc(), fn, state, diagnose, false);
                    if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(bin)) {
                        escape_var(dst, bin->getBeginLoc(), state, diagnose);
                    }
                } else {
                    // Evaluate LHS subexpressions (e.g., `arr[i]` or `*ptr`).
                    eval_lhs_subexprs(lhs, fn, state, diagnose, cfg_stmts, unevaluated,
                                      consumed_calls);
                    invalidate_member_contained(lhs, fn, state);
                    if (is_escaping_lhs(lhs, fn)) {
                        escape_lambda_releases_in_expr(rhs, state);
                        if (rhs_var) {
                            escape_var(rhs_var, rhs->getBeginLoc(), state, diagnose);
                        } else {
                            escape_return_expr(rhs, fn, state, diagnose);
                        }
                    } else if (rhs_var) {
                        check_use_after_close(rhs_var, rhs->getBeginLoc(), state, diagnose);
                    }
                }
                return;
            }

            if (bin->getOpcode() == BO_Comma && current_release_arg_commas &&
                current_release_arg_commas->count(bin)) {
                eval_stmt(bin->getLHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false);
                eval_release_arg(bin->getRHS(), fn, state, diagnose, cfg_stmts, unevaluated,
                                 consumed_calls);
                return;
            }

            const bool is_cmp = bin->isComparisonOp() || bin->isLogicalOp();
            eval_stmt(bin->getLHS(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false, is_cmp);
            eval_stmt(bin->getRHS(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false, is_cmp);
            return;
        }

        // Overloaded `operator=` for custom handle structs
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(s);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 2) {
            const Expr* lhs = op->getArg(0);
            const Expr* rhs = op->getArg(1);
            const VarDecl* rhs_var = extract_local_var(rhs, fn);
            if (!rhs_var) {
                eval_stmt(rhs, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
            }
            if (const VarDecl* dst = extract_result_local_var(lhs, fn, &state)) {
                if (!extract_local_var(lhs, fn)) {
                    eval_release_arg(lhs, fn, state, diagnose, cfg_stmts, unevaluated,
                                     consumed_calls);
                }
                assign_to_local(dst, rhs, op->getOperatorLoc(), fn, state, diagnose, false);
                if (const CXXRecordDecl* dst_rec = dst->getType()->getAsCXXRecordDecl();
                    dst_rec && is_raii_class(dst_rec) && !dst_rec->isLambda()) {
                    escape_lambda_releases_in_expr(rhs, state);
                }
                if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(op)) {
                    escape_var(dst, op->getBeginLoc(), state, diagnose);
                }
            } else {
                eval_lhs_subexprs(lhs, fn, state, diagnose, cfg_stmts, unevaluated,
                                  consumed_calls);
                invalidate_member_contained(lhs, fn, state);
                if (is_escaping_lhs(lhs, fn)) {
                    escape_lambda_releases_in_expr(rhs, state);
                    if (rhs_var) escape_var(rhs_var, rhs->getBeginLoc(), state, diagnose);
                    else escape_return_expr(rhs, fn, state, diagnose);
                } else if (rhs_var) {
                    check_use_after_close(rhs_var, rhs->getBeginLoc(), state, diagnose);
                }
            }
            return;
        }

        // Function / method call
        if (const auto* call = dyn_cast<CallExpr>(s)) {
            if (is_std_move_or_forward(call)) return;

            const FunctionDecl* callee = call->getDirectCallee();
            const unsigned offset = callee ? call_arg_offset(call, callee) : 0;

            // Evaluate callee expression (for indirect calls / member receiver).
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                eval_stmt(mcall->getImplicitObjectArgument(), fn, state, diagnose, cfg_stmts,
                          unevaluated, consumed_calls, false);
                escape_lambda_releases_in_expr(mcall->getImplicitObjectArgument(), state);
            } else if (!callee) {
                eval_stmt(call->getCallee(), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false);
            }

            // Invoking a lambda (including `cleanup()` / `[&fd]{ close(fd); }()`) or handing a
            // releasing lambda to a helper/callback/defer function may release its captured vars.
            for (unsigned a = 0; a < call->getNumArgs(); ++a) {
                escape_lambda_releases_in_expr(call->getArg(a), state);
            }
            if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(call)) {
                if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
                    op && op->getOperator() == OO_Call && op->getNumArgs() >= 1) {
                    if (const LambdaCaptureSummary* sum =
                            find_lambda_summary_for_type(op->getArg(0)->getType())) {
                        for (const VarDecl* vd : sum->ref_returned_vars) {
                            escape_var(vd, call->getBeginLoc(), state, diagnose);
                        }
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
                if (const VarDecl* fd_var =
                        extract_result_local_var(arg0, fn, &state, /*resolve_member=*/true)) {
                    check_use_after_close(fd_var, arg0->getBeginLoc(), state, diagnose);
                }
                handled_arg[0] = true;
            }

            // Built-in `dup2(src, dst)` / `dup3(src, dst, flags)` replace destination descriptor
            // arg 1 on success (atomically closing any prior fd in dst) and preserve dst on failure.
            if (callee && is_dup_replace_fn(callee) && call->getNumArgs() >= 2) {
                // Evaluate arg 0 (src) first so dup2(fd, fd) after close(fd) still reports UAC.
                eval_stmt(call->getArg(0), fn, state, diagnose, cfg_stmts, unevaluated,
                          consumed_calls, false);
                handled_arg[0] = true;

                const Expr* arg1 = call->getArg(1);
                int64_t cval = 0;
                if (eval_int_const(arg1, cval)) {
                    handled_arg[1] = true;
                } else {
                    eval_release_arg(arg1, fn, state, diagnose, cfg_stmts, unevaluated,
                                     consumed_calls);
                    handled_arg[1] = true;
                    if (const VarDecl* dst_var = extract_result_local_var(arg1, fn, &state)) {
                    const auto saved = capture_group_states(dst_var, state);
                    state.invalidate_guards_for(dst_var);
                    state.invalidate_pending_rebinds_for(dst_var);
                    const auto group = state.alias_group(dst_var);
                    if (isa<ParmVarDecl>(dst_var)) {
                        for (const VarDecl* m : group) {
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
                        bool any_open = false;
                        for (const VarDecl* m : group) {
                            if (state.get_var(m).may_be_open()) any_open = true;
                        }
                        if (any_open) {
                            for (const VarDecl* m : group) {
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
                        } else {
                            for (const VarDecl* m : group) {
                                if (m == dst_var) {
                                    state.vars[m] = ResourceValue::open("fd");
                                } else {
                                    state.vars[m] = ResourceValue::escaped("fd");
                                }
                            }
                        }
                    }
                    state.pending_rebinds[dst_var] = PendingRebindInfo{
                        dst_var, RebindFailureAction::RestoreTarget, saved,
                        /*direct_call=*/true, /*overwritten_var=*/nullptr, SourceLocation()};
                    }
                }
            }

            // Built-in `signalfd(existing_fd, mask, flags)` reconfigures arg 0 in place and
            // returns the same descriptor on success, preserving arg 0 on failure.
            if (callee && is_signalfd_reconfig_call(call, context)) {
                const Expr* arg0 = call->getArg(0);
                eval_release_arg(arg0, fn, state, diagnose, cfg_stmts, unevaluated,
                                 consumed_calls);
                handled_arg[0] = true;
                if (const VarDecl* fd_var = extract_result_local_var(arg0, fn, &state)) {
                    check_use_after_close(fd_var, arg0->getBeginLoc(), state, diagnose);
                    if (state.get_var(fd_var).bits != ResourceValue::BitClosed) {
                        const auto saved = capture_group_states(fd_var, state);
                        state.invalidate_pending_rebinds_for(fd_var);
                        for (const VarDecl* m : state.alias_group(fd_var)) {
                            auto it = state.vars.find(m);
                            if (it != state.vars.end() && it->second.kind.empty()) {
                                it->second.kind = "fd";
                            }
                        }
                        state.pending_rebinds[fd_var] = PendingRebindInfo{
                            fd_var, RebindFailureAction::RestoreTarget, saved,
                            /*direct_call=*/true, /*overwritten_var=*/nullptr, SourceLocation()};
                    }
                }
            }

            // Built-in `freopen(path, mode, stream)` reopens arg 2 (`stream`, must be FILE) in
            // place, returning `stream` on success and closing `stream` on failure.
            if (callee && is_freopen_fn(callee) && call->getNumArgs() >= 3) {
                const Expr* arg2 = call->getArg(2);
                eval_release_arg(arg2, fn, state, diagnose, cfg_stmts, unevaluated,
                                 consumed_calls);
                handled_arg[2] = true;
                if (const VarDecl* stream_var =
                        extract_result_local_var(arg2, fn, &state, /*resolve_member=*/true)) {
                    const ResourceValue rv = state.get_var(stream_var);
                    if (rv.may_be_closed()) {
                        check_use_after_close(stream_var, arg2->getBeginLoc(), state, diagnose);
                    } else if (!rv.kind.empty() && rv.kind != "FILE") {
                        if (diagnose) {
                            emit(call->getBeginLoc(), DiagKind::Mismatch, kDiagMismatch,
                                 stream_var->getLocation());
                        }
                    }
                    if (rv.bits != ResourceValue::BitClosed) {
                        // freopen closes any underlying fd adopted via fdopen (even on failure)
                        // and disassociates the stream from that old descriptor.
                        bool adopted_already_closed = false;
                        llvm::SmallVector<std::pair<const VarDecl*, bool>, 2> adopted_to_close;
                        for (const VarDecl* m : state.alias_group(stream_var)) {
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
                            emit(call->getBeginLoc(), DiagKind::DoubleRelease, kDiagDoubleRelease,
                                 stream_var->getLocation());
                        }
                        for (const auto& [src_fd, confirmed] : adopted_to_close) {
                            close_adopted_fd_group(src_fd, confirmed, state);
                        }

                        const auto saved = capture_group_states(stream_var, state);
                        state.invalidate_guards_for(stream_var);
                        state.invalidate_pending_rebinds_for(stream_var);
                        for (const VarDecl* m : state.alias_group(stream_var)) {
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
                        state.pending_rebinds[stream_var] = PendingRebindInfo{
                            stream_var, RebindFailureAction::CloseTarget, saved,
                            /*direct_call=*/true, /*overwritten_var=*/nullptr, SourceLocation()};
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
                        if (const VarDecl* vd = extract_result_local_var(
                                arg, fn, &state, /*resolve_member=*/true)) {
                            check_use_after_close(vd, arg->getBeginLoc(), state, diagnose);
                            const ResourceValue rv = state.get_var(vd);
                            if (esc_ann.empty() || rv.kind.empty() || rv.kind == esc_ann) {
                                escape_var(vd, arg->getBeginLoc(), state, diagnose);
                            }
                        } else {
                            escape_return_expr(arg, fn, state, diagnose);
                        }
                        handled_arg[a] = true;
                        continue;
                    }

                    const llvm::StringRef acq_ann = find_param_annotation(callee, p, kAcquirePrefix);
                    if (!acq_ann.empty()) {
                        if (const VarDecl* vd = extract_out_param_var(arg, param, fn)) {
                            const VarDecl* transferred_agg = nullptr;
                            if (!state.transfer_open_to_surviving_alias(vd)) {
                                transferred_agg =
                                    state.transfer_open_to_containing_aggregate(vd);
                                if (!transferred_agg && state.get_var(vd).may_be_open() &&
                                    diagnose) {
                                    emit(call->getBeginLoc(), DiagKind::Overwrite, kDiagOverwrite,
                                         vd->getLocation());
                                }
                            }
                            state.invalidate_contained_for(vd, transferred_agg);
                            state.invalidate_adoptions_for(vd);
                            state.invalidate_pending_rebinds_for(vd);
                            state.break_aliases_for(vd);
                            state.invalidate_guards_for(vd);
                            state.vars[vd] = ResourceValue::open(acq_ann);
                            handled_arg[a] = true;
                            continue;
                        }
                    }
                }
            }

            // Evaluate remaining regular arguments (checking for use-after-close!).
            for (unsigned a = 0; a < call->getNumArgs(); ++a) {
                if (handled_arg[a]) continue;
                const Expr* arg = call->getArg(a);
                // Passing `&v` to a non-const pointer param may be an unannotated out-param;
                // do not report use-after-close on `&v`.
                if (const auto* un = dyn_cast<UnaryOperator>(strip_wrappers(arg));
                    un && un->getOpcode() == UO_AddrOf) {
                    if (extract_local_var(un->getSubExpr(), fn)) continue;
                }
                eval_stmt(arg, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
            }

            // Check discarded return value of an acquirer call.
            const bool is_discarded_freopen_temp =
                callee && is_freopen_fn(callee) && call->getNumArgs() >= 3 &&
                !extract_result_local_var(call->getArg(2), fn, &state, /*resolve_member=*/true) &&
                compute_rhs(call->getArg(2), fn, state).has_resource;
            if (callee &&
                (!acquire_return_kind(call, context).empty() || is_discarded_freopen_temp) &&
                !consumed_calls.count(call)) {
                if (diagnose) {
                    emit(call->getBeginLoc(), DiagKind::Leak, kDiagLeak, call->getBeginLoc());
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
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const Expr* arg = ctor->getArg(i);
                const VarDecl* direct_vd = extract_local_var(arg, fn);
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
                        if (const VarDecl* vd = extract_result_local_var(
                                arg, fn, &state, /*resolve_member=*/true)) {
                            check_use_after_close(vd, arg->getBeginLoc(), state, diagnose);
                            const ResourceValue rv = state.get_var(vd);
                            if (esc_ann.empty() || rv.kind.empty() || rv.kind == esc_ann) {
                                escape_var(vd, arg->getBeginLoc(), state, diagnose);
                            }
                        } else {
                            escape_return_expr(arg, fn, state, diagnose);
                        }
                        continue;
                    }
                }
                if (raii) {
                    eval_release_arg(arg, fn, state, diagnose, cfg_stmts, unevaluated,
                                     consumed_calls);
                    if (const VarDecl* vd =
                            extract_result_local_var(arg, fn, &state, /*resolve_member=*/true)) {
                        escape_var(vd, arg->getBeginLoc(), state, diagnose);
                    } else {
                        escape_return_expr(arg, fn, state, diagnose);
                    }
                } else if (decl && !raii && decl->isCopyOrMoveConstructor() &&
                           ctor->getNumArgs() == 1 && direct_vd) {
                    if (current_escaped_cond_exprs &&
                        current_escaped_cond_exprs->count(strip_wrappers(arg))) {
                        escape_var(direct_vd, arg->getBeginLoc(), state, diagnose);
                    }
                    // Copy/move of a non-RAII handle is handled by VarDecl init / assignment.
                    continue;
                } else {
                    eval_stmt(arg, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                              false);
                }
            }
            return;
        }

        // Aggregate / initializer list (e.g., RAII aggregate `FdGuard{fd}` or struct/array init).
        if (const auto* init_list = dyn_cast<InitListExpr>(s)) {
            const CXXRecordDecl* rec = init_list->getType()->getAsCXXRecordDecl();
            const bool escapes = is_raii_class(rec) || init_list->getType()->isArrayType();
            for (const Expr* init : init_list->inits()) {
                if (escapes) {
                    escape_lambda_releases_in_expr(init, state);
                    eval_release_arg(init, fn, state, diagnose, cfg_stmts, unevaluated,
                                     consumed_calls);
                    if (const VarDecl* vd =
                            extract_result_local_var(init, fn, &state, /*resolve_member=*/true)) {
                        escape_var(vd, init->getBeginLoc(), state, diagnose);
                    } else {
                        escape_return_expr(init, fn, state, diagnose);
                    }
                    continue;
                }
                eval_stmt(init, fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls, false);
            }
            return;
        }

        // Explicit cast to void: `(void)fd;` is not a resource use.
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(s)) {
            if (cast_expr->getType()->isVoidType()) return;
            eval_stmt(cast_expr->getSubExpr(), fn, state, diagnose, cfg_stmts, unevaluated,
                      consumed_calls, false, in_comparison);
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
                if (const VarDecl* vd = extract_local_var(un->getSubExpr(), fn)) {
                    check_use_after_close(vd, un->getBeginLoc(), state, diagnose);
                    return;
                }
            }
            eval_stmt(un->getSubExpr(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false, false);
            return;
        }

        // Member access (`f->field`)
        if (const auto* mem = dyn_cast<MemberExpr>(s)) {
            if (mem->isArrow()) {
                if (const VarDecl* vd = extract_local_var(mem->getBase(), fn)) {
                    check_use_after_close(vd, mem->getBeginLoc(), state, diagnose);
                    return;
                }
            }
            eval_stmt(mem->getBase(), fn, state, diagnose, cfg_stmts, unevaluated, consumed_calls,
                      false);
            return;
        }

        // Subscript (`f[0]`)
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(s)) {
            if (const VarDecl* vd = extract_local_var(sub->getBase(), fn)) {
                check_use_after_close(vd, sub->getBeginLoc(), state, diagnose);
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
            if (const VarDecl* vd = extract_local_var(ref, fn)) {
                if (current_escaped_cond_exprs && current_escaped_cond_exprs->count(ref)) {
                    escape_var(vd, ref->getBeginLoc(), state, diagnose);
                } else if (current_release_arg_commas && current_release_arg_commas->count(ref)) {
                    // Direct handle operand of a releaser/dup2 dst; double-close is checked
                    // by the consumer without emitting a redundant use-after-close warning.
                } else if (!in_comparison) {
                    check_use_after_close(vd, ref->getBeginLoc(), state, diagnose);
                }
            }
            return;
        }

        // Implicit cast to bool (e.g., `if (f)`): treat as comparison/check, not resource use.
        if (const auto* imp = dyn_cast<ImplicitCastExpr>(s)) {
            const bool cmp_cast = in_comparison ||
                                  imp->getCastKind() == CK_PointerToBoolean ||
                                  imp->getCastKind() == CK_IntegralToBoolean;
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
            for (const VarDecl* target : guarded_targets) {
                escape_var_if_open(target, state);
            }
        }
        const VarDecl* transferred_agg = nullptr;
        if (!state.transfer_open_to_surviving_alias(vd)) {
            transferred_agg = state.transfer_open_to_containing_aggregate(vd);
            if (!transferred_agg) {
                auto it = state.vars.find(vd);
                if (it != state.vars.end() && it->second.may_be_open()) {
                    if (diagnose) {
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
                        emit(loc, DiagKind::Leak, kDiagLeak, vd->getLocation());
                    }
                }
            }
        }
        state.invalidate_contained_for(vd, transferred_agg);
        state.invalidate_adoptions_for(vd);
        state.invalidate_pending_rebinds_for(vd);
        state.break_aliases_for(vd);
        state.invalidate_guards_for(vd);
        state.vars.erase(vd);
    }

    void refine_edge(const CFGBlock* block,
                     unsigned succ_idx,
                     const FunctionDecl* fn,
                     CfgState& edge_state,
                     bool diagnose = false) {
        const Stmt* term_stmt = block->getTerminatorStmt();
        if (!term_stmt) return;
        // Two-branch conditional terminators have succ[0] = true branch, succ[1] = false branch.
        const bool is_two_way = isa<IfStmt>(term_stmt) || isa<WhileStmt>(term_stmt) ||
                                isa<ForStmt>(term_stmt) || isa<DoStmt>(term_stmt) ||
                                isa<ConditionalOperator>(term_stmt) ||
                                (isa<BinaryOperator>(term_stmt) &&
                                 cast<BinaryOperator>(term_stmt)->isLogicalOp());
        if (!is_two_way || succ_idx > 1) return;

        const Expr* cond = dyn_cast_or_null<Expr>(block->getTerminatorCondition());
        if (!cond) return;

        GuardInfo guard;
        if (!extract_guard(cond, fn, edge_state, guard) || !guard.target) return;

        const bool branch_is_true = (succ_idx == 0);
        const bool is_valid_branch = (branch_is_true == guard.true_means_valid);

        const auto group = edge_state.alias_group(guard.target);

        // Handle pending conditional rebind (dup2/dup3, signalfd reconfig, freopen) BEFORE
        // normal alias-group refinement, because on failure the return variable does NOT
        // alias the target variable.
        if (auto rb_it = edge_state.pending_rebinds.find(guard.target);
            rb_it != edge_state.pending_rebinds.end() &&
            (!rb_it->second.direct_call || guard.from_direct_call)) {
            const PendingRebindInfo info = rb_it->second;
            for (const VarDecl* m : group) {
                edge_state.pending_rebinds.erase(m);
            }
            edge_state.pending_rebinds.erase(guard.target);

            if (!is_valid_branch) {
                if (!info.direct_call) {
                    llvm::SmallVector<const VarDecl*, 4> ret_vars;
                    for (const VarDecl* m : group) {
                        if (!info.has_saved_var(m) || m == info.overwritten_var) {
                            ret_vars.push_back(m);
                        }
                    }
                    for (const VarDecl* rv_var : ret_vars) {
                        edge_state.break_aliases_for(rv_var);
                        edge_state.invalidate_guards_for(rv_var);
                        if (edge_state.vars.count(rv_var)) {
                            edge_state.vars[rv_var] = ResourceValue::unowned();
                        }
                    }
                }

                if (info.on_failure == RebindFailureAction::RestoreTarget) {
                    bool lost_open = false;
                    std::string lost_kind;
                    const VarDecl* surviving_target = nullptr;
                    for (const auto& [sv, saved_rv] : info.saved_states) {
                        if (!info.direct_call && sv == info.overwritten_var) {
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
                        if (surviving_target) {
                            ResourceValue& dst_rv = edge_state.vars[surviving_target];
                            dst_rv.bits =
                                static_cast<uint8_t>(dst_rv.bits | ResourceValue::BitOpen);
                            if (!lost_kind.empty() && dst_rv.kind.empty()) {
                                dst_rv.kind = lost_kind;
                            }
                        } else if (diagnose) {
                            const SourceLocation diag_loc =
                                info.assign_loc.isValid() ? info.assign_loc
                                                          : term_stmt->getBeginLoc();
                            const VarDecl* key_var =
                                info.overwritten_var ? info.overwritten_var : guard.target;
                            emit(diag_loc, DiagKind::Overwrite, kDiagOverwrite,
                                 key_var->getLocation());
                        }
                    }
                } else {
                    for (const auto& [sv, _] : info.saved_states) {
                        if (!info.direct_call && sv == info.overwritten_var) {
                            continue;
                        }
                        if (edge_state.vars.count(sv)) {
                            edge_state.vars[sv] = ResourceValue::closed("FILE");
                            edge_state.invalidate_guards_for(sv);
                        }
                    }
                }
                return;
            }
        }

        for (const VarDecl* member : group) {
            auto it = edge_state.vars.find(member);
            if (it == edge_state.vars.end()) continue;
            if (is_valid_branch) {
                it->second.refine_valid();
            } else {
                it->second.refine_invalid();
            }
        }

        // Resolve conditional ownership transfer for fdopen/fdopendir wrappers:
        // on the valid branch (non-null), transition the source fd to Escaped and retain the
        // confirmed adoption link so releasing the wrapper closes the underlying fd;
        // on the invalid branch (null), drop the adoption so the source fd retains Open ownership.
        llvm::SmallVector<const VarDecl*, 2> adopted_sources;
        for (const VarDecl* member : group) {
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
        for (const VarDecl* src_fd : adopted_sources) {
            for (const VarDecl* fd_member : edge_state.alias_group(src_fd)) {
                auto it = edge_state.vars.find(fd_member);
                if (it != edge_state.vars.end() && it->second.may_be_open()) {
                    it->second.bits = static_cast<uint8_t>(
                        (it->second.bits & ~ResourceValue::BitOpen) |
                        ResourceValue::BitEscaped);
                }
            }
        }
    }

    void analyze_function(const FunctionDecl* fn) {
        Stmt* body = fn->getBody();
        if (!body) return;

        llvm::DenseSet<const Stmt*> unevaluated;
        UnevaluatedStmtCollector(unevaluated).TraverseStmt(body);

        llvm::DenseSet<const CallExpr*> consumed_calls;
        llvm::DenseSet<const Stmt*> release_arg_commas;
        ConsumedAcquirerCollector(context, fn, consumed_calls, release_arg_commas, unevaluated)
            .TraverseStmt(body);
        llvm::DenseSet<const Stmt*> escaped_cond_exprs;
        EscapedCondBranchCollector(fn, escaped_cond_exprs, unevaluated).TraverseStmt(body);
        llvm::DenseMap<const CXXRecordDecl*, LambdaCaptureSummary> lambda_summaries;
        LambdaSummaryCollector(fn, lambda_summaries, unevaluated).TraverseStmt(body);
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
            release_arg_commas_guard(current_release_arg_commas, &release_arg_commas);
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
                    const Expr* stripped = strip_wrappers(e);
                    if (const auto* call = dyn_cast_or_null<CallExpr>(stripped)) {
                        if (!acquire_return_kind(call, context).empty() ||
                            is_freopen_fn(call->getDirectCallee())) {
                            consumed_calls.insert(call);
                        }
                    }
                }
            }
        }

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = false;
        opts.AddTemporaryDtors = false;
        opts.AddLifetime = true;
        opts.AddInitializers = false;
        const std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, body, &context, opts);
        if (!cfg) return;

        const unsigned num_blocks = cfg->getNumBlockIDs();
        if (num_blocks == 0 || num_blocks > 4096) return;

        // Compute reachable blocks from entry.
        llvm::BitVector reachable(num_blocks, false);
        llvm::SmallVector<const CFGBlock*, 64> stack;
        stack.push_back(&cfg->getEntry());
        reachable.set(cfg->getEntry().getBlockID());
        while (!stack.empty()) {
            const CFGBlock* b = stack.pop_back_val();
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                const CFGBlock* s = succ.getReachableBlock();
                if (s && !reachable.test(s->getBlockID())) {
                    reachable.set(s->getBlockID());
                    stack.push_back(s);
                }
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
                in_states[entry_bid].vars[param] = ResourceValue::unowned();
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
                    if (s && reachable.test(s->getBlockID())) {
                        CfgState edge = cur;
                        refine_edge(b, succ_idx, fn, edge);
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
                    if (s && reachable.test(s->getBlockID())) {
                        CfgState edge = cur;
                        refine_edge(b, succ_idx, fn, edge, !s->hasNoReturnElement());
                    }
                    ++succ_idx;
                }
            }

            // Safety net at CFG Exit block for any open local variable or by-value parameter
            // without CFGLifetimeEnds. Incoming parameters start Unowned, so a by-value
            // ParmVarDecl can only carry BitOpen if a resource was acquired or transferred into
            // it inside the function; reference parameters escape to the caller.
            if (b == &cfg->getExit()) {
                for (const auto& [vd, rv] : cur.vars) {
                    if (isa<ParmVarDecl>(vd) && vd->getType()->isReferenceType()) continue;
                    if (rv.may_be_open()) {
                        emit(body->getEndLoc(), DiagKind::Leak, kDiagLeak, vd->getLocation());
                    }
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
