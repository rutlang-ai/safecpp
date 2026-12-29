#include "gate_common.h"

#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/StmtCXX.h"
#include "clang/Analysis/CFG.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/Diagnostic.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"

#include <cstdint>
#include <deque>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace {

using namespace clang;

enum class DiagKind : uint8_t {
    PersistentViewField = 1,
    InvalidatedAlias = 2,
    EscapingLambda = 3,
    CoroutineDanglingParam = 4,
    UseAfterMove = 5,
};

// 4-element move-state lattice:
//   Unknown (0b00) < {Valid (0b01), Moved (0b10)} < MaybeMoved (0b11)
// Join is bitwise OR, guaranteeing finite height (2) and monotone convergence.
enum class MoveState : uint8_t {
    Unknown = 0,
    Valid = 1,
    Moved = 2,
    MaybeMoved = 3,
};

inline MoveState join_move(MoveState a, MoveState b) {
    return static_cast<MoveState>(static_cast<uint8_t>(a) | static_cast<uint8_t>(b));
}

inline bool is_moved_state(MoveState s) {
    return s == MoveState::Moved || s == MoveState::MaybeMoved;
}

// Identifies a container storage location:
//   - Plain variable: {canonical ValueDecl*, nullptr}
//   - `this->field`:  {nullptr, canonical FieldDecl*}
//   - `obj.field`:    {canonical ValueDecl*, canonical FieldDecl*}
struct ContainerKey {
    const ValueDecl* base = nullptr;
    const FieldDecl* field = nullptr;

    bool operator==(const ContainerKey& o) const {
        return base == o.base && field == o.field;
    }
    bool operator!=(const ContainerKey& o) const { return !(*this == o); }
};

}  // namespace

namespace llvm {
template <>
struct DenseMapInfo<ContainerKey> {
    static inline ContainerKey getEmptyKey() {
        return ContainerKey{reinterpret_cast<const clang::ValueDecl*>(~uintptr_t{0}), nullptr};
    }
    static inline ContainerKey getTombstoneKey() {
        return ContainerKey{reinterpret_cast<const clang::ValueDecl*>(~uintptr_t{1}), nullptr};
    }
    static unsigned getHashValue(const ContainerKey& k) {
        uintptr_t h = reinterpret_cast<uintptr_t>(k.base);
        h = (h * 1315423911u) ^ reinterpret_cast<uintptr_t>(k.field);
        return static_cast<unsigned>(h ^ (h >> 32));
    }
    static bool isEqual(const ContainerKey& a, const ContainerKey& b) { return a == b; }
};
}  // namespace llvm

namespace {

const ValueDecl* canonical_value_decl(const ValueDecl* d) {
    if (!d) return nullptr;
    return dyn_cast<ValueDecl>(d->getCanonicalDecl());
}

const VarDecl* canonical_var_decl(const VarDecl* d) {
    if (!d) return nullptr;
    return dyn_cast<VarDecl>(d->getCanonicalDecl());
}

const FieldDecl* canonical_field_decl(const FieldDecl* f) {
    if (!f) return nullptr;
    return cast<FieldDecl>(f->getCanonicalDecl());
}

bool record_or_enclosing_has_annotation(const CXXRecordDecl* rd, llvm::StringRef tag) {
    for (const DeclContext* dc = rd; dc; dc = dc->getParent()) {
        const auto* cur = dyn_cast<CXXRecordDecl>(dc);
        if (!cur) break;
        for (const Decl* redecl : cur->redecls()) {
            if (safecpp_plugin::has_annotation(redecl, tag)) return true;
        }
        if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(cur)) {
            if (const ClassTemplateDecl* ctd = cts->getSpecializedTemplate()) {
                if (const CXXRecordDecl* templ = ctd->getTemplatedDecl()) {
                    for (const Decl* redecl : templ->redecls()) {
                        if (safecpp_plugin::has_annotation(redecl, tag)) return true;
                    }
                }
            }
        }
        // Only walk outward across anonymous structs/unions.
        if (!cur->isAnonymousStructOrUnion()) break;
    }
    return false;
}

bool decl_has_annotation_any_redecl(const Decl* d, llvm::StringRef tag) {
    if (!d) return false;
    for (const Decl* redecl : d->redecls()) {
        if (safecpp_plugin::has_annotation(redecl, tag)) return true;
    }
    return false;
}

bool param_has_async_retained(const FunctionDecl* fn, unsigned param_idx) {
    if (!fn) return false;
    for (const FunctionDecl* redecl : fn->redecls()) {
        if (safecpp_plugin::has_annotation(redecl, "safecpp.async_retained") ||
            safecpp_plugin::has_annotation(redecl, "rut.async_retained")) {
            return true;
        }
        if (param_idx < redecl->getNumParams()) {
            const ParmVarDecl* p = redecl->getParamDecl(param_idx);
            if (p && (safecpp_plugin::has_annotation(p, "safecpp.async_retained") ||
                      safecpp_plugin::has_annotation(p, "rut.async_retained"))) {
                return true;
            }
        }
    }
    if (const FunctionTemplateDecl* ftd = fn->getPrimaryTemplate()) {
        if (const FunctionDecl* tfn = ftd->getTemplatedDecl()) {
            if (safecpp_plugin::has_annotation(tfn, "safecpp.async_retained") ||
                safecpp_plugin::has_annotation(tfn, "rut.async_retained")) {
                return true;
            }
            if (param_idx < tfn->getNumParams()) {
                const ParmVarDecl* p = tfn->getParamDecl(param_idx);
                if (p && (safecpp_plugin::has_annotation(p, "safecpp.async_retained") ||
                          safecpp_plugin::has_annotation(p, "rut.async_retained"))) {
                    return true;
                }
            }
        }
    }
    return false;
}

bool param_is_out_param(const FunctionDecl* fn, unsigned param_idx) {
    if (!fn || param_idx >= fn->getNumParams()) return false;
    for (const FunctionDecl* redecl : fn->redecls()) {
        if (param_idx < redecl->getNumParams()) {
            const ParmVarDecl* p = redecl->getParamDecl(param_idx);
            if (p && safecpp_plugin::has_annotation(p, "safecpp.out_param")) return true;
        }
    }
    return false;
}

bool is_non_owning_view_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier()) return false;
    if (record_or_enclosing_has_annotation(rd, "safecpp.view")) return true;
    const llvm::StringRef name = rd->getName();
    if (rd->isInStdNamespace()) {
        if (name == "basic_string_view" || name == "string_view" || name == "wstring_view" ||
            name == "u8string_view" || name == "u16string_view" || name == "u32string_view" ||
            name == "span") {
            return true;
        }
    }
    return false;
}

bool is_non_owning_view_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType().getCanonicalType();
    const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
    return is_non_owning_view_record(rd);
}

bool is_std_function_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier() || !rd->isInStdNamespace()) return false;
    const llvm::StringRef name = rd->getName();
    return name == "function" || name == "move_only_function";
}

bool is_std_thread_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier() || !rd->isInStdNamespace()) return false;
    const llvm::StringRef name = rd->getName();
    return name == "thread" || name == "jthread";
}

bool is_std_move_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier()) return false;
    return callee->isInStdNamespace() && callee->getName() == "move";
}

bool is_std_move_or_forward_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier()) return false;
    if (!callee->isInStdNamespace()) return false;
    const llvm::StringRef name = callee->getName();
    return name == "move" || name == "forward";
}

bool is_iterator_like_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType().getCanonicalType();
    const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
    if (!rd) return false;
    if (rd->getIdentifier() && rd->getName().contains_insensitive("iter")) return true;
    const CXXRecordDecl* def = rd->getDefinition();
    if (!def) return false;
    bool has_deref = false;
    bool has_inc = false;
    for (const CXXMethodDecl* m : def->methods()) {
        if (!m) continue;
        const OverloadedOperatorKind ook = m->getOverloadedOperator();
        if (ook == OO_Star || ook == OO_Arrow) has_deref = true;
        if (ook == OO_PlusPlus) has_inc = true;
    }
    if (has_deref && has_inc) return true;
    for (const Decl* d : def->decls()) {
        if (const auto* td = dyn_cast<TypedefNameDecl>(d)) {
            if (td->getIdentifier()) {
                const llvm::StringRef n = td->getName();
                if (n == "iterator_category" || n == "iterator_concept") return true;
            }
        }
    }
    return false;
}

bool can_hold_container_alias(QualType qt) {
    if (qt.isNull()) return false;
    if (qt->isReferenceType()) return true;
    if (qt->isPointerType() && !qt->isFunctionPointerType()) return true;
    if (is_non_owning_view_type(qt)) return true;
    if (is_iterator_like_type(qt)) return true;
    return false;
}

bool is_container_mutating_method(const CXXMethodDecl* md) {
    if (!md) return false;
    if (decl_has_annotation_any_redecl(md, "safecpp.invalidates")) return true;
    const OverloadedOperatorKind ook = md->getOverloadedOperator();
    if (ook == OO_PlusEqual || ook == OO_Equal) return true;
    if (!md->getIdentifier()) return false;
    const llvm::StringRef name = md->getName();
    return name == "push_back" || name == "emplace_back" || name == "pop_back" ||
           name == "push_front" || name == "emplace_front" || name == "pop_front" ||
           name == "insert" || name == "emplace" || name == "erase" || name == "clear" ||
           name == "resize" || name == "reserve" || name == "shrink_to_fit" ||
           name == "append" || name == "assign" || name == "rehash" || name == "swap";
}

bool is_possible_iterator_type(QualType qt) {
    if (qt.isNull()) return false;
    if (qt->isReferenceType()) return false;
    const QualType canon = qt.getCanonicalType();
    if (canon->isPointerType() && !canon->isFunctionPointerType()) return true;
    if (canon->isRecordType()) return true;
    return false;
}

bool is_iterator_returning_method(const CXXMethodDecl* md) {
    if (!md || !md->getIdentifier()) return false;
    if (!is_possible_iterator_type(md->getReturnType())) return false;
    const llvm::StringRef name = md->getName();
    return name == "begin" || name == "cbegin" || name == "end" || name == "cend" ||
           name == "rbegin" || name == "crbegin" || name == "rend" || name == "crend" ||
           name == "insert" || name == "emplace" || name == "erase" || name == "find" ||
           name == "lower_bound" || name == "upper_bound";
}

bool is_container_alias_method(const CXXMethodDecl* md) {
    if (!md) return false;
    if (decl_has_annotation_any_redecl(md, "safecpp.view")) return true;
    if (isa<CXXConversionDecl>(md) && is_non_owning_view_type(md->getReturnType())) return true;
    const OverloadedOperatorKind ook = md->getOverloadedOperator();
    if (ook == OO_Subscript) return true;
    if (!md->getIdentifier()) return false;
    if (is_iterator_returning_method(md)) return true;
    const llvm::StringRef name = md->getName();
    const QualType ret = md->getReturnType();
    if (name == "data" || name == "c_str") {
        const QualType canon = ret.getNonReferenceType().getCanonicalType();
        return canon->isPointerType() && !canon->isFunctionPointerType();
    }
    if (name == "front" || name == "back" || name == "at") {
        if (ret.isNull()) return false;
        if (ret->isReferenceType() || is_non_owning_view_type(ret)) return true;
        const QualType canon = ret.getCanonicalType();
        return canon->isPointerType() && !canon->isFunctionPointerType();
    }
    if (name == "substr" || name == "subspan" || name == "first" || name == "last") {
        return is_non_owning_view_type(ret);
    }
    return false;
}

bool is_resetting_method_name(llvm::StringRef name) {
    return name == "clear" || name == "reset" || name == "assign" || name == "emplace" ||
           name == "swap";
}

bool is_noreturn_call(const CallExpr* call) {
    if (!call) return false;
    if (const FunctionDecl* callee = call->getDirectCallee()) {
        if (callee->isNoReturn()) return true;
        const unsigned bid = callee->getBuiltinID();
        if (bid == Builtin::BI__builtin_trap || bid == Builtin::BI__builtin_unreachable) {
            return true;
        }
    }
    if (const Expr* callee_expr = call->getCallee()) {
        QualType qt = callee_expr->getType();
        if (const auto* pt = qt->getAs<PointerType>()) qt = pt->getPointeeType();
        if (const auto* ft = qt->getAs<FunctionType>()) {
            if (ft->getNoReturnAttr()) return true;
        }
    }
    return false;
}

const Expr* strip_transparent(const Expr* e) {
    while (e) {
        if (const auto* p = dyn_cast<ParenExpr>(e)) {
            e = p->getSubExpr();
        } else if (const auto* c = dyn_cast<ExprWithCleanups>(e)) {
            e = c->getSubExpr();
        } else if (const auto* m = dyn_cast<MaterializeTemporaryExpr>(e)) {
            e = m->getSubExpr();
        } else if (const auto* b = dyn_cast<CXXBindTemporaryExpr>(e)) {
            e = b->getSubExpr();
        } else if (const auto* ce = dyn_cast<ConstantExpr>(e)) {
            e = ce->getSubExpr();
        } else if (const auto* s = dyn_cast<SubstNonTypeTemplateParmExpr>(e)) {
            e = s->getReplacement();
        } else if (const auto* ove = dyn_cast<OpaqueValueExpr>(e)) {
            if (!ove->getSourceExpr()) break;
            e = ove->getSourceExpr();
        } else if (const auto* da = dyn_cast<CXXDefaultArgExpr>(e)) {
            e = da->getExpr();
        } else if (const auto* rbo = dyn_cast<CXXRewrittenBinaryOperator>(e)) {
            e = rbo->getSemanticForm();
        } else {
            break;
        }
    }
    return e;
}

const Expr* strip_place_casts(const Expr* e) {
    while (e) {
        e = strip_transparent(e);
        if (!e) break;
        if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
            switch (ice->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_DerivedToBase:
                case CK_UncheckedDerivedToBase:
                case CK_BaseToDerived:
                case CK_BitCast:
                case CK_AddressSpaceConversion:
                    e = ice->getSubExpr();
                    continue;
                default:
                    break;
            }
        }
        break;
    }
    return e;
}

struct AliasInfo {
    llvm::SmallVector<ContainerKey, 2> origins;
    bool invalidated = false;

    bool add_origin(const ContainerKey& ck) {
        for (const ContainerKey& existing : origins) {
            if (existing == ck) return false;
        }
        origins.push_back(ck);
        return true;
    }

    bool depends_on(const ContainerKey& ck) const {
        for (const ContainerKey& existing : origins) {
            if (existing == ck) return true;
        }
        return false;
    }

    bool join_from(const AliasInfo& other) {
        bool changed = false;
        for (const ContainerKey& ck : other.origins) {
            if (add_origin(ck)) changed = true;
        }
        if (other.invalidated && !invalidated) {
            invalidated = true;
            changed = true;
        }
        return changed;
    }
};

struct CfgState {
    bool initialized = false;
    bool terminated = false;
    bool threw = false;

    bool halted() const { return terminated || threw; }

    // Check (b): local alias variable -> container origin(s) + invalidation bit.
    llvm::DenseMap<const ValueDecl*, AliasInfo> aliases;
    // Maps local reference aliases (`auto& ref = v;` / range-for `__range1`) to container keys.
    llvm::DenseMap<const ValueDecl*, ContainerKey> container_refs;
    // Maps local pointer aliases (`auto* p = &v;`, `std::addressof(v)`, `q = p`) to container keys.
    llvm::DenseMap<const ValueDecl*, ContainerKey> ptr_aliases;

    // Check (c): local variables currently holding a ref/this-capturing lambda closure.
    llvm::DenseSet<const ValueDecl*> ref_lambdas;

    // Check (e): local movable class variable -> MoveState.
    llvm::DenseMap<const ValueDecl*, MoveState> move_states;

    MoveState lookup_move(const ValueDecl* vd) const {
        const auto it = move_states.find(vd);
        if (it != move_states.end()) return it->second;
        return MoveState::Unknown;
    }

    void invalidate_container(const ContainerKey& ck) {
        for (auto& entry : aliases) {
            if (entry.second.depends_on(ck)) {
                entry.second.invalidated = true;
            }
        }
    }

    bool join_from(const CfgState& other) {
        if (!initialized) {
            initialized = true;
            terminated = false;
            threw = false;
            aliases = other.aliases;
            container_refs = other.container_refs;
            ptr_aliases = other.ptr_aliases;
            ref_lambdas = other.ref_lambdas;
            move_states = other.move_states;
            return true;
        }
        bool changed = false;

        // Join aliases (union of origins, OR of invalidated).
        for (const auto& entry : other.aliases) {
            auto it = aliases.find(entry.first);
            if (it == aliases.end()) {
                aliases[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }

        // Keep container_refs only when consistent across predecessors.
        llvm::SmallVector<const ValueDecl*, 4> drop_crefs;
        for (const auto& entry : container_refs) {
            const auto oit = other.container_refs.find(entry.first);
            if (oit == other.container_refs.end() || oit->second != entry.second) {
                drop_crefs.push_back(entry.first);
            }
        }
        for (const ValueDecl* vd : drop_crefs) {
            container_refs.erase(vd);
            changed = true;
        }

        // Keep ptr_aliases only when consistent across predecessors.
        llvm::SmallVector<const ValueDecl*, 4> drop_ptrs;
        for (const auto& entry : ptr_aliases) {
            const auto oit = other.ptr_aliases.find(entry.first);
            if (oit == other.ptr_aliases.end() || oit->second != entry.second) {
                drop_ptrs.push_back(entry.first);
            }
        }
        for (const ValueDecl* vd : drop_ptrs) {
            ptr_aliases.erase(vd);
            changed = true;
        }

        // Join ref_lambdas (union).
        for (const ValueDecl* vd : other.ref_lambdas) {
            if (ref_lambdas.insert(vd).second) changed = true;
        }

        // Join move_states (bitwise OR over {Unknown, Valid, Moved, MaybeMoved}).
        for (const auto& entry : other.move_states) {
            auto it = move_states.find(entry.first);
            if (it == move_states.end()) {
                move_states[entry.first] = entry.second;
                changed = true;
            } else {
                const MoveState joined = join_move(it->second, entry.second);
                if (joined != it->second) {
                    it->second = joined;
                    changed = true;
                }
            }
        }

        return changed;
    }
};

// Collect statements inside unevaluated operands (sizeof, alignof, noexcept, requires)
// so we never warn on uses inside unevaluated contexts.
class UnevaluatedStmtCollector : public RecursiveASTVisitor<UnevaluatedStmtCollector> {
    llvm::DenseSet<const Stmt*>& out;
    bool in_unevaluated = false;

public:
    explicit UnevaluatedStmtCollector(llvm::DenseSet<const Stmt*>& out) : out(out) {}

    bool TraverseStmt(Stmt* s) {
        if (!s) return true;
        if (in_unevaluated) {
            out.insert(s);
            return RecursiveASTVisitor::TraverseStmt(s);
        }
        if (isa<UnaryExprOrTypeTraitExpr>(s) || isa<CXXNoexceptExpr>(s) ||
            isa<RequiresExpr>(s)) {
            in_unevaluated = true;
            const bool ok = RecursiveASTVisitor::TraverseStmt(s);
            in_unevaluated = false;
            return ok;
        }
        return RecursiveASTVisitor::TraverseStmt(s);
    }
};

class LifetimeExtGateVisitor : public RecursiveASTVisitor<LifetimeExtGateVisitor> {
    ASTContext& context;
    std::string checkout;
    llvm::DenseSet<const FunctionDecl*> analyzed_functions;
    llvm::DenseSet<const FunctionDecl*> traversed_lambda_specs;
    llvm::DenseSet<const CXXRecordDecl*> checked_records;
    llvm::DenseSet<std::pair<unsigned, uint8_t>> reported;

public:
    static constexpr llvm::StringRef gate_name = "lifetime-ext";
    safecpp_plugin::GateWarnings warnings;

    LifetimeExtGateVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    // Check (a): Persistent non-owning pointer/reference/view fields.
    bool VisitCXXRecordDecl(const CXXRecordDecl* rd) {
        if (!rd || !rd->isThisDeclarationADefinition() || rd->isDependentContext() ||
            rd->isLambda() || rd->isImplicit()) {
            return true;
        }
        if (rd->isLocalClass() != nullptr) return true;
        if (!checked_records.insert(rd).second) return true;
        if (!safecpp_plugin::is_in_scope(context, checkout, rd->getLocation())) return true;
        if (record_or_enclosing_has_annotation(rd, "safecpp.allow_view_field") ||
            record_or_enclosing_has_annotation(rd, "safecpp.borrow_guard")) {
            return true;
        }

        for (const FieldDecl* field : rd->fields()) {
            if (!field || field->isImplicit()) continue;
            if (decl_has_annotation_any_redecl(field, "safecpp.allow_view_field")) continue;
            if (is_persistent_non_owning_field_type(field->getType())) {
                emit_diag(field->getLocation(),
                          DiagKind::PersistentViewField,
                          "persistent struct field stores raw pointer, reference, or non-owning view",
                          field->getSourceRange());
            }
        }
        return true;
    }

    bool VisitFunctionDecl(const FunctionDecl* fn) {
        analyze_function(fn);
        return true;
    }

    bool VisitLambdaExpr(const LambdaExpr* lambda) {
        if (!lambda) return true;
        const CXXMethodDecl* call_op = lambda->getCallOperator();
        if (call_op) {
            analyze_function(call_op);
        }
        const FunctionTemplateDecl* ftd = lambda->getDependentCallOperator();
        if (!ftd && call_op) {
            ftd = call_op->getDescribedFunctionTemplate();
        }
        if (ftd) {
            for (FunctionDecl* spec : ftd->specializations()) {
                if (!spec || !spec->hasBody()) continue;
                if (!traversed_lambda_specs.insert(spec).second) continue;
                analyze_function(spec);
                TraverseStmt(spec->getBody());
            }
        }
        return true;
    }

private:
    void emit_diag(SourceLocation loc, DiagKind kind, llvm::StringRef msg, SourceRange range) {
        if (loc.isInvalid()) return;
        const auto& sm = context.getSourceManager();
        const SourceLocation exp = sm.getExpansionLoc(loc);
        if (!safecpp_plugin::is_in_scope(context, checkout, exp)) return;
        if (!reported.insert({exp.getRawEncoding(), static_cast<uint8_t>(kind)}).second) return;
        warnings.report(context, loc, msg, range);
    }

    bool is_persistent_non_owning_field_type(QualType qt) const {
        if (qt.isNull()) return false;
        const QualType canon = qt.getCanonicalType();
        if (canon->isReferenceType()) return true;
        const QualType elem = context.getBaseElementType(canon);
        if (elem->isPointerType() && !elem->isFunctionPointerType()) return true;
        if (is_non_owning_view_type(elem)) return true;
        return false;
    }

    bool is_trackable_movable_var(const VarDecl* vd) const {
        if (!vd || vd->isImplicit()) return false;
        if (!vd->hasLocalStorage()) return false;
        const QualType qt = vd->getType();
        if (qt.isNull() || qt->isReferenceType()) return false;
        const QualType canon = qt.getCanonicalType();
        const CXXRecordDecl* rd = canon->getAsCXXRecordDecl();
        if (!rd || rd->isLambda() || !rd->hasDefinition()) return false;
        if (canon.isTriviallyCopyableType(context)) return false;
        return true;
    }

    // Extract a ContainerKey from an expression referencing a container variable or field.
    std::optional<ContainerKey> extract_container_key(const Expr* e, const CfgState& st) const {
        e = strip_place_casts(e);
        if (!e) return std::nullopt;

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                return extract_container_key(uo->getSubExpr(), st);
            }
            if (uo->getOpcode() == UO_AddrOf) {
                return extract_container_ptr_key(uo, st);
            }
            return std::nullopt;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (call->getNumArgs() == 1) {
                if (const FunctionDecl* callee = call->getDirectCallee()) {
                    const bool is_addressof =
                        (callee->isInStdNamespace() && callee->getIdentifier() &&
                         callee->getName() == "addressof") ||
                        callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                    if (is_addressof) {
                        return extract_container_ptr_key(call, st);
                    }
                }
            }
            return std::nullopt;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* vd = canonical_value_decl(dre->getDecl());
            if (!vd) return std::nullopt;
            const auto rit = st.container_refs.find(vd);
            if (rit != st.container_refs.end()) return rit->second;
            const auto pit = st.ptr_aliases.find(vd);
            if (pit != st.ptr_aliases.end()) return pit->second;
            return ContainerKey{vd, nullptr};
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
            if (!fd) return std::nullopt;
            fd = canonical_field_decl(fd);
            const Expr* base = strip_place_casts(me->getBase());
            if (!base) return std::nullopt;
            if (isa<CXXThisExpr>(base)) {
                return ContainerKey{nullptr, fd};
            }
            if (auto base_ck = extract_container_key(base, st)) {
                if (base_ck->base && !base_ck->field) {
                    return ContainerKey{base_ck->base, fd};
                }
            }
        }
        return std::nullopt;
    }

    // Extract the underlying container storage key from a pointer-to-container expression
    // such as `&v`, `std::addressof(v)`, or another tracked pointer variable `q = p`.
    std::optional<ContainerKey> extract_container_ptr_key(const Expr* e,
                                                          const CfgState& st) const {
        while (e) {
            e = strip_transparent(e);
            if (!e) return std::nullopt;
            if (const auto* cast = dyn_cast<CastExpr>(e)) {
                switch (cast->getCastKind()) {
                    case CK_LValueToRValue:
                    case CK_NoOp:
                    case CK_DerivedToBase:
                    case CK_UncheckedDerivedToBase:
                    case CK_BaseToDerived:
                    case CK_AddressSpaceConversion:
                        e = cast->getSubExpr();
                        continue;
                    default:
                        return std::nullopt;
                }
            }
            break;
        }
        if (!e) return std::nullopt;

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_AddrOf) {
                const Expr* sub = strip_place_casts(uo->getSubExpr());
                if (!sub) return std::nullopt;
                const QualType sub_ty = sub->getType().getNonReferenceType().getCanonicalType();
                if (!sub_ty->isRecordType() || is_non_owning_view_type(sub_ty) ||
                    is_iterator_like_type(sub_ty)) {
                    return std::nullopt;
                }
                return extract_container_key(sub, st);
            }
            return std::nullopt;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (call->getNumArgs() == 1) {
                if (const FunctionDecl* callee = call->getDirectCallee()) {
                    const bool is_addressof =
                        (callee->isInStdNamespace() && callee->getIdentifier() &&
                         callee->getName() == "addressof") ||
                        callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                    if (is_addressof) {
                        const Expr* arg0 = strip_place_casts(call->getArg(0));
                        if (!arg0) return std::nullopt;
                        const QualType arg_ty =
                            arg0->getType().getNonReferenceType().getCanonicalType();
                        if (!arg_ty->isRecordType() || is_non_owning_view_type(arg_ty) ||
                            is_iterator_like_type(arg_ty)) {
                            return std::nullopt;
                        }
                        return extract_container_key(arg0, st);
                    }
                }
            }
            return std::nullopt;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* vd = canonical_value_decl(dre->getDecl());
            if (!vd) return std::nullopt;
            const auto it = st.ptr_aliases.find(vd);
            if (it != st.ptr_aliases.end()) return it->second;
            if (isa<ParmVarDecl>(vd)) {
                const QualType vty = vd->getType().getNonReferenceType().getCanonicalType();
                if (const auto* pt = vty->getAs<PointerType>()) {
                    const QualType pointee = pt->getPointeeType().getCanonicalType();
                    if (pointee->isRecordType() && !is_non_owning_view_type(pointee) &&
                        !is_iterator_like_type(pointee)) {
                        return ContainerKey{vd, nullptr};
                    }
                }
            }
            return std::nullopt;
        }

        return std::nullopt;
    }

    // Extract container origin(s) for an expression producing an iterator, pointer,
    // reference, or non-owning view.
    void extract_alias_origins(const Expr* e,
                               const CfgState& st,
                               llvm::SmallVectorImpl<ContainerKey>& out,
                               bool allow_direct_container_var = false) const {
        e = strip_transparent(e);
        if (!e) return;

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            switch (cast->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_DerivedToBase:
                case CK_UncheckedDerivedToBase:
                case CK_BaseToDerived:
                case CK_BitCast:
                case CK_AddressSpaceConversion:
                case CK_UserDefinedConversion:
                case CK_ConstructorConversion:
                case CK_ArrayToPointerDecay:
                case CK_FunctionToPointerDecay:
                    extract_alias_origins(cast->getSubExpr(), st, out, allow_direct_container_var);
                    return;
                default:
                    return;
            }
        }

        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            extract_alias_origins(fcast->getSubExpr(), st, out, allow_direct_container_var);
            return;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            extract_alias_origins(cond->getTrueExpr(), st, out, allow_direct_container_var);
            extract_alias_origins(cond->getFalseExpr(), st, out, allow_direct_container_var);
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            switch (uo->getOpcode()) {
                case UO_Deref: {
                    const size_t before = out.size();
                    extract_alias_origins(uo->getSubExpr(), st, out, false);
                    if (out.size() == before && allow_direct_container_var) {
                        const QualType ty = uo->getType().getNonReferenceType();
                        if (ty->isRecordType() && !is_non_owning_view_type(ty)) {
                            if (auto ck = extract_container_key(uo, st)) {
                                add_unique(out, *ck);
                            }
                        }
                    }
                    return;
                }
                case UO_AddrOf:
                case UO_PreInc:
                case UO_PostInc:
                case UO_PreDec:
                case UO_PostDec:
                    extract_alias_origins(uo->getSubExpr(), st, out, false);
                    return;
                default:
                    return;
            }
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) {
                extract_alias_origins(bo->getLHS(), st, out, false);
                extract_alias_origins(bo->getRHS(), st, out, false);
            }
            return;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            extract_alias_origins(ase->getBase(), st, out, false);
            return;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            if (md && is_container_alias_method(md)) {
                const Expr* obj = mcall->getImplicitObjectArgument();
                if (obj) {
                    const size_t before = out.size();
                    extract_alias_origins(obj, st, out, false);
                    if (out.size() == before) {
                        if (auto ck = extract_container_key(obj, st)) {
                            add_unique(out, *ck);
                        }
                    }
                }
            }
            return;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            const OverloadedOperatorKind ook = ocall->getOperator();
            if (ook == OO_Subscript && ocall->getNumArgs() >= 1) {
                const Expr* recv = ocall->getArg(0);
                const size_t before = out.size();
                extract_alias_origins(recv, st, out, false);
                if (out.size() == before) {
                    if (auto ck = extract_container_key(recv, st)) {
                        add_unique(out, *ck);
                    }
                }
                return;
            }
            if ((ook == OO_Star || ook == OO_Plus || ook == OO_Minus || ook == OO_PlusPlus ||
                 ook == OO_MinusMinus) &&
                ocall->getNumArgs() >= 1) {
                extract_alias_origins(ocall->getArg(0), st, out, false);
                return;
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier() &&
                    call->getNumArgs() >= 1) {
                    const llvm::StringRef name = callee->getName();
                    if (name == "next" || name == "prev" || name == "move" || name == "forward") {
                        extract_alias_origins(call->getArg(0), st, out, allow_direct_container_var);
                        return;
                    }
                    const bool is_std_iter =
                        (name == "begin" || name == "cbegin" || name == "end" || name == "cend" ||
                         name == "rbegin" || name == "crbegin" || name == "rend" ||
                         name == "crend") &&
                        is_possible_iterator_type(call->getType());
                    const bool is_std_data =
                        name == "data" && !call->getType().isNull() &&
                        call->getType().getCanonicalType()->isPointerType() &&
                        !call->getType().getCanonicalType()->isFunctionPointerType();
                    if (is_std_iter || is_std_data) {
                        const Expr* arg0 = call->getArg(0);
                        const size_t before = out.size();
                        extract_alias_origins(arg0, st, out, false);
                        if (out.size() == before) {
                            if (auto ck = extract_container_key(arg0, st)) {
                                add_unique(out, *ck);
                            }
                        }
                        return;
                    }
                }
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            if (ctor->getNumArgs() >= 1) {
                const bool building_view = is_non_owning_view_type(ctor->getType());
                extract_alias_origins(ctor->getArg(0), st, out, building_view);
            }
            return;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* vd = canonical_value_decl(dre->getDecl());
            if (!vd) return;
            const auto it = st.aliases.find(vd);
            if (it != st.aliases.end()) {
                for (const ContainerKey& ck : it->second.origins) {
                    add_unique(out, ck);
                }
                return;
            }
            if (allow_direct_container_var) {
                const QualType vty = vd->getType().getNonReferenceType();
                if (vty->isRecordType() && !is_non_owning_view_type(vty)) {
                    if (auto ck = extract_container_key(dre, st)) {
                        add_unique(out, *ck);
                    }
                }
            }
            return;
        }

        if (allow_direct_container_var) {
            if (const auto* me = dyn_cast<MemberExpr>(e)) {
                const QualType mty = me->getType().getNonReferenceType();
                if (mty->isRecordType() && !is_non_owning_view_type(mty)) {
                    if (auto ck = extract_container_key(me, st)) {
                        add_unique(out, *ck);
                    }
                }
            }
        }
    }

    static void add_unique(llvm::SmallVectorImpl<ContainerKey>& out, const ContainerKey& ck) {
        for (const ContainerKey& existing : out) {
            if (existing == ck) return;
        }
        out.push_back(ck);
    }

    bool expr_returns_iterator(const Expr* e) const {
        e = strip_transparent(e);
        if (!e) return false;
        if (!is_possible_iterator_type(e->getType())) return false;
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            return is_iterator_returning_method(mcall->getMethodDecl());
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier()) {
                    const llvm::StringRef n = callee->getName();
                    return is_possible_iterator_type(callee->getReturnType()) &&
                           (n == "begin" || n == "cbegin" || n == "end" || n == "cend" ||
                            n == "rbegin" || n == "crbegin" || n == "rend" || n == "crend");
                }
            }
        }
        return false;
    }

    bool lambda_captures_ref_or_this(const LambdaExpr* le, const CfgState& st) const {
        if (!le) return false;
        for (const LambdaCapture& cap : le->captures()) {
            const LambdaCaptureKind kind = cap.getCaptureKind();
            if (kind == LCK_ByRef || kind == LCK_This) return true;
            if (le->isInitCapture(&cap) && cap.capturesVariable()) {
                if (const ValueDecl* vd = cap.getCapturedVar()) {
                    if (vd->getType()->isReferenceType()) return true;
                    if (const auto* var = dyn_cast<VarDecl>(vd)) {
                        if (const Expr* init = var->getInit()) {
                            if (find_escaping_lambda(init, st).has_value()) return true;
                        }
                    }
                }
            } else if (cap.capturesVariable()) {
                if (const ValueDecl* vd = canonical_value_decl(cap.getCapturedVar())) {
                    if (st.ref_lambdas.count(vd)) return true;
                }
            }
        }
        for (const Expr* init : le->capture_inits()) {
            if (init && find_escaping_lambda(init, st).has_value()) return true;
        }
        return false;
    }

    // Check if an expression directly is or contains an escaping ref/this-capturing lambda
    // (either inline LambdaExpr or a local variable recorded in `st.ref_lambdas`).
    // Returns the best SourceLocation & SourceRange to report on.
    std::optional<std::pair<SourceLocation, SourceRange>> find_escaping_lambda(
        const Expr* e,
        const CfgState& st) const {
        e = strip_transparent(e);
        if (!e) return std::nullopt;

        if (const auto* le = dyn_cast<LambdaExpr>(e)) {
            if (lambda_captures_ref_or_this(le, st)) {
                return std::make_pair(le->getBeginLoc(), le->getSourceRange());
            }
            return std::nullopt;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* vd = canonical_value_decl(dre->getDecl());
            if (vd && st.ref_lambdas.count(vd)) {
                return std::make_pair(dre->getLocation(), dre->getSourceRange());
            }
            return std::nullopt;
        }

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            return find_escaping_lambda(cast->getSubExpr(), st);
        }

        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            return find_escaping_lambda(fcast->getSubExpr(), st);
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            for (const Expr* arg : ctor->arguments()) {
                if (auto found = find_escaping_lambda(arg, st)) return found;
            }
            return std::nullopt;
        }

        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            for (const Expr* init : ile->inits()) {
                if (auto found = find_escaping_lambda(init, st)) return found;
            }
            return std::nullopt;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_move_or_forward_call(call) && call->getNumArgs() == 1) {
                return find_escaping_lambda(call->getArg(0), st);
            }
            return std::nullopt;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            if (auto found = find_escaping_lambda(cond->getTrueExpr(), st)) return found;
            return find_escaping_lambda(cond->getFalseExpr(), st);
        }

        return std::nullopt;
    }

    void check_escaping_lambda_expr(const Expr* e, const CfgState& st, bool emit_diags) {
        if (!emit_diags || !e) return;
        if (auto found = find_escaping_lambda(e, st)) {
            emit_diag(found->first,
                      DiagKind::EscapingLambda,
                      "escaping lambda captures local variable or this by reference",
                      found->second);
        }
    }

    // Returns true if `lhs` refers to storage that outlives the current function scope
    // (global, static local, member field of this/non-local, or out-parameter).
    bool is_escaping_assignment_target(const Expr* lhs) const {
        lhs = strip_place_casts(lhs);
        if (!lhs) return false;

        if (const auto* dre = dyn_cast<DeclRefExpr>(lhs)) {
            const auto* vd = dyn_cast_or_null<VarDecl>(dre->getDecl());
            if (!vd) return false;
            if (vd->hasGlobalStorage()) return true;  // global or static local
            if (isa<ParmVarDecl>(vd) && vd->getType()->isReferenceType()) return true;
            return false;
        }

        if (const auto* me = dyn_cast<MemberExpr>(lhs)) {
            const Expr* base = strip_place_casts(me->getBase());
            if (!base) return false;
            if (isa<CXXThisExpr>(base)) return true;
            if (me->isArrow()) return true;
            if (const auto* base_dre = dyn_cast<DeclRefExpr>(base)) {
                if (const auto* vd = dyn_cast_or_null<VarDecl>(base_dre->getDecl())) {
                    if (vd->hasGlobalStorage()) return true;
                    if (isa<ParmVarDecl>(vd) && vd->getType()->isReferenceType()) return true;
                }
            }
            return is_escaping_assignment_target(base);
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(lhs)) {
            if (uo->getOpcode() == UO_Deref) return true;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(lhs)) {
            return is_escaping_assignment_target(ase->getBase());
        }

        return false;
    }

    // If `arg` is `std::move(x)` where `x` is a tracked movable local variable, return `x`.
    const VarDecl* extract_std_moved_var(const Expr* arg) const {
        arg = strip_place_casts(arg);
        if (!arg) return nullptr;
        const auto* call = dyn_cast<CallExpr>(arg);
        if (!is_std_move_call(call)) return nullptr;
        const Expr* inner = strip_place_casts(call->getArg(0));
        const auto* dre = dyn_cast_or_null<DeclRefExpr>(inner);
        if (!dre) return nullptr;
        const auto* vd = dyn_cast_or_null<VarDecl>(dre->getDecl());
        if (!vd || !is_trackable_movable_var(vd)) return nullptr;
        return canonical_var_decl(vd);
    }

    // If `arg` is `std::move(c)` where `c` is a container-like record object, return its
    // ContainerKey so derived aliases are invalidated when `c` is consumed.
    std::optional<ContainerKey> extract_std_moved_container_key(const Expr* arg,
                                                                const CfgState& st) const {
        arg = strip_place_casts(arg);
        if (!arg) return std::nullopt;
        const auto* call = dyn_cast<CallExpr>(arg);
        if (!is_std_move_call(call)) return std::nullopt;
        const Expr* inner = strip_place_casts(call->getArg(0));
        if (!inner) return std::nullopt;
        const QualType inner_ty = inner->getType().getNonReferenceType().getCanonicalType();
        if (!inner_ty->isRecordType() || is_non_owning_view_type(inner_ty) ||
            is_iterator_like_type(inner_ty)) {
            return std::nullopt;
        }
        return extract_container_key(inner, st);
    }

    void consume_moved_expr(const Expr* arg, CfgState& st) const {
        if (const VarDecl* moved = extract_std_moved_var(arg)) {
            st.move_states[moved] = MoveState::Moved;
        }
        if (auto ck = extract_std_moved_container_key(arg, st)) {
            st.invalidate_container(*ck);
        }
    }

    // Check if an expression is a direct reference to a local non-reference variable.
    const VarDecl* extract_direct_local_var(const Expr* e) const {
        e = strip_place_casts(e);
        const auto* dre = dyn_cast_or_null<DeclRefExpr>(e);
        if (!dre) return nullptr;
        const auto* vd = dyn_cast_or_null<VarDecl>(dre->getDecl());
        if (!vd || !vd->hasLocalStorage()) return nullptr;
        return canonical_var_decl(vd);
    }

    void update_alias_for_var(const VarDecl* vd, const Expr* rhs, CfgState& st) const {
        if (!vd || !rhs) return;
        const ValueDecl* cvd = canonical_value_decl(vd);
        const QualType vty = vd->getType();

        // Track local container reference aliases like `auto& r = vec;` (including range-for
        // `__range1`), distinguishing them from element references like `auto& elem = vec[0];`.
        if (vty->isReferenceType()) {
            st.ptr_aliases.erase(cvd);
            llvm::SmallVector<ContainerKey, 2> origins;
            extract_alias_origins(rhs, st, origins, false);
            if (!origins.empty()) {
                AliasInfo info;
                info.origins = std::move(origins);
                info.invalidated = false;
                st.aliases[cvd] = std::move(info);
                st.container_refs.erase(cvd);
                return;
            }
            const Expr* unwrapped = strip_place_casts(rhs);
            if (unwrapped && (isa<DeclRefExpr>(unwrapped) || isa<MemberExpr>(unwrapped))) {
                if (auto ck = extract_container_key(unwrapped, st)) {
                    st.container_refs[cvd] = *ck;
                    st.aliases.erase(cvd);
                    return;
                }
            }
            if (const auto* uo = dyn_cast_or_null<UnaryOperator>(unwrapped)) {
                if (uo->getOpcode() == UO_Deref) {
                    const QualType deref_ty = uo->getType().getNonReferenceType().getCanonicalType();
                    if (deref_ty->isRecordType() && !is_non_owning_view_type(deref_ty) &&
                        !is_iterator_like_type(deref_ty)) {
                        if (auto ck = extract_container_key(uo, st)) {
                            st.container_refs[cvd] = *ck;
                            st.aliases.erase(cvd);
                            return;
                        }
                    }
                }
            }
            st.aliases.erase(cvd);
            st.container_refs.erase(cvd);
            return;
        }

        if (!can_hold_container_alias(vty) && !expr_returns_iterator(rhs)) {
            st.aliases.erase(cvd);
            st.ptr_aliases.erase(cvd);
            return;
        }

        llvm::SmallVector<ContainerKey, 2> origins;
        extract_alias_origins(rhs, st, origins, is_non_owning_view_type(vty));
        if (!origins.empty()) {
            AliasInfo info;
            info.origins = std::move(origins);
            info.invalidated = false;
            st.aliases[cvd] = std::move(info);
            st.ptr_aliases.erase(cvd);
            return;
        }

        st.aliases.erase(cvd);
        if (vty->isPointerType() && !vty->isFunctionPointerType()) {
            if (auto ck = extract_container_ptr_key(rhs, st)) {
                st.ptr_aliases[cvd] = *ck;
                return;
            }
        }
        st.ptr_aliases.erase(cvd);
    }

    void update_ref_lambda_for_var(const VarDecl* vd, const Expr* rhs, CfgState& st) const {
        if (!vd) return;
        const ValueDecl* cvd = canonical_value_decl(vd);
        // Only track closure-typed variables (not std::function which already warns at ctor).
        const QualType vty = vd->getType().getNonReferenceType().getCanonicalType();
        if (const CXXRecordDecl* rd = vty->getAsCXXRecordDecl()) {
            if (is_std_function_record(rd)) {
                st.ref_lambdas.erase(cvd);
                return;
            }
        }
        if (rhs && find_escaping_lambda(rhs, st).has_value()) {
            st.ref_lambdas.insert(cvd);
        } else {
            st.ref_lambdas.erase(cvd);
        }
    }

    void check_decl_ref_use(const DeclRefExpr* dre, const CfgState& st, bool emit_diags) {
        if (!emit_diags || !dre) return;
        const ValueDecl* cvd = canonical_value_decl(dre->getDecl());
        if (!cvd) return;

        // Check (b): use of invalidated iterator/pointer/reference/view alias.
        const auto ait = st.aliases.find(cvd);
        if (ait != st.aliases.end() && ait->second.invalidated) {
            emit_diag(dre->getLocation(),
                      DiagKind::InvalidatedAlias,
                      "use of iterator, pointer, or view invalidated by container mutation",
                      dre->getSourceRange());
        }

        // Check (e): use of object after std::move.
        if (is_moved_state(st.lookup_move(cvd))) {
            emit_diag(dre->getLocation(),
                      DiagKind::UseAfterMove,
                      "use of object after std::move",
                      dre->getSourceRange());
        }
    }

    void handle_assignment(const Expr* lhs,
                           const Expr* rhs,
                           const CXXMethodDecl* assign_md,
                           CfgState& st,
                           bool emit_diags,
                           const FunctionDecl* current_fn,
                           const llvm::DenseSet<const Stmt*>& cfg_stmts,
                           const llvm::DenseSet<const Stmt*>& unevaluated_stmts) {
        const VarDecl* lhs_vd = extract_direct_local_var(lhs);
        const bool lhs_is_ref = lhs_vd && lhs_vd->getType()->isReferenceType();

        // If LHS is a reference variable (e.g. `int& r = v[0]; r = 5;`) or complex lvalue
        // (e.g. `*p = 5;`), writing through it IS a use of the reference/pointer.
        if (!lhs_vd || lhs_is_ref) {
            check_and_transfer(lhs, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                               false);
        }

        // Evaluate RHS before mutating/restoring LHS.
        check_and_transfer(rhs, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts, false);
        if (st.halted()) return;

        // Check (c): escaping lambda assigned to global/static/member/out-param, std::function,
        // or SAFECPP_ASYNC_RETAINED operator=.
        if (is_escaping_assignment_target(lhs)) {
            check_escaping_lambda_expr(rhs, st, emit_diags);
        }
        if (assign_md &&
            (is_std_function_record(assign_md->getParent()) ||
             param_has_async_retained(
                 assign_md, assign_md->isExplicitObjectMemberFunction() ? 1u : 0u))) {
            check_escaping_lambda_expr(rhs, st, emit_diags);
        }

        // Check (b)/(e): move-assignment consumes std::move(x) on RHS.
        if (assign_md &&
            (assign_md->isMoveAssignmentOperator() ||
             (assign_md->getNumParams() >= 1 &&
              assign_md->getParamDecl(0)->getType()->isRValueReferenceType() &&
              !assign_md->getParamDecl(0)->getType().getNonReferenceType().isConstQualified()))) {
            consume_moved_expr(rhs, st);
        }

        // Check (b): container operator= invalidates aliases of LHS container.
        if (assign_md) {
            if (auto ck = extract_container_key(lhs, st)) {
                st.invalidate_container(*ck);
            }
        }

        // Reassigning a non-reference local variable restores MoveState & refreshes alias state.
        if (lhs_vd && !lhs_is_ref) {
            if (is_trackable_movable_var(lhs_vd)) {
                st.move_states[lhs_vd] = MoveState::Valid;
            }
            update_alias_for_var(lhs_vd, rhs, st);
            update_ref_lambda_for_var(lhs_vd, rhs, st);
        }
    }

    void check_and_transfer(const Stmt* s,
                            CfgState& st,
                            bool emit_diags,
                            const FunctionDecl* current_fn,
                            const llvm::DenseSet<const Stmt*>& cfg_stmts,
                            const llvm::DenseSet<const Stmt*>& unevaluated_stmts,
                            bool is_root) {
        if (!s || st.halted()) return;
        if (unevaluated_stmts.count(s)) return;
        if (!is_root && cfg_stmts.count(s)) return;

        if (const auto* cs = dyn_cast<CXXCatchStmt>(s)) {
            if (const VarDecl* ex_vd = canonical_var_decl(cs->getExceptionDecl())) {
                if (is_trackable_movable_var(ex_vd)) {
                    st.move_states[ex_vd] = MoveState::Valid;
                }
                st.aliases.erase(ex_vd);
                st.container_refs.erase(ex_vd);
                st.ptr_aliases.erase(ex_vd);
                st.ref_lambdas.erase(ex_vd);
            }
            return;
        }

        // For a LambdaExpr in an enclosing function, evaluate its capture initializers
        // (e.g. `[y = std::move(x)]`) in the enclosing CFG, but do NOT recurse into
        // its body (analyzed separately via VisitLambdaExpr/VisitFunctionDecl).
        if (const auto* le = dyn_cast<LambdaExpr>(s)) {
            for (const Expr* init : le->capture_inits()) {
                if (init) {
                    check_and_transfer(init, st, emit_diags, current_fn, cfg_stmts,
                                       unevaluated_stmts, false);
                }
            }
            return;
        }

        // Ignore `(void)var;` casts that merely silence unused-variable warnings.
        if (const auto* cast = dyn_cast<CastExpr>(s)) {
            if (cast->getCastKind() == CK_ToVoid) {
                const Expr* inner = strip_place_casts(cast->getSubExpr());
                if (isa_and_nonnull<DeclRefExpr>(inner)) return;
            }
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(s)) {
            check_decl_ref_use(dre, st, emit_diags);
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(s)) {
            if (bo->getOpcode() == BO_Assign) {
                handle_assignment(bo->getLHS(), bo->getRHS(), nullptr, st, emit_diags, current_fn,
                                  cfg_stmts, unevaluated_stmts);
                return;
            }
            check_and_transfer(bo->getLHS(), st, emit_diags, current_fn, cfg_stmts,
                               unevaluated_stmts, false);
            check_and_transfer(bo->getRHS(), st, emit_diags, current_fn, cfg_stmts,
                               unevaluated_stmts, false);
            if (!st.halted() && bo->isCompoundAssignmentOp()) {
                if (const VarDecl* lhs_vd = extract_direct_local_var(bo->getLHS())) {
                    if (!lhs_vd->getType()->isReferenceType()) {
                        st.ptr_aliases.erase(lhs_vd);
                    }
                }
            }
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(s)) {
            check_and_transfer(uo->getSubExpr(), st, emit_diags, current_fn, cfg_stmts,
                               unevaluated_stmts, false);
            if (!st.halted() && uo->isIncrementDecrementOp()) {
                if (const VarDecl* sub_vd = extract_direct_local_var(uo->getSubExpr())) {
                    if (!sub_vd->getType()->isReferenceType()) {
                        st.ptr_aliases.erase(sub_vd);
                    }
                }
            }
            return;
        }

        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
            for (const Decl* d : ds->decls()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) continue;
                const Expr* init = vd->getInit();
                if (init) {
                    check_and_transfer(init, st, emit_diags, current_fn, cfg_stmts,
                                       unevaluated_stmts, false);
                    if (st.halted()) return;
                }

                // Check (c): static local initialized with ref/this-capturing lambda escapes.
                if (vd->hasGlobalStorage() && init) {
                    check_escaping_lambda_expr(init, st, emit_diags);
                }

                const VarDecl* cvd = canonical_var_decl(vd);
                if (is_trackable_movable_var(cvd)) {
                    st.move_states[cvd] = MoveState::Valid;
                }
                if (init) {
                    update_alias_for_var(cvd, init, st);
                    update_ref_lambda_for_var(cvd, init, st);
                } else {
                    st.aliases.erase(cvd);
                    st.container_refs.erase(cvd);
                    st.ptr_aliases.erase(cvd);
                    st.ref_lambdas.erase(cvd);
                }
            }
            return;
        }

        if (const auto* ret = dyn_cast<ReturnStmt>(s)) {
            if (const Expr* rv = ret->getRetValue()) {
                check_and_transfer(rv, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
                if (!st.halted()) {
                    check_escaping_lambda_expr(rv, st, emit_diags);
                }
            }
            return;
        }

        if (const auto* coret = dyn_cast<CoreturnStmt>(s)) {
            if (const Expr* rv = coret->getOperand()) {
                check_and_transfer(rv, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
                if (!st.halted()) {
                    check_escaping_lambda_expr(rv, st, emit_diags);
                }
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* rd = cd ? cd->getParent() : nullptr;

            for (const Expr* arg : ctor->arguments()) {
                check_and_transfer(arg, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
            }
            if (st.halted()) return;

            // Check (c): std::thread / std::jthread / std::function / SAFECPP_ASYNC_RETAINED ctor.
            const bool is_escape_ctor =
                rd && (is_std_thread_record(rd) || is_std_function_record(rd));
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const Expr* arg = ctor->getArg(i);
                if (is_escape_ctor || (cd && param_has_async_retained(cd, i))) {
                    check_escaping_lambda_expr(arg, st, emit_diags);
                }
            }

            // Check (b)/(e): move-constructor or constructor parameter taking non-const T&&.
            if (cd) {
                for (unsigned i = 0; i < ctor->getNumArgs() && i < cd->getNumParams(); ++i) {
                    const ParmVarDecl* param = cd->getParamDecl(i);
                    const bool consumes =
                        (cd->isMoveConstructor() && i == 0) ||
                        (param && param->getType()->isRValueReferenceType() &&
                         !param->getType().getNonReferenceType().isConstQualified());
                    if (consumes) {
                        consume_moved_expr(ctor->getArg(i), st);
                    }
                }
            }
            return;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(s)) {
            const OverloadedOperatorKind ook = ocall->getOperator();
            const FunctionDecl* callee = ocall->getDirectCallee();
            const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);

            // Handle overloaded assignment operator `lhs = rhs`.
            if (ook == OO_Equal && ocall->getNumArgs() == 2) {
                handle_assignment(ocall->getArg(0), ocall->getArg(1), md, st, emit_diags,
                                  current_fn, cfg_stmts, unevaluated_stmts);
                return;
            }

            // Evaluate arguments.
            for (const Expr* arg : ocall->arguments()) {
                check_and_transfer(arg, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
            }
            if (st.halted()) return;

            // Check (b): mutating operator like `s += "abc"`.
            if (md && is_container_mutating_method(md) && ocall->getNumArgs() >= 1) {
                if (auto ck = extract_container_key(ocall->getArg(0), st)) {
                    st.invalidate_container(*ck);
                }
            } else if (ook == OO_PlusEqual && ocall->getNumArgs() >= 1) {
                if (auto ck = extract_container_key(ocall->getArg(0), st)) {
                    st.invalidate_container(*ck);
                }
            }

            // Check (c): SAFECPP_ASYNC_RETAINED parameter on overloaded operator.
            // Check (b)/(e): non-const T&& parameter consumes std::move(x).
            if (callee) {
                const unsigned arg_offset =
                    (md && !md->isExplicitObjectMemberFunction()) ? 1u : 0u;
                for (unsigned i = arg_offset; i < ocall->getNumArgs(); ++i) {
                    const unsigned pidx = i - arg_offset;
                    if (param_has_async_retained(callee, pidx)) {
                        check_escaping_lambda_expr(ocall->getArg(i), st, emit_diags);
                    }
                    if (pidx < callee->getNumParams()) {
                        const ParmVarDecl* param = callee->getParamDecl(pidx);
                        if (param && param->getType()->isRValueReferenceType() &&
                            !param->getType().getNonReferenceType().isConstQualified()) {
                            consume_moved_expr(ocall->getArg(i), st);
                        }
                    }
                }
            }

            if (is_noreturn_call(ocall)) st.terminated = true;
            return;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(s)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();

            // Explicit `x.operator=(rhs)` call.
            if (md && md->getOverloadedOperator() == OO_Equal && obj && mcall->getNumArgs() == 1) {
                handle_assignment(obj, mcall->getArg(0), md, st, emit_diags, current_fn, cfg_stmts,
                                  unevaluated_stmts);
                return;
            }

            // Resetting methods (`clear`, `reset`, `assign`, `emplace`, `swap`) on a moved-from
            // local variable restore it to Valid instead of triggering Use-After-Move.
            const VarDecl* reset_vd = nullptr;
            if (md && md->getIdentifier() && is_resetting_method_name(md->getName()) && obj) {
                const auto* me = dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                if (!me || !me->isArrow()) {
                    const VarDecl* obj_vd = extract_direct_local_var(obj);
                    if (obj_vd && !obj_vd->getType()->isReferenceType() &&
                        is_trackable_movable_var(obj_vd)) {
                        reset_vd = obj_vd;
                    }
                }
            }

            if (!reset_vd) {
                check_and_transfer(mcall->getCallee(), st, emit_diags, current_fn, cfg_stmts,
                                   unevaluated_stmts, false);
            }
            for (const Expr* arg : mcall->arguments()) {
                check_and_transfer(arg, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
            }
            if (st.halted()) return;

            // Check (c): async-retained method parameter or member container storing callback.
            if (md) {
                for (unsigned i = 0; i < mcall->getNumArgs(); ++i) {
                    if (param_has_async_retained(md, i)) {
                        check_escaping_lambda_expr(mcall->getArg(i), st, emit_diags);
                    }
                }
            }

            // Check (b)/(e): consuming T&& arguments.
            if (md) {
                for (unsigned i = 0; i < mcall->getNumArgs() && i < md->getNumParams(); ++i) {
                    const ParmVarDecl* param = md->getParamDecl(i);
                    if (param && param->getType()->isRValueReferenceType() &&
                        !param->getType().getNonReferenceType().isConstQualified()) {
                        consume_moved_expr(mcall->getArg(i), st);
                    }
                }
            }

            // Restore reset_vd to Valid after evaluating arguments.
            if (reset_vd) {
                st.move_states[reset_vd] = MoveState::Valid;
            }

            // Check (b): container mutation invalidates all derived aliases.
            // Member `swap(other)` mutates both the receiver and the argument container.
            if (md && is_container_mutating_method(md) && obj) {
                const std::optional<ContainerKey> obj_ck = extract_container_key(obj, st);
                if (obj_ck) {
                    st.invalidate_container(*obj_ck);
                }
                if (md->getIdentifier() && md->getName() == "swap" && mcall->getNumArgs() == 1) {
                    if (auto arg_ck = extract_container_key(mcall->getArg(0), st)) {
                        if (!obj_ck || *arg_ck != *obj_ck) {
                            st.invalidate_container(*arg_ck);
                        }
                    }
                }
            }

            if (is_noreturn_call(mcall)) st.terminated = true;
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(s)) {
            const FunctionDecl* callee = call->getDirectCallee();

            // Evaluate callee first.
            check_and_transfer(call->getCallee(), st, emit_diags, current_fn, cfg_stmts,
                               unevaluated_stmts, false);

            // Evaluate arguments, skipping UAM warning for explicit SAFECPP_OUT_PARAM args.
            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                const Expr* arg = call->getArg(i);
                if (callee && param_is_out_param(callee, i)) {
                    if (const VarDecl* out_vd = extract_direct_local_var(arg)) {
                        if (!out_vd->getType()->isReferenceType() &&
                            is_trackable_movable_var(out_vd)) {
                            continue;
                        }
                    }
                }
                check_and_transfer(arg, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
            }
            if (st.halted()) return;

            // Check (c): std::async or SAFECPP_ASYNC_RETAINED sink.
            const bool is_std_async =
                callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                callee->getName() == "async";
            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                if (is_std_async || (callee && param_has_async_retained(callee, i))) {
                    check_escaping_lambda_expr(call->getArg(i), st, emit_diags);
                }
            }

            // Check (b)/(e): non-const T&& parameters consume std::move(x) (except std::move/forward).
            if (callee && !is_std_move_or_forward_call(call)) {
                for (unsigned i = 0; i < call->getNumArgs() && i < callee->getNumParams(); ++i) {
                    const ParmVarDecl* param = callee->getParamDecl(i);
                    if (param && param->getType()->isRValueReferenceType() &&
                        !param->getType().getNonReferenceType().isConstQualified()) {
                        consume_moved_expr(call->getArg(i), st);
                    }
                    if (param_is_out_param(callee, i)) {
                        if (const VarDecl* out_vd = extract_direct_local_var(call->getArg(i))) {
                            if (is_trackable_movable_var(out_vd)) {
                                st.move_states[out_vd] = MoveState::Valid;
                            }
                        }
                    }
                    if (param && param->getType()->isLValueReferenceType() &&
                        !param->getType().getNonReferenceType().isConstQualified()) {
                        if (const VarDecl* arg_vd = extract_direct_local_var(call->getArg(i))) {
                            if (!arg_vd->getType()->isReferenceType() &&
                                arg_vd->getType()->isPointerType()) {
                                st.ptr_aliases.erase(arg_vd);
                            }
                        }
                    }
                }
            }

            // `swap(a, b)` (including `std::swap` and ADL `swap`) mutates both containers.
            if (callee && callee->getIdentifier() && callee->getName() == "swap" &&
                call->getNumArgs() == 2) {
                std::optional<ContainerKey> first_ck;
                for (unsigned i = 0; i < 2; ++i) {
                    const bool mutating_param =
                        callee->isInStdNamespace() ||
                        (i < callee->getNumParams() &&
                         callee->getParamDecl(i)->getType()->isLValueReferenceType() &&
                         !callee->getParamDecl(i)->getType().getNonReferenceType().isConstQualified());
                    if (!mutating_param) continue;
                    if (auto ck = extract_container_key(call->getArg(i), st)) {
                        if (i == 0) {
                            first_ck = ck;
                            st.invalidate_container(*ck);
                        } else if (!first_ck || *ck != *first_ck) {
                            st.invalidate_container(*ck);
                        }
                    }
                }
            }

            if (is_noreturn_call(call)) st.terminated = true;
            return;
        }

        if (isa<CXXThrowExpr>(s)) {
            for (const Stmt* child : s->children()) {
                if (child) {
                    check_and_transfer(child, st, emit_diags, current_fn, cfg_stmts,
                                       unevaluated_stmts, false);
                }
            }
            if (!st.terminated) {
                st.threw = true;
            }
            return;
        }

        // Generic traversal for remaining expression/statement wrappers.
        for (const Stmt* child : s->children()) {
            if (child) {
                check_and_transfer(child, st, emit_diags, current_fn, cfg_stmts,
                                   unevaluated_stmts, false);
            }
        }
    }

    void process_block_elements(const CFGBlock* b,
                                CfgState& cur,
                                bool emit_diags,
                                const FunctionDecl* fn,
                                const llvm::DenseSet<const Stmt*>& cfg_stmts,
                                const llvm::DenseSet<const Stmt*>& unevaluated_stmts) {
        for (const CFGElement& elem : *b) {
            if (cur.halted()) break;
            if (const auto cfg_init = elem.getAs<CFGInitializer>()) {
                if (const CXXCtorInitializer* init = cfg_init->getInitializer()) {
                    if (const Expr* init_expr = init->getInit()) {
                        if (!unevaluated_stmts.count(init_expr)) {
                            check_and_transfer(init_expr, cur, emit_diags, fn, cfg_stmts,
                                               unevaluated_stmts, true);
                            if (!cur.halted() && init->isMemberInitializer()) {
                                check_escaping_lambda_expr(init_expr, cur, emit_diags);
                            }
                        }
                    }
                }
            } else if (const auto cfg_stmt = elem.getAs<CFGStmt>()) {
                const Stmt* cfg_s = cfg_stmt->getStmt();
                if (!unevaluated_stmts.count(cfg_s)) {
                    check_and_transfer(cfg_s, cur, emit_diags, fn, cfg_stmts, unevaluated_stmts,
                                       true);
                }
            }
        }
        if (!cur.halted()) {
            if (const Stmt* term = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(term) && !unevaluated_stmts.count(term)) {
                    check_and_transfer(term, cur, emit_diags, fn, cfg_stmts, unevaluated_stmts,
                                       true);
                }
            }
        }
    }

    // Check (d): Coroutine dangling reference/view parameter.
    void check_coroutine_params(const FunctionDecl* fn) {
        for (const ParmVarDecl* param : fn->parameters()) {
            if (!param) continue;
            const QualType qt = param->getType();
            if (qt->isReferenceType() || is_non_owning_view_type(qt)) {
                emit_diag(param->getLocation(),
                          DiagKind::CoroutineDanglingParam,
                          "coroutine parameter passed by reference or non-owning view may dangle "
                          "across suspension",
                          param->getSourceRange());
            }
        }
    }

    void analyze_function(const FunctionDecl* fn) {
        if (!fn || !fn->doesThisDeclarationHaveABody() || fn->isDependentContext() ||
            fn->isDefaulted()) {
            return;
        }
        if (!analyzed_functions.insert(fn).second) return;
        if (!safecpp_plugin::is_in_scope(context, checkout, fn->getLocation())) return;

        Stmt* body = fn->getBody();
        if (!body) return;

        // Check (d): Coroutine functions.
        Stmt* cfg_body = body;
        if (const auto* coro = dyn_cast<CoroutineBodyStmt>(body)) {
            check_coroutine_params(fn);
            if (Stmt* user_body = coro->getBody()) {
                cfg_body = user_body;
            }
        }

        llvm::DenseSet<const Stmt*> unevaluated_stmts;
        UnevaluatedStmtCollector(unevaluated_stmts).TraverseStmt(cfg_body);

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = false;
        opts.AddTemporaryDtors = false;
        opts.AddInitializers = true;
        const std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, cfg_body, &context, opts);
        if (!cfg) return;

        const unsigned num_blocks = cfg->getNumBlockIDs();
        if (num_blocks == 0 || num_blocks > 4096) return;

        // Compute structurally reachable blocks from entry.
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

        // Collect top-level CFGStmt pointers so parent expressions do not re-evaluate
        // sub-expressions that were already evaluated in their own CFG blocks.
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

        // Initialize value parameters as Valid for Check (e).
        for (const ParmVarDecl* param : fn->parameters()) {
            if (!param) continue;
            const VarDecl* cparam = canonical_var_decl(param);
            if (is_trackable_movable_var(cparam)) {
                in_states[entry_bid].move_states[cparam] = MoveState::Valid;
            }
        }

        // Worklist fixed-point iteration.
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
            cur.terminated = false;
            cur.threw = false;
            process_block_elements(b, cur, false, fn, cfg_stmts, unevaluated_stmts);
            if (cur.terminated) continue;

            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                const CFGBlock* s = succ.getReachableBlock();
                if (!s || !reachable.test(s->getBlockID())) continue;
                if (cur.threw) {
                    if (s == &cfg->getExit()) continue;
                    const bool is_exception_target =
                        isa_and_nonnull<CXXTryStmt>(s->getTerminatorStmt()) ||
                        isa_and_nonnull<CXXCatchStmt>(s->getLabel());
                    if (!is_exception_target) continue;
                }

                const unsigned sid = s->getBlockID();
                if (in_states[sid].join_from(cur)) {
                    if (!in_worklist.test(sid)) {
                        in_worklist.set(sid);
                        worklist.push_back(s);
                    }
                }
            }
        }

        // Final diagnostic pass over converged reachable block entry states.
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            if (!in_states[b->getBlockID()].initialized) continue;
            CfgState cur = in_states[b->getBlockID()];
            cur.terminated = false;
            cur.threw = false;
            process_block_elements(b, cur, true, fn, cfg_stmts, unevaluated_stmts);
        }
    }
};

using LifetimeExtGateAction = safecpp_plugin::GateAction<LifetimeExtGateVisitor>;

static FrontendPluginRegistry::Add<LifetimeExtGateAction> lifetime_ext_gate_registration(
    "safecpp-lifetime-ext-gate",
    "Check for persistent non-owning fields, container alias invalidation, escaping reference "
    "lambdas, coroutine dangling parameters, and CFG use-after-move");

}  // namespace
