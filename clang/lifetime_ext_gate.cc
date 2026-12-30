#include "gate_common.h"

#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/CXXInheritance.h"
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

#include <algorithm>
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

// Identifies a container storage location as a base (variable or implicit `this`)
// plus a chain of member-field and element-access steps:
//   - Plain variable `v`:       {canonical ValueDecl*, {}}
//   - Implicit `*this`:         {nullptr, {}}
//   - `this->inner.items`:      {nullptr, {Field(inner), Field(items)}}
//   - `v[0].items`:             {canonical ValueDecl*, {ConstIndex(0), Field(items)}}
//   - `v[i]` / `v.back()`:      {canonical ValueDecl*, {WildcardElem}}
constexpr size_t kMaxContainerPathDepth = 16;

struct ContainerStep {
    enum class Kind : uint8_t {
        Field = 0,
        ConstIndex = 1,
        WildcardElem = 2,
        AllocSite = 3,
    };

    Kind kind = Kind::Field;
    const FieldDecl* field = nullptr;
    const void* alloc_site = nullptr;
    int64_t index = 0;
    // True for element steps whose element type is a pointer (e.g. `std::vector<Container*>`),
    // where mutating the outer container destroys the pointer slot, not the pointee container.
    bool is_indirect = false;

    static ContainerStep make_field(const FieldDecl* f) {
        ContainerStep s;
        s.kind = Kind::Field;
        s.field = f;
        return s;
    }

    static ContainerStep make_index(int64_t idx, bool indirect = false) {
        ContainerStep s;
        s.kind = Kind::ConstIndex;
        s.index = idx;
        s.is_indirect = indirect;
        return s;
    }

    static ContainerStep make_wildcard(bool indirect = false) {
        ContainerStep s;
        s.kind = Kind::WildcardElem;
        s.is_indirect = indirect;
        return s;
    }

    static ContainerStep make_alloc_site(const void* site) {
        ContainerStep s;
        s.kind = Kind::AllocSite;
        s.alloc_site = site;
        s.is_indirect = true;
        return s;
    }

    bool may_match(const ContainerStep& other) const {
        if (kind == Kind::AllocSite || other.kind == Kind::AllocSite) {
            return kind == Kind::AllocSite && other.kind == Kind::AllocSite &&
                   alloc_site == other.alloc_site;
        }
        if (kind == Kind::Field || other.kind == Kind::Field) {
            return kind == Kind::Field && other.kind == Kind::Field && field == other.field;
        }
        if (kind == Kind::ConstIndex && other.kind == Kind::ConstIndex) {
            return index == other.index;
        }
        return true;
    }

    bool operator==(const ContainerStep& o) const {
        return kind == o.kind && field == o.field && alloc_site == o.alloc_site &&
               index == o.index && is_indirect == o.is_indirect;
    }
    bool operator!=(const ContainerStep& o) const { return !(*this == o); }
    bool operator<(const ContainerStep& o) const {
        if (kind != o.kind) return kind < o.kind;
        if (field != o.field) return field < o.field;
        if (alloc_site != o.alloc_site) return alloc_site < o.alloc_site;
        if (index != o.index) return index < o.index;
        return is_indirect < o.is_indirect;
    }
};

struct ContainerKey {
    const ValueDecl* base = nullptr;
    llvm::SmallVector<ContainerStep, 4> steps;

    bool is_plain_var() const { return base != nullptr && steps.empty(); }

    // True iff `this` may refer to the exact same container storage location as `other`
    // (same path depth, compatible steps). Used for iterator-only invalidation (e.g.
    // `std::unordered_map::operator[]` rehashing) where inner container iterators survive.
    bool may_match_exact(const ContainerKey& other) const {
        if (base != other.base) return false;
        if (steps.size() != other.steps.size()) return false;
        for (size_t i = 0; i < steps.size(); ++i) {
            if (!steps[i].may_match(other.steps[i])) return false;
        }
        return true;
    }

    // True iff `this` may refer to the same storage location as `other`, or to an
    // enclosing value subobject / enclosing container of `other` (not crossing a
    // pointer/reference field or pointer-valued container element).
    bool is_prefix_of(const ContainerKey& other) const {
        if (base != other.base) return false;
        if (steps.size() > other.steps.size()) return false;
        for (size_t i = 0; i < steps.size(); ++i) {
            if (!steps[i].may_match(other.steps[i])) return false;
        }
        for (size_t i = steps.size(); i < other.steps.size(); ++i) {
            if (other.steps[i].kind == ContainerStep::Kind::Field) {
                const QualType fty = other.steps[i].field->getType();
                if (fty->isPointerType() || fty->isReferenceType()) return false;
            } else if (other.steps[i].is_indirect) {
                return false;
            }
        }
        return true;
    }

    bool operator==(const ContainerKey& o) const {
        return base == o.base && steps == o.steps;
    }
    bool operator!=(const ContainerKey& o) const { return !(*this == o); }
    bool operator<(const ContainerKey& o) const {
        if (base != o.base) return base < o.base;
        return std::lexicographical_compare(steps.begin(), steps.end(), o.steps.begin(),
                                            o.steps.end());
    }
};

bool is_reference_to_existing_object(const DecompositionDecl* dd) {
    if (!dd || !dd->getType()->isReferenceType()) return false;
    const Expr* init = dd->getInit();
    while (init) {
        if (const auto* c = dyn_cast<ExprWithCleanups>(init)) {
            init = c->getSubExpr();
        } else if (const auto* p = dyn_cast<ParenExpr>(init)) {
            init = p->getSubExpr();
        } else {
            break;
        }
    }
    return init && !isa<MaterializeTemporaryExpr>(init);
}

// True iff `ck` represents function-local storage (a local variable, owning
// structured binding, or by-value parameter, or a direct value subobject/element
// thereof) destroyed when the current function returns. A `ContainerKey` whose
// `base` is a pointer or reference `VarDecl` represents that pointer's pointee
// (`*p`) or reference's referent — i.e., caller-owned or external storage, not
// the stack slot of the pointer/reference variable itself. Crossing a
// pointer/reference field or an indirect (pointer-valued) element likewise
// leaves the local object's storage.
bool is_local_storage_container_key(const ContainerKey& ck) {
    QualType vty;
    if (const auto* bd = dyn_cast_or_null<BindingDecl>(ck.base)) {
        const auto* dd = dyn_cast_or_null<DecompositionDecl>(bd->getDecomposedDecl());
        if (!dd || !dd->hasLocalStorage() || is_reference_to_existing_object(dd)) return false;
        vty = bd->getType();
    } else if (const auto* vd = dyn_cast_or_null<VarDecl>(ck.base)) {
        if (!vd->hasLocalStorage() || isa<DecompositionDecl>(vd)) return false;
        vty = vd->getType();
    } else {
        return false;
    }
    if (vty.isNull() || vty->isReferenceType() || vty->isPointerType()) return false;
    for (const ContainerStep& step : ck.steps) {
        if (step.kind == ContainerStep::Kind::Field) {
            const QualType fty = step.field ? step.field->getType() : QualType();
            if (!fty.isNull() && (fty->isPointerType() || fty->isReferenceType())) {
                return false;
            }
        } else if (step.is_indirect) {
            return false;
        }
    }
    return true;
}

enum class InvalidationKind : uint8_t {
    None = 0,
    IteratorsOnly = 1,
    DescendantsOnly = 2,
    All = 3,
};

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
    auto check_fn_redecls = [param_idx](const FunctionDecl* f) -> bool {
        if (!f) return false;
        for (const FunctionDecl* redecl : f->redecls()) {
            if (param_idx < redecl->getNumParams()) {
                const ParmVarDecl* p = redecl->getParamDecl(param_idx);
                if (p && safecpp_plugin::has_annotation(p, "safecpp.out_param")) return true;
            }
        }
        return false;
    };
    if (check_fn_redecls(fn)) return true;
    if (const FunctionTemplateDecl* ftd = fn->getPrimaryTemplate()) {
        if (check_fn_redecls(ftd->getTemplatedDecl())) return true;
    }
    if (const FunctionDecl* pattern = fn->getInstantiatedFromMemberFunction()) {
        if (check_fn_redecls(pattern)) return true;
    }
    if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
        for (const CXXMethodDecl* overridden : md->overridden_methods()) {
            if (param_is_out_param(overridden, param_idx)) return true;
        }
    }
    return false;
}

bool is_std_namespace_ctx(const DeclContext* dc) {
    while (dc) {
        dc = dc->getRedeclContext();
        const auto* ns = dyn_cast<NamespaceDecl>(dc);
        if (!ns) return false;
        if (ns->isInline()) {
            dc = ns->getParent();
            continue;
        }
        return ns->isStdNamespace();
    }
    return false;
}

bool is_in_std_ranges_namespace(const Decl* d) {
    if (!d) return false;
    const DeclContext* dc = d->getDeclContext();
    while (dc) {
        dc = dc->getRedeclContext();
        const auto* ns = dyn_cast<NamespaceDecl>(dc);
        if (!ns) return false;
        if (ns->isInline()) {
            dc = ns->getParent();
            continue;
        }
        if (ns->getIdentifier() && ns->getName() == "ranges") {
            return is_std_namespace_ctx(ns->getParent());
        }
        return false;
    }
    return false;
}

bool is_in_std_execution_namespace(const Decl* d) {
    if (!d) return false;
    const DeclContext* dc = d->getDeclContext();
    while (dc) {
        dc = dc->getRedeclContext();
        const auto* ns = dyn_cast<NamespaceDecl>(dc);
        if (!ns) return false;
        if (ns->isInline()) {
            dc = ns->getParent();
            continue;
        }
        if (ns->getIdentifier() && ns->getName() == "execution") {
            const DeclContext* parent = ns->getParent();
            if (is_std_namespace_ctx(parent)) return true;
            if (const auto* pns = dyn_cast_or_null<NamespaceDecl>(
                    parent ? parent->getRedeclContext() : nullptr)) {
                return pns->getIdentifier() && pns->getName() == "__pstl" &&
                       pns->getParent() &&
                       pns->getParent()->getRedeclContext()->isTranslationUnit();
            }
            return false;
        }
        return false;
    }
    return false;
}

bool is_execution_policy_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType().getCanonicalType();
    const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
    if (!rd || !rd->getIdentifier()) return false;
    if (is_in_std_execution_namespace(rd)) return true;
    const llvm::StringRef name = rd->getName();
    return rd->isInStdNamespace() &&
           (name == "sequenced_policy" || name == "parallel_policy" ||
            name == "parallel_unsequenced_policy" || name == "unsequenced_policy");
}

bool is_std_ranges_subrange_record(const CXXRecordDecl* rd) {
    return rd && rd->getIdentifier() && is_in_std_ranges_namespace(rd) &&
           rd->getName() == "subrange";
}

bool is_std_ranges_subrange_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType().getCanonicalType();
    return is_std_ranges_subrange_record(qt->getAsCXXRecordDecl());
}

bool is_std_ranges_result_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier() || !is_in_std_ranges_namespace(rd)) return false;
    const llvm::StringRef name = rd->getName();
    return name == "in_fun_result" || name == "in_in_result" || name == "in_out_result" ||
           name == "in_in_out_result" || name == "in_out_out_result" ||
           name == "min_max_result" || name == "in_found_result";
}

bool is_std_ranges_result_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType().getCanonicalType();
    return is_std_ranges_result_record(qt->getAsCXXRecordDecl());
}

bool is_non_owning_view_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier()) return false;
    if (record_or_enclosing_has_annotation(rd, "safecpp.view")) return true;
    if (is_std_ranges_subrange_record(rd)) return true;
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

bool is_in_std_or_std_record(const Decl* d) {
    if (!d) return false;
    if (d->isInStdNamespace()) return true;
    const DeclContext* dc = d->getDeclContext();
    while (dc) {
        dc = dc->getRedeclContext();
        if (const auto* rd = dyn_cast<CXXRecordDecl>(dc)) {
            if (rd->isInStdNamespace()) return true;
            dc = rd->getParent();
            continue;
        }
        return is_std_namespace_ctx(dc);
    }
    return false;
}

bool is_std_vector_bool_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->isInStdNamespace() || !rd->getIdentifier() || rd->getName() != "vector") {
        return false;
    }
    const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rd);
    if (!cts) return false;
    const TemplateArgumentList& targs = cts->getTemplateArgs();
    return targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type &&
           targs[0].getAsType().getCanonicalType()->isBooleanType();
}

bool is_non_owning_element_proxy_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier()) return false;
    const llvm::StringRef name = rd->getName();
    if (is_in_std_or_std_record(rd)) {
        if (name == "_Bit_reference" || name == "_Vb_reference") {
            return true;
        }
        if (name == "__bit_reference" || name == "__bit_const_reference") {
            if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
                const TemplateArgumentList& targs = cts->getTemplateArgs();
                if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                    const QualType container_ty =
                        targs[0].getAsType().getNonReferenceType().getCanonicalType();
                    return is_std_vector_bool_record(container_ty->getAsCXXRecordDecl());
                }
            }
            return false;
        }
    }
    if (name == "reference") {
        if (const auto* parent_rd = dyn_cast<CXXRecordDecl>(rd->getDeclContext())) {
            return is_std_vector_bool_record(parent_rd);
        }
    }
    return false;
}

bool is_non_owning_element_proxy_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType().getCanonicalType();
    return is_non_owning_element_proxy_record(qt->getAsCXXRecordDecl());
}

bool is_std_function_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier() || !rd->isInStdNamespace()) return false;
    const llvm::StringRef name = rd->getName();
    return name == "function" || name == "move_only_function" || name == "copyable_function";
}

QualType extract_deref_element_type(QualType qt) {
    if (qt.isNull()) return QualType();
    const QualType canon = qt.getNonReferenceType().getCanonicalType();
    if (const auto* pt = canon->getAs<PointerType>()) {
        if (canon->isFunctionPointerType()) return QualType();
        return pt->getPointeeType().getNonReferenceType().getCanonicalType();
    }
    const CXXRecordDecl* rd = canon->getAsCXXRecordDecl();
    if (!rd || !rd->hasDefinition()) return QualType();
    QualType result;
    auto check_record = [&](const CXXRecordDecl* cur) -> bool {
        for (const CXXMethodDecl* m : cur->methods()) {
            if (m->getOverloadedOperator() == OO_Star && m->getNumParams() == 0) {
                const QualType rt = m->getReturnType();
                if (!rt.isNull()) {
                    result = rt.getNonReferenceType().getCanonicalType();
                    return true;
                }
            }
        }
        return false;
    };
    if (check_record(rd)) return result;
    rd->forallBases([&](const CXXRecordDecl* base) { return !check_record(base); });
    return result;
}

bool is_std_function_expr(const Expr* e, bool is_arrow = false) {
    if (!e) return false;
    QualType ty = is_arrow ? extract_deref_element_type(e->getType())
                           : e->getType().getNonReferenceType().getCanonicalType();
    if (ty.isNull()) return false;
    return is_std_function_record(ty->getAsCXXRecordDecl());
}

bool param_is_by_value_std_function(const FunctionDecl* fn, unsigned param_idx) {
    if (!fn || param_idx >= fn->getNumParams()) return false;
    const ParmVarDecl* param = fn->getParamDecl(param_idx);
    if (!param) return false;
    const QualType pty = param->getType();
    if (pty->isReferenceType()) return false;
    return is_std_function_record(pty.getCanonicalType()->getAsCXXRecordDecl());
}

bool is_std_thread_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier() || !rd->isInStdNamespace()) return false;
    const llvm::StringRef name = rd->getName();
    return name == "thread" || name == "jthread";
}

bool is_std_move_or_forward_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier()) return false;
    if (!callee->isInStdNamespace()) return false;
    const llvm::StringRef name = callee->getName();
    return name == "move" || name == "forward" ||
           name == "move_if_noexcept" || name == "forward_like";
}

bool is_std_as_const_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier()) return false;
    return callee->isInStdNamespace() && callee->getName() == "as_const";
}

bool is_std_identity_ref_call(const CallExpr* call) {
    return is_std_move_or_forward_call(call) || is_std_as_const_call(call);
}

bool is_std_to_address_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier()) return false;
    return callee->isInStdNamespace() && callee->getName() == "to_address";
}

bool is_std_pointer_identity_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier()) return false;
    if (!callee->isInStdNamespace()) return false;
    const llvm::StringRef name = callee->getName();
    if (name == "launder") return true;
    if (name == "to_address") {
        const QualType arg_ty =
            call->getArg(0)->getType().getNonReferenceType().getCanonicalType();
        return !arg_ty.isNull() && arg_ty->isPointerType() && !arg_ty->isFunctionPointerType();
    }
    return false;
}

bool is_rvalue_move_or_forward_call(const CallExpr* call) {
    if (!is_std_move_or_forward_call(call)) return false;
    // Recognize only rvalue-producing calls (xvalues of non-const type, i.e., `T&&`),
    // preserving non-consuming lvalue forwarding (`std::forward<T&>`, `std::forward_like<T&>`,
    // throwing `std::move_if_noexcept`).
    return call->isXValue() && !call->getType().isConstQualified();
}

const Expr* unwrap_glvalue_ref_cast(const Expr* e) {
    const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(e);
    if (!cast || !cast->isGLValue()) return nullptr;
    switch (cast->getCastKind()) {
        case CK_NoOp:
        case CK_DerivedToBase:
        case CK_UncheckedDerivedToBase:
        case CK_BaseToDerived:
            return cast->getSubExpr();
        default:
            return nullptr;
    }
}

const Expr* unwrap_rvalue_ref_cast(const Expr* e) {
    const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(e);
    if (!cast || !cast->isXValue() || cast->getType().isConstQualified()) return nullptr;
    return unwrap_glvalue_ref_cast(cast);
}

const Expr* unwrap_consuming_move_expr(const Expr* e) {
    if (!e) return nullptr;
    if (const auto* call = dyn_cast<CallExpr>(e)) {
        return is_rvalue_move_or_forward_call(call) ? call->getArg(0) : nullptr;
    }
    return unwrap_rvalue_ref_cast(e);
}

bool is_in_gnu_cxx_namespace(const Decl* d) {
    if (!d) return false;
    const DeclContext* dc = d->getDeclContext();
    while (dc) {
        dc = dc->getRedeclContext();
        if (const auto* ns = dyn_cast<NamespaceDecl>(dc)) {
            if (ns->isInline()) {
                dc = ns->getParent();
                continue;
            }
            if (ns->getIdentifier() && ns->getName() == "__gnu_cxx") {
                const DeclContext* parent = ns->getParent();
                return parent && parent->getRedeclContext()->isTranslationUnit();
            }
            return false;
        }
        dc = dc->getParent();
    }
    return false;
}

bool is_known_stdlib_iterator_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier()) return false;
    const llvm::StringRef name = rd->getName();
    if (is_in_gnu_cxx_namespace(rd)) {
        return name == "__normal_iterator";
    }
    if (!is_in_std_or_std_record(rd)) return false;
    return name == "iterator" || name == "const_iterator" || name == "reverse_iterator" ||
           name == "const_reverse_iterator" || name == "local_iterator" ||
           name == "const_local_iterator" || name == "move_iterator" ||
           name == "basic_const_iterator" || name == "counted_iterator" ||
           name == "common_iterator" || name == "back_insert_iterator" ||
           name == "front_insert_iterator" || name == "insert_iterator" ||
           name == "istream_iterator" || name == "ostream_iterator" ||
           name == "istreambuf_iterator" || name == "ostreambuf_iterator" ||
           name == "__normal_iterator" || name == "__wrap_iter" || name == "__bounded_iter" ||
           name == "__segmented_iterator" || name == "_Bit_iterator" ||
           name == "_Bit_const_iterator" || name == "__bit_iterator" ||
           name == "_List_iterator" || name == "_List_const_iterator" ||
           name == "_Fwd_list_iterator" || name == "_Fwd_list_const_iterator" ||
           name == "_Rb_tree_iterator" || name == "_Rb_tree_const_iterator" ||
           name == "_Deque_iterator" || name == "__deque_iterator" ||
           name == "_Node_iterator" || name == "_Node_const_iterator" ||
           name == "_Local_iterator" || name == "_Local_const_iterator" ||
           name == "__hash_map_iterator" || name == "__hash_map_const_iterator" ||
           name == "__hash_iterator" || name == "__hash_const_iterator" ||
           name == "__map_iterator" || name == "__map_const_iterator" ||
           name == "__tree_iterator" || name == "__tree_const_iterator" ||
           name == "__list_iterator" || name == "__list_const_iterator" ||
           name == "__forward_list_iterator" || name == "__forward_list_const_iterator" ||
           name == "_Vector_iterator" || name == "_Vector_const_iterator" ||
           name == "_Vb_iterator" || name == "_Vb_const_iterator" ||
           name == "_String_iterator" || name == "_String_const_iterator";
}

bool collect_iterator_structural_evidence(const CXXRecordDecl* rd,
                                          bool& has_deref,
                                          bool& has_inc,
                                          unsigned depth = 0) {
    if (!rd || depth > 8) return false;
    const CXXRecordDecl* def = rd->getDefinition();
    if (!def) return false;
    auto check_method = [&](const CXXMethodDecl* m) {
        if (!m) return;
        const OverloadedOperatorKind ook = m->getOverloadedOperator();
        const unsigned unary_params = m->isExplicitObjectMemberFunction() ? 1u : 0u;
        if ((ook == OO_Star || ook == OO_Arrow) && m->getNumParams() == unary_params) {
            has_deref = true;
        }
        if (ook == OO_PlusPlus) has_inc = true;
    };
    for (const CXXMethodDecl* m : def->methods()) {
        check_method(m);
    }
    if (has_deref && has_inc) return true;
    for (const Decl* d : def->decls()) {
        if (const auto* td = dyn_cast<TypedefNameDecl>(d)) {
            if (td->getIdentifier()) {
                const llvm::StringRef n = td->getName();
                if (n == "iterator_category" || n == "iterator_concept") return true;
            }
        } else if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(d)) {
            if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(ftd->getTemplatedDecl())) {
                check_method(md);
                if (has_deref && has_inc) return true;
            }
        }
    }
    for (const CXXBaseSpecifier& base : def->bases()) {
        const QualType bty = base.getType().getCanonicalType();
        if (const CXXRecordDecl* base_rd = bty->getAsCXXRecordDecl()) {
            if (collect_iterator_structural_evidence(base_rd, has_deref, has_inc, depth + 1)) {
                return true;
            }
            if (has_deref && has_inc) return true;
        }
    }
    return false;
}

bool is_iterator_like_record(const CXXRecordDecl* rd) {
    if (!rd) return false;
    if (is_known_stdlib_iterator_record(rd)) return true;
    bool has_deref = false;
    bool has_inc = false;
    return collect_iterator_structural_evidence(rd, has_deref, has_inc);
}

bool is_iterator_like_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType().getCanonicalType();
    return is_iterator_like_record(qt->getAsCXXRecordDecl());
}

bool can_hold_container_alias(QualType qt) {
    if (qt.isNull()) return false;
    if (qt->isReferenceType()) return true;
    if (qt->isPointerType() && !qt->isFunctionPointerType()) return true;
    if (is_non_owning_view_type(qt)) return true;
    if (is_non_owning_element_proxy_type(qt)) return true;
    if (is_iterator_like_type(qt)) return true;
    return false;
}

bool is_container_record_type(QualType qt) {
    if (qt.isNull()) return false;
    const QualType canon = qt.getNonReferenceType().getCanonicalType();
    return canon->isRecordType() && !is_non_owning_view_type(canon) &&
           !is_non_owning_element_proxy_type(canon) && !is_iterator_like_type(canon);
}

enum class ContainerFamily : uint8_t {
    Other = 0,
    UnorderedNode = 1,
    OrderedNode = 2,
    FlatAssoc = 3,
    NodeList = 4,
    Deque = 5,
};

bool is_std_inline_owning_wrapper_record_direct(const CXXRecordDecl* rd) {
    if (!rd || !rd->isInStdNamespace() || !rd->getIdentifier()) return false;
    const llvm::StringRef name = rd->getName();
    if (name == "any" || name == "variant") return true;
    if (name == "optional" || name == "expected") {
        // Non-owning reference specializations (`std::optional<T&>`, `std::expected<T&, E>`)
        // do not own or destroy their referent.
        if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
            const TemplateArgumentList& targs = cts->getTemplateArgs();
            if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type &&
                targs[0].getAsType()->isReferenceType()) {
                return false;
            }
        }
        return true;
    }
    return false;
}

bool is_std_inline_owning_wrapper_record(const CXXRecordDecl* rd) {
    if (!rd) return false;
    if (is_std_inline_owning_wrapper_record_direct(rd)) return true;
    if (!rd->hasDefinition()) return false;
    bool found = false;
    rd->forallBases([&](const CXXRecordDecl* base) {
        if (is_std_inline_owning_wrapper_record_direct(base)) {
            found = true;
            return false;
        }
        return true;
    });
    return found;
}

bool is_std_owning_smart_ptr_record_direct(const CXXRecordDecl* rd) {
    if (!rd || !rd->isInStdNamespace() || !rd->getIdentifier()) return false;
    const llvm::StringRef name = rd->getName();
    return name == "unique_ptr" || name == "shared_ptr";
}

bool is_std_owning_smart_ptr_record(const CXXRecordDecl* rd) {
    if (!rd) return false;
    if (is_std_owning_smart_ptr_record_direct(rd)) return true;
    if (!rd->hasDefinition()) return false;
    bool found = false;
    rd->forallBases([&](const CXXRecordDecl* base) {
        if (is_std_owning_smart_ptr_record_direct(base)) {
            found = true;
            return false;
        }
        return true;
    });
    return found;
}

bool is_std_owning_wrapper_record(const CXXRecordDecl* rd) {
    return is_std_inline_owning_wrapper_record(rd) || is_std_owning_smart_ptr_record(rd);
}

bool is_std_named_record_or_base(const CXXRecordDecl* rd, llvm::StringRef target_name) {
    if (!rd) return false;
    if (rd->isInStdNamespace() && rd->getIdentifier() && rd->getName() == target_name) {
        return true;
    }
    if (!rd->hasDefinition()) return false;
    bool found = false;
    rd->forallBases([&](const CXXRecordDecl* base) {
        if (base->isInStdNamespace() && base->getIdentifier() && base->getName() == target_name) {
            found = true;
            return false;
        }
        return true;
    });
    return found;
}

bool is_std_unique_ptr_record(const CXXRecordDecl* rd) {
    return is_std_named_record_or_base(rd, "unique_ptr");
}

bool is_std_shared_ptr_record(const CXXRecordDecl* rd) {
    return is_std_named_record_or_base(rd, "shared_ptr");
}

bool is_std_weak_ptr_record(const CXXRecordDecl* rd) {
    return is_std_named_record_or_base(rd, "weak_ptr");
}

bool is_std_shared_ptr_cast_call(const CallExpr* call, bool* is_dynamic_out = nullptr) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier() || !callee->isInStdNamespace()) return false;
    const llvm::StringRef name = callee->getName();
    const bool is_dynamic = (name == "dynamic_pointer_cast");
    if (!is_dynamic && name != "static_pointer_cast" && name != "const_pointer_cast" &&
        name != "reinterpret_pointer_cast") {
        return false;
    }
    const QualType ret_ty = call->getType().getNonReferenceType().getCanonicalType();
    const QualType arg_ty = call->getArg(0)->getType().getNonReferenceType().getCanonicalType();
    if (ret_ty.isNull() || arg_ty.isNull()) return false;
    if (!is_std_shared_ptr_record(ret_ty->getAsCXXRecordDecl()) ||
        !is_std_shared_ptr_record(arg_ty->getAsCXXRecordDecl())) {
        return false;
    }
    if (is_dynamic_out) *is_dynamic_out = is_dynamic;
    return true;
}

bool is_std_make_shared_call(const CallExpr* call) {
    if (!call) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier() || !callee->isInStdNamespace()) return false;
    const llvm::StringRef name = callee->getName();
    return name == "make_shared" || name == "allocate_shared" ||
           name == "make_shared_for_overwrite" || name == "allocate_shared_for_overwrite";
}

bool is_std_variant_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType().getCanonicalType();
    return is_std_named_record_or_base(qt->getAsCXXRecordDecl(), "variant");
}

bool is_std_any_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType().getCanonicalType();
    return is_std_named_record_or_base(qt->getAsCXXRecordDecl(), "any");
}

ContainerFamily classify_container_family(const CXXRecordDecl* parent) {
    if (!parent || !parent->getIdentifier()) return ContainerFamily::Other;
    const llvm::StringRef name = parent->getName();
    if (parent->isInStdNamespace()) {
        if (name == "unordered_map" || name == "unordered_multimap" ||
            name == "unordered_set" || name == "unordered_multiset") {
            return ContainerFamily::UnorderedNode;
        }
        if (name == "map" || name == "multimap" || name == "set" || name == "multiset") {
            return ContainerFamily::OrderedNode;
        }
        if (name == "flat_map" || name == "flat_set" ||
            name == "flat_multimap" || name == "flat_multiset") {
            return ContainerFamily::FlatAssoc;
        }
        if (name == "list" || name == "forward_list") {
            return ContainerFamily::NodeList;
        }
        if (name == "deque") {
            return ContainerFamily::Deque;
        }
    } else {
        if (name == "node_hash_map" || name == "node_hash_set" ||
            name == "unordered_node_map" || name == "unordered_node_set") {
            return ContainerFamily::UnorderedNode;
        }
        if (name == "flat_map" || name == "flat_set" || name == "flat_multimap" ||
            name == "flat_multiset" || name == "flat_hash_map" || name == "flat_hash_set" ||
            name == "unordered_flat_map" || name == "unordered_flat_set" ||
            name == "DenseMap" || name == "DenseSet") {
            return ContainerFamily::FlatAssoc;
        }
    }
    return ContainerFamily::Other;
}

bool is_assoc_inserting_or_rehashing_method_name(llvm::StringRef name) {
    return name == "insert" || name == "insert_range" || name == "emplace" ||
           name == "emplace_hint" || name == "try_emplace" || name == "insert_or_assign" ||
           name == "rehash" || name == "reserve" || name == "merge";
}

bool is_assoc_destructive_method_name(llvm::StringRef name) {
    return name == "clear" || name == "erase" || name == "extract" || name == "swap";
}

bool is_list_destructive_method_name(llvm::StringRef name) {
    return name == "clear" || name == "erase" || name == "erase_after" ||
           name == "pop_back" || name == "pop_front" || name == "remove" ||
           name == "remove_if" || name == "unique" || name == "resize" ||
           name == "assign" || name == "assign_range" || name == "swap";
}

bool is_general_container_mutating_method_name(llvm::StringRef name) {
    return name == "push" || name == "push_range" || name == "pop" ||
           name == "push_back" || name == "emplace_back" || name == "pop_back" ||
           name == "push_front" || name == "emplace_front" || name == "pop_front" ||
           name == "append_range" || name == "prepend_range" || name == "insert_range" ||
           name == "assign_range" || name == "insert" || name == "emplace" ||
           name == "emplace_hint" || name == "try_emplace" || name == "insert_or_assign" ||
           name == "erase" || name == "erase_after" || name == "extract" || name == "remove" ||
           name == "remove_if" || name == "unique" || name == "clear" || name == "resize" ||
           name == "resize_and_overwrite" || name == "reserve" || name == "shrink_to_fit" ||
           name == "append" || name == "assign" || name == "replace" ||
           name == "replace_with_range" || name == "rehash" || name == "merge" ||
           name == "swap";
}

std::optional<ContainerFamily> underlying_adapter_container_family(const CXXRecordDecl* parent) {
    if (!parent || !parent->isInStdNamespace() || !parent->getIdentifier()) {
        return std::nullopt;
    }
    const llvm::StringRef name = parent->getName();
    if (name != "queue" && name != "stack") return std::nullopt;
    if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(parent)) {
        const TemplateArgumentList& targs = cts->getTemplateArgs();
        if (targs.size() >= 2 && targs[1].getKind() == TemplateArgument::Type) {
            const QualType cty =
                targs[1].getAsType().getNonReferenceType().getCanonicalType();
            return classify_container_family(cty->getAsCXXRecordDecl());
        }
    }
    // Standard default underlying container for std::queue and std::stack is std::deque.
    return ContainerFamily::Deque;
}

// For `std::array<T, N>::fill`, returns the inline array nesting depth (number of
// subscript steps from the `std::array` to its innermost non-array element type `E`)
// when `E` is a container/record type whose storage may be destroyed by assignment.
// Returns 0 for non-`std::array::fill` calls or when `E` cannot own sub-container
// storage (e.g. `std::array<int, N>`, `std::array<std::array<int, M>, N>`, or
// `std::array<std::string_view, N>`).
unsigned std_array_fill_descendant_depth(const CXXMethodDecl* md) {
    if (!md || md->isConst() || !md->getIdentifier() || md->getName() != "fill") return 0;
    const CXXRecordDecl* cur_rd = md->getParent();
    unsigned depth = 0;
    QualType elem_ty;
    while (cur_rd && cur_rd->isInStdNamespace() && cur_rd->getIdentifier() &&
           cur_rd->getName() == "array") {
        const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(cur_rd);
        if (!cts) return 0;
        const TemplateArgumentList& targs = cts->getTemplateArgs();
        if (targs.size() < 1 || targs[0].getKind() != TemplateArgument::Type) return 0;
        elem_ty = targs[0].getAsType().getNonReferenceType().getCanonicalType();
        ++depth;
        while (const auto* cat = dyn_cast<ConstantArrayType>(elem_ty.getTypePtr())) {
            elem_ty = cat->getElementType().getNonReferenceType().getCanonicalType();
            ++depth;
        }
        cur_rd = elem_ty->getAsCXXRecordDecl();
    }
    if (depth == 0 || !is_container_record_type(elem_ty)) return 0;
    return depth;
}

InvalidationKind container_invalidation_kind(const CXXMethodDecl* md,
                                             const CXXRecordDecl* recv_rd = nullptr) {
    if (!md) return InvalidationKind::None;
    if (decl_has_annotation_any_redecl(md, "safecpp.invalidates")) {
        return InvalidationKind::All;
    }
    if (md->isConst()) return InvalidationKind::None;

    const OverloadedOperatorKind ook = md->getOverloadedOperator();
    if (ook == OO_Equal || ook == OO_PlusEqual) return InvalidationKind::All;

    const CXXRecordDecl* owner_rd = recv_rd ? recv_rd : md->getParent();
    const ContainerFamily family = classify_container_family(md->getParent());
    if (ook == OO_Subscript) {
        if (family == ContainerFamily::UnorderedNode) return InvalidationKind::IteratorsOnly;
        if (family == ContainerFamily::FlatAssoc) return InvalidationKind::All;
        return InvalidationKind::None;
    }

    if (!md->getIdentifier()) return InvalidationKind::None;
    if (std_array_fill_descendant_depth(md) > 0) {
        return InvalidationKind::DescendantsOnly;
    }
    const llvm::StringRef name = md->getName();

    if (name == "reset" && is_std_owning_wrapper_record(owner_rd)) {
        return InvalidationKind::All;
    }

    if (const std::optional<ContainerFamily> adapter_family =
            underlying_adapter_container_family(md->getParent())) {
        if (name == "pop" || name == "swap") return InvalidationKind::All;
        if (name == "push" || name == "emplace" || name == "push_range") {
            if (*adapter_family == ContainerFamily::Deque) {
                return InvalidationKind::IteratorsOnly;
            }
            if (*adapter_family == ContainerFamily::NodeList) {
                return InvalidationKind::None;
            }
            return InvalidationKind::All;
        }
        return is_general_container_mutating_method_name(name) ? InvalidationKind::All
                                                               : InvalidationKind::None;
    }

    switch (family) {
        case ContainerFamily::UnorderedNode:
            if (is_assoc_destructive_method_name(name)) return InvalidationKind::All;
            if (is_assoc_inserting_or_rehashing_method_name(name)) {
                return InvalidationKind::IteratorsOnly;
            }
            return InvalidationKind::None;

        case ContainerFamily::OrderedNode:
            if (is_assoc_destructive_method_name(name)) return InvalidationKind::All;
            return InvalidationKind::None;

        case ContainerFamily::FlatAssoc:
            if (is_assoc_destructive_method_name(name) ||
                is_assoc_inserting_or_rehashing_method_name(name) || name == "replace" ||
                name == "shrink_to_fit" || name == "shrink_and_clear") {
                return InvalidationKind::All;
            }
            return InvalidationKind::None;

        case ContainerFamily::NodeList:
            if (is_list_destructive_method_name(name)) return InvalidationKind::All;
            return InvalidationKind::None;

        case ContainerFamily::Deque:
            if (name == "push_back" || name == "emplace_back" || name == "push_front" ||
                name == "emplace_front" || name == "append_range" || name == "prepend_range") {
                return InvalidationKind::IteratorsOnly;
            }
            return is_general_container_mutating_method_name(name) ? InvalidationKind::All
                                                                   : InvalidationKind::None;

        case ContainerFamily::Other:
            return is_general_container_mutating_method_name(name) ? InvalidationKind::All
                                                                   : InvalidationKind::None;
    }
    return InvalidationKind::None;
}

InvalidationKind merge_source_invalidation_kind(const CXXMethodDecl* md, const Expr* arg) {
    if (!md || md->isConst() || !arg) return InvalidationKind::None;
    const ContainerFamily parent_family = classify_container_family(md->getParent());
    if (parent_family == ContainerFamily::Other) return InvalidationKind::None;
    const QualType arg_ty = arg->getType().getNonReferenceType().getCanonicalType();
    const ContainerFamily arg_family = classify_container_family(arg_ty->getAsCXXRecordDecl());
    if (arg_family == ContainerFamily::UnorderedNode ||
        arg_family == ContainerFamily::OrderedNode ||
        arg_family == ContainerFamily::NodeList) {
        return InvalidationKind::IteratorsOnly;
    }
    if (arg_family == ContainerFamily::FlatAssoc) {
        return InvalidationKind::All;
    }
    return InvalidationKind::None;
}

InvalidationKind splice_source_invalidation_kind(const CXXMethodDecl* md, const Expr* arg) {
    if (!md || md->isConst() || !arg) return InvalidationKind::None;
    const ContainerFamily parent_family = classify_container_family(md->getParent());
    if (parent_family != ContainerFamily::NodeList) return InvalidationKind::None;
    const QualType arg_ty = arg->getType().getNonReferenceType().getCanonicalType();
    const ContainerFamily arg_family = classify_container_family(arg_ty->getAsCXXRecordDecl());
    if (arg_family == ContainerFamily::NodeList) {
        return InvalidationKind::IteratorsOnly;
    }
    return InvalidationKind::None;
}

bool is_possible_iterator_type(QualType qt) {
    if (qt.isNull()) return false;
    if (qt->isReferenceType()) return false;
    const QualType canon = qt.getCanonicalType();
    if (canon->isPointerType() && !canon->isFunctionPointerType()) return true;
    if (const CXXRecordDecl* rd = canon->getAsCXXRecordDecl()) {
        if (rd->isInStdNamespace() && rd->getIdentifier()) {
            const llvm::StringRef name = rd->getName();
            if (name == "pair" || name == "tuple" || name == "tuple_pair") return false;
        }
        if (is_in_std_ranges_namespace(rd) && rd->getIdentifier()) {
            const llvm::StringRef name = rd->getName();
            if (name == "dangling" || name == "subrange" || is_std_ranges_result_record(rd)) {
                return false;
            }
        }
        return true;
    }
    return false;
}

bool is_iterator_returning_method(const CXXMethodDecl* md) {
    if (!md || !md->getIdentifier()) return false;
    if (!is_possible_iterator_type(md->getReturnType())) return false;
    const llvm::StringRef name = md->getName();
    return name == "begin" || name == "cbegin" || name == "end" || name == "cend" ||
           name == "rbegin" || name == "crbegin" || name == "rend" || name == "crend" ||
           name == "before_begin" || name == "cbefore_begin" ||
           name == "insert" || name == "insert_after" || name == "insert_range" ||
           name == "insert_range_after" || name == "emplace" || name == "emplace_after" ||
           name == "emplace_hint" || name == "try_emplace" || name == "insert_or_assign" ||
           name == "erase" || name == "erase_after" || name == "find" ||
           name == "lower_bound" || name == "upper_bound";
}

bool is_iterator_adapter_base_method(const CXXMethodDecl* md) {
    if (!md || !md->getIdentifier() || md->getName() != "base") return false;
    const unsigned expected_params = md->isExplicitObjectMemberFunction() ? 1u : 0u;
    if (md->getNumParams() != expected_params) return false;
    if (!is_iterator_like_record(md->getParent())) return false;
    return is_possible_iterator_type(md->getReturnType().getNonReferenceType());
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
    if (name == "front" || name == "back" || name == "top" || name == "at" ||
        name == "emplace_back" || name == "emplace_front" || name == "emplace") {
        if (ret.isNull()) return false;
        if (ret->isReferenceType() || is_non_owning_view_type(ret) ||
            is_non_owning_element_proxy_type(ret)) {
            return true;
        }
        const QualType canon = ret.getCanonicalType();
        return canon->isPointerType() && !canon->isFunctionPointerType();
    }
    if (name == "substr" || name == "subspan" || name == "first" || name == "last") {
        return is_non_owning_view_type(ret);
    }
    return false;
}

bool is_resetting_method_name(llvm::StringRef name) {
    return name == "clear" || name == "reset" || name == "assign" || name == "assign_range" ||
           name == "emplace";
}

bool is_iter_swap_arg_type(QualType qt) {
    if (qt.isNull()) return false;
    const QualType canon = qt.getNonReferenceType().getCanonicalType();
    if (canon->isPointerType() && !canon->isFunctionPointerType()) return true;
    return is_iterator_like_type(canon);
}

bool is_free_iter_swap_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 2) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier() || callee->getName() != "iter_swap") return false;
    if (callee->isInStdNamespace() || is_in_std_ranges_namespace(callee)) return true;
    return is_iter_swap_arg_type(call->getArg(0)->getType()) &&
           is_iter_swap_arg_type(call->getArg(1)->getType());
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

const CXXRecordDecl* unwrapped_receiver_record(const Expr* obj, bool is_arrow = false) {
    if (!obj) return nullptr;
    const Expr* stripped = strip_place_casts(obj);
    if (!stripped) return nullptr;
    QualType ty = stripped->getType().getNonReferenceType().getCanonicalType();
    if (is_arrow && !ty.isNull() && ty->isPointerType()) {
        ty = ty->getPointeeType().getNonReferenceType().getCanonicalType();
    }
    return ty.isNull() ? nullptr : ty->getAsCXXRecordDecl();
}

bool is_std_variant_get_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->isInStdNamespace() || !callee->getIdentifier() ||
        callee->getName() != "get" || !callee->getReturnType()->isReferenceType()) {
        return false;
    }
    const Expr* arg0 = strip_place_casts(call->getArg(0));
    return arg0 && is_std_variant_type(arg0->getType());
}

bool is_std_variant_get_if_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->isInStdNamespace() || !callee->getIdentifier() ||
        callee->getName() != "get_if") {
        return false;
    }
    const QualType ret_ty = call->getType().getNonReferenceType().getCanonicalType();
    if (ret_ty.isNull() || !ret_ty->isPointerType() || ret_ty->isFunctionPointerType()) {
        return false;
    }
    const Expr* arg0 = strip_place_casts(call->getArg(0));
    if (!arg0) return false;
    const QualType arg_ty = arg0->getType().getNonReferenceType().getCanonicalType();
    return !arg_ty.isNull() && arg_ty->isPointerType() &&
           is_std_variant_type(arg_ty->getPointeeType());
}

bool is_std_any_cast_ref_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->isInStdNamespace() || !callee->getIdentifier() ||
        callee->getName() != "any_cast" || !callee->getReturnType()->isReferenceType()) {
        return false;
    }
    const Expr* arg0 = strip_place_casts(call->getArg(0));
    return arg0 && is_std_any_type(arg0->getType());
}

bool is_std_any_cast_ptr_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->isInStdNamespace() || !callee->getIdentifier() ||
        callee->getName() != "any_cast") {
        return false;
    }
    const QualType ret_ty = call->getType().getNonReferenceType().getCanonicalType();
    if (ret_ty.isNull() || !ret_ty->isPointerType() || ret_ty->isFunctionPointerType()) {
        return false;
    }
    const Expr* arg0 = strip_place_casts(call->getArg(0));
    if (!arg0) return false;
    const QualType arg_ty = arg0->getType().getNonReferenceType().getCanonicalType();
    return !arg_ty.isNull() && arg_ty->isPointerType() &&
           is_std_any_type(arg_ty->getPointeeType());
}

struct StdAlgorithmCall {
    llvm::StringRef name;
    bool is_ranges = false;
    unsigned first_arg = 0;
    unsigned num_args = 0;
};

std::optional<StdAlgorithmCall> decode_std_algorithm_call(const CallExpr* call) {
    if (!call || isa<CXXMemberCallExpr>(call)) return std::nullopt;

    if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(call)) {
        if (ocall->getOperator() != OO_Call || ocall->getNumArgs() < 1) {
            return std::nullopt;
        }
        const Expr* callee_obj = strip_place_casts(ocall->getArg(0));
        const auto* dre = dyn_cast_or_null<DeclRefExpr>(callee_obj);
        if (!dre) return std::nullopt;
        const ValueDecl* vd = dre->getDecl();
        if (!vd || !vd->getIdentifier() || !is_in_std_ranges_namespace(vd)) {
            return std::nullopt;
        }
        StdAlgorithmCall info;
        info.name = vd->getName();
        info.is_ranges = true;
        info.first_arg = 1;
        info.num_args = ocall->getNumArgs() - 1;
        return info;
    }

    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier()) return std::nullopt;

    const bool in_ranges = is_in_std_ranges_namespace(callee);
    const bool in_std = !in_ranges && callee->isInStdNamespace();
    if (!in_std && !in_ranges) return std::nullopt;

    StdAlgorithmCall info;
    info.name = callee->getName();
    info.is_ranges = in_ranges;
    info.first_arg = 0;
    info.num_args = call->getNumArgs();

    if (in_std && info.num_args >= 1 && is_execution_policy_type(call->getArg(0)->getType())) {
        info.first_arg = 1;
        info.num_args -= 1;
    }
    return info;
}

bool is_std_ranges_iter_move_cpo_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier()) return false;
    const llvm::StringRef name = rd->getName();
    const DeclContext* dc = rd->getDeclContext();
    bool saw_iter_move_ns = false;
    bool in_std_ranges = false;
    while (dc) {
        dc = dc->getRedeclContext();
        const auto* ns = dyn_cast<NamespaceDecl>(dc);
        if (!ns) return false;
        if (!ns->isInline() && ns->getIdentifier()) {
            const llvm::StringRef ns_name = ns->getName();
            if (ns_name == "ranges") {
                in_std_ranges = is_std_namespace_ctx(ns->getParent());
                break;
            }
            if (ns_name == "__iter_move" || ns_name == "_Iter_move" || ns_name == "__imove") {
                saw_iter_move_ns = true;
            }
        }
        dc = ns->getParent();
    }
    if (!in_std_ranges) return false;
    if (name == "_IMove" || name == "_IterMove" || name == "__iter_move_fn") return true;
    if (saw_iter_move_ns && (name == "__fn" || name == "_Cpo")) return true;
    return false;
}

// If `call` invokes `std::ranges::iter_move` (direct CPO call, copied CPO variable,
// explicit `.operator()` call, or ADL/qualified free function `iter_move`), returns
// its single iterator/pointer argument expression; otherwise returns nullptr.
const Expr* extract_iter_move_arg(const CallExpr* call) {
    if (!call) return nullptr;
    if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(call)) {
        if (ocall->getOperator() != OO_Call || ocall->getNumArgs() != 2) return nullptr;
        if (const std::optional<StdAlgorithmCall> alg = decode_std_algorithm_call(ocall)) {
            if (alg->is_ranges && alg->name == "iter_move" && alg->num_args == 1) {
                return ocall->getArg(alg->first_arg);
            }
        }
        if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(ocall->getDirectCallee())) {
            if (is_std_ranges_iter_move_cpo_record(md->getParent())) {
                return ocall->getArg(1);
            }
        }
        return nullptr;
    }
    if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
        if (mcall->getNumArgs() != 1) return nullptr;
        const CXXMethodDecl* md = mcall->getMethodDecl();
        if (md && md->getOverloadedOperator() == OO_Call &&
            is_std_ranges_iter_move_cpo_record(md->getParent())) {
            return mcall->getArg(0);
        }
        return nullptr;
    }
    if (call->getNumArgs() != 1) return nullptr;
    const FunctionDecl* callee = call->getDirectCallee();
    if (!callee || !callee->getIdentifier() || callee->getName() != "iter_move") return nullptr;
    if (callee->isInStdNamespace() || is_in_std_ranges_namespace(callee) ||
        is_iter_swap_arg_type(call->getArg(0)->getType())) {
        return call->getArg(0);
    }
    return nullptr;
}

const Expr* extract_rvalue_iter_move_arg(const CallExpr* call) {
    const Expr* arg = extract_iter_move_arg(call);
    if (!arg) return nullptr;
    if (!call->isXValue() || call->getType().isConstQualified()) return nullptr;
    return arg;
}

bool is_ranges_range_arg(const Expr* arg) {
    if (!arg) return false;
    const Expr* stripped = strip_place_casts(arg);
    if (!stripped) return false;
    const QualType ty = stripped->getType().getNonReferenceType().getCanonicalType();
    if (ty.isNull()) return false;
    if (ty->isArrayType()) return true;
    if (ty->isPointerType() || is_iterator_like_type(ty)) return false;
    return is_non_owning_view_type(ty) || is_container_record_type(ty);
}

bool is_std_first_range_iter_algo_name(llvm::StringRef name, bool is_ranges) {
    if (name == "find" || name == "find_if" || name == "find_if_not" || name == "find_end" ||
        name == "find_first_of" || name == "adjacent_find" || name == "search" ||
        name == "search_n" || name == "lower_bound" || name == "upper_bound" ||
        name == "min_element" || name == "max_element" || name == "partition_point" ||
        name == "is_sorted_until" || name == "is_heap_until" || name == "remove" ||
        name == "remove_if" || name == "unique" || name == "partition" ||
        name == "stable_partition" || name == "rotate" || name == "fill_n" ||
        name == "generate_n" || name == "for_each_n" || name == "shift_left" ||
        name == "shift_right") {
        return true;
    }
    if (is_ranges && (name == "equal_range" || name == "find_last" || name == "find_last_if" ||
                      name == "find_last_if_not")) {
        return true;
    }
    return false;
}

bool is_std_in_out_copy_algo_name(llvm::StringRef name) {
    return name == "copy" || name == "copy_if" || name == "copy_n" || name == "copy_backward" ||
           name == "move_backward" || name == "replace_copy" || name == "replace_copy_if" ||
           name == "remove_copy" || name == "remove_copy_if" || name == "unique_copy" ||
           name == "reverse_copy" || name == "partial_sort_copy" ||
           name == "uninitialized_copy" || name == "uninitialized_copy_n" ||
           name == "uninitialized_move" || name == "uninitialized_move_n";
}

bool is_std_iter_n_copy_algo_name(llvm::StringRef name) {
    return name == "copy_n" || name == "uninitialized_copy_n" || name == "uninitialized_move_n";
}

bool is_std_two_range_out_algo_name(llvm::StringRef name) {
    return name == "merge" || name == "set_union" || name == "set_intersection" ||
           name == "set_difference" || name == "set_symmetric_difference";
}

// If `call` is a standard iterator adapter factory (e.g. `std::make_reverse_iterator(it)`,
// `std::make_move_iterator(it)`, `std::make_const_iterator(it)`, `std::make_const_sentinel(s)`,
// `std::make_counted_iterator(it, n)`, `std::inserter(c, it)`), returns the raw argument index
// of the wrapped iterator argument.
// Intentionally excludes `std::back_inserter(c)` and `std::front_inserter(c)` because
// `back_insert_iterator`/`front_insert_iterator` hold only a pointer to `c` and are NOT
// invalidated by container mutations like `push_back`/`push_front`/`clear`.
std::optional<unsigned> std_iterator_adapter_source_arg(const CallExpr* call,
                                                        const StdAlgorithmCall& alg) {
    if (!call || alg.num_args == 0) return std::nullopt;
    const llvm::StringRef name = alg.name;
    if (name == "make_reverse_iterator" || name == "make_move_iterator" ||
        name == "make_const_iterator" || name == "make_const_sentinel") {
        if (alg.num_args == 1) return alg.first_arg;
        return std::nullopt;
    }
    if (name == "make_counted_iterator") {
        if (alg.num_args == 2) return alg.first_arg;
        return std::nullopt;
    }
    if (name == "inserter") {
        if (alg.num_args == 2) return alg.first_arg + 1;
        return std::nullopt;
    }
    return std::nullopt;
}

bool is_std_insert_iterator_ctor(const CXXConstructExpr* ctor) {
    if (!ctor || ctor->getNumArgs() < 2) return false;
    const CXXConstructorDecl* cd = ctor->getConstructor();
    const CXXRecordDecl* parent = cd ? cd->getParent() : nullptr;
    return parent && parent->isInStdNamespace() && parent->getIdentifier() &&
           parent->getName() == "insert_iterator";
}

unsigned ctor_alias_source_arg_index(const CXXConstructExpr* ctor) {
    return is_std_insert_iterator_ctor(ctor) ? 1u : 0u;
}

// Returns the raw argument index in `call` whose container origin flows into the single
// iterator (or `std::ranges::subrange`) returned by a standard algorithm call.
std::optional<unsigned> std_algorithm_single_iter_source_arg(const CallExpr* call,
                                                             const StdAlgorithmCall& alg) {
    if (!call || alg.num_args == 0) return std::nullopt;
    const QualType ret_ty = call->getType();
    const bool ret_is_iter = is_possible_iterator_type(ret_ty);
    const bool ret_is_subrange = alg.is_ranges && is_std_ranges_subrange_type(ret_ty);
    if (!ret_is_iter && !ret_is_subrange) return std::nullopt;

    const llvm::StringRef name = alg.name;
    if (is_std_first_range_iter_algo_name(name, alg.is_ranges)) {
        const unsigned min_args = alg.is_ranges ? 1u : (name == "remove" ? 3u : 2u);
        if (alg.num_args >= min_args) {
            return alg.first_arg;
        }
        return std::nullopt;
    }

    if (is_std_in_out_copy_algo_name(name) || name == "move" || name == "swap_ranges") {
        if (!alg.is_ranges) {
            if (alg.num_args >= 3) return alg.first_arg + 2;
            return std::nullopt;
        }
        if (is_std_iter_n_copy_algo_name(name)) {
            if (alg.num_args >= 3) return alg.first_arg + 2;
            return std::nullopt;
        }
        if (alg.num_args >= 2 && is_ranges_range_arg(call->getArg(alg.first_arg))) {
            return alg.first_arg + 1;
        }
        if (alg.num_args >= 3) return alg.first_arg + 2;
        return std::nullopt;
    }

    if (name == "rotate_copy") {
        if (!alg.is_ranges) {
            if (alg.num_args >= 4) return alg.first_arg + 3;
            return std::nullopt;
        }
        if (alg.num_args >= 3 && is_ranges_range_arg(call->getArg(alg.first_arg))) {
            return alg.first_arg + 2;
        }
        if (alg.num_args >= 4) return alg.first_arg + 3;
        return std::nullopt;
    }

    if (name == "transform") {
        if (!alg.is_ranges) {
            if (alg.num_args == 4) return alg.first_arg + 2;
            if (alg.num_args == 5) return alg.first_arg + 3;
            return std::nullopt;
        }
        if (alg.num_args >= 3 && is_ranges_range_arg(call->getArg(alg.first_arg))) {
            if (alg.num_args >= 4 && is_ranges_range_arg(call->getArg(alg.first_arg + 1))) {
                return alg.first_arg + 2;
            }
            return alg.first_arg + 1;
        }
        if (alg.num_args >= 6) return alg.first_arg + 4;
        if (alg.num_args >= 4) return alg.first_arg + 2;
        return std::nullopt;
    }

    if (is_std_two_range_out_algo_name(name)) {
        if (!alg.is_ranges) {
            if (alg.num_args >= 5) return alg.first_arg + 4;
            return std::nullopt;
        }
        if (alg.num_args >= 3 && is_ranges_range_arg(call->getArg(alg.first_arg))) {
            return alg.first_arg + 2;
        }
        if (alg.num_args >= 5) return alg.first_arg + 4;
        return std::nullopt;
    }

    return std::nullopt;
}

bool is_nothrow_call_expr(const CallExpr* call) {
    if (!call) return false;
    if (const FunctionDecl* callee = call->getDirectCallee()) {
        const unsigned bid = callee->getBuiltinID();
        if (bid == Builtin::BI__builtin_trap || bid == Builtin::BI__builtin_unreachable) {
            return true;
        }
        if (const auto* fpt = callee->getType()->getAs<FunctionProtoType>()) {
            return fpt->isNothrow();
        }
        return false;
    }
    if (const Expr* ce = call->getCallee()) {
        QualType qt = ce->getType();
        if (const auto* pt = qt->getAs<PointerType>()) qt = pt->getPointeeType();
        if (const auto* fpt = qt->getAs<FunctionProtoType>()) {
            return fpt->isNothrow();
        }
        if (const auto* bo = dyn_cast_or_null<BinaryOperator>(strip_transparent(ce))) {
            if (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI) {
                if (const auto* mpt = bo->getRHS()->getType()->getAs<MemberPointerType>()) {
                    if (const auto* fpt = mpt->getPointeeType()->getAs<FunctionProtoType>()) {
                        return fpt->isNothrow();
                    }
                }
            }
        }
    }
    return false;
}

bool is_nothrow_ctor_expr(const CXXConstructExpr* ctor) {
    if (!ctor) return false;
    const CXXConstructorDecl* cd = ctor->getConstructor();
    if (!cd) return false;
    if (const auto* fpt = cd->getType()->getAs<FunctionProtoType>()) {
        return fpt->isNothrow();
    }
    return false;
}

// Clang's CFGBuilder checks isNothrow() via CallExpr::getCallee()->getType(), which is
// BoundMember for CXXMemberCallExpr and therefore adds an EH edge even for `noexcept`
// member calls. Filter those spurious EH edges into try-dispatch blocks.
bool is_spurious_nothrow_eh_edge(const CFGBlock* b, const CFGBlock* s) {
    if (!b || !s) return false;
    if (!isa_and_nonnull<CXXTryStmt>(s->getTerminatorStmt())) return false;
    if (isa_and_nonnull<CXXTryStmt>(b->getTerminatorStmt())) return false;
    const Stmt* last_stmt = nullptr;
    for (auto it = b->rbegin(), end = b->rend(); it != end; ++it) {
        if (const auto cfg_stmt = it->getAs<CFGStmt>()) {
            last_stmt = cfg_stmt->getStmt();
            break;
        }
    }
    if (!last_stmt) return false;
    const auto* expr = dyn_cast<Expr>(last_stmt);
    if (!expr) return false;
    const auto* call = dyn_cast_or_null<CallExpr>(strip_transparent(expr));
    return call && is_nothrow_call_expr(call);
}

using ContainerKeyList = llvm::SmallVector<ContainerKey, 2>;

inline bool add_unique_container_key(ContainerKeyList& out, const ContainerKey& ck) {
    for (const ContainerKey& existing : out) {
        if (existing == ck) return false;
    }
    out.push_back(ck);
    return true;
}

inline bool add_unique_var(llvm::SmallVectorImpl<const VarDecl*>& out, const VarDecl* vd) {
    for (const VarDecl* existing : out) {
        if (existing == vd) return false;
    }
    out.push_back(vd);
    return true;
}

inline bool add_unique_value(llvm::SmallVectorImpl<const ValueDecl*>& out, const ValueDecl* vd) {
    for (const ValueDecl* existing : out) {
        if (existing == vd) return false;
    }
    out.push_back(vd);
    return true;
}

inline bool is_exact_single_container_key(const ContainerKeyList& cks) {
    if (cks.size() != 1) return false;
    for (const ContainerStep& step : cks[0].steps) {
        if (step.kind == ContainerStep::Kind::WildcardElem) return false;
    }
    return true;
}

inline bool is_same_single_exact_container(const ContainerKeyList& a, const ContainerKeyList& b) {
    return is_exact_single_container_key(a) && is_exact_single_container_key(b) && a[0] == b[0];
}

struct AliasInfo {
    ContainerKeyList origins;
    bool invalidated = false;
    bool is_iterator = false;

    bool add_origin(const ContainerKey& ck) {
        return add_unique_container_key(origins, ck);
    }

    bool depends_on(const ContainerKey& mutated,
                    InvalidationKind kind = InvalidationKind::All,
                    unsigned min_descendant_depth = 1) const {
        if (kind == InvalidationKind::None) return false;
        if (kind == InvalidationKind::IteratorsOnly) {
            if (!is_iterator) return false;
            for (const ContainerKey& existing : origins) {
                if (mutated.may_match_exact(existing)) return true;
            }
            return false;
        }
        if (kind == InvalidationKind::DescendantsOnly) {
            for (const ContainerKey& existing : origins) {
                if (existing.steps.size() >= mutated.steps.size() + min_descendant_depth &&
                    mutated.is_prefix_of(existing)) {
                    return true;
                }
            }
            return false;
        }
        for (const ContainerKey& existing : origins) {
            if (mutated.is_prefix_of(existing)) return true;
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
        if (other.is_iterator && !is_iterator) {
            is_iterator = true;
            changed = true;
        }
        return changed;
    }
};

struct ExchangeAliasState {
    AliasInfo info;
    // True iff `arg 0` of `std::exchange(arg0, new_val)` was already invalidated before the
    // call evaluated `arg 0` (so `arg 0`'s own evaluation already emitted an InvalidatedAlias
    // diagnostic and direct dereference `*std::exchange(arg0, ...)` should not double-warn).
    bool arg0_already_warned = false;

    bool join_from(const ExchangeAliasState& other) {
        bool changed = info.join_from(other.info);
        if (arg0_already_warned && !other.arg0_already_warned) {
            arg0_already_warned = false;
            changed = true;
        }
        return changed;
    }
};

struct TrackedKeySet {
    ContainerKeyList keys;
    // True if on at least one CFG path or ternary arm this alias may refer to an
    // untracked/unknown object (or nullptr), so writes/resets cannot strongly update a single var.
    bool may_be_unknown = false;

    bool join_from(const TrackedKeySet& other) {
        bool changed = false;
        for (const ContainerKey& ck : other.keys) {
            if (add_unique_container_key(keys, ck)) changed = true;
        }
        if (other.may_be_unknown && !may_be_unknown) {
            may_be_unknown = true;
            changed = true;
        }
        return changed;
    }
};

inline ContainerKey make_alloc_site_key(const void* site) {
    ContainerKey ck;
    ck.base = nullptr;
    ck.steps.push_back(ContainerStep::make_alloc_site(site));
    return ck;
}

inline ContainerKey make_default_smart_ptr_pointee_key(const ContainerKey& owner_ck) {
    ContainerKey ck = owner_ck;
    if (ck.steps.size() < kMaxContainerPathDepth) {
        ck.steps.push_back(ContainerStep::make_wildcard(/*indirect=*/true));
    }
    return ck;
}

inline bool is_smart_ptr_pointee_key(const ContainerKey& ck) {
    if (ck.steps.empty()) return false;
    const ContainerStep& last = ck.steps.back();
    return last.kind == ContainerStep::Kind::AllocSite ||
           (last.kind == ContainerStep::Kind::WildcardElem && last.is_indirect);
}

struct SmartPtrPointeeState {
    // Heap pointee ownership keys (control block) currently held by a smart pointer
    // (`unique_ptr` / `shared_ptr`). Empty `keys` with `may_be_empty == true` and
    // `!may_be_unknown` represents a known-null or detached owner (default-constructed,
    // moved-from, released, or reset to nullptr).
    ContainerKeyList keys;
    // For `std::shared_ptr` aliasing constructors (`shared_ptr(r, ptr)`), tracks the
    // stored-pointer target(s) accessed by `operator*`, `operator->`, `operator[]`, and `get()`
    // separately from the shared control-block ownership in `keys`.
    // When `has_stored_alias` is false, dereferencing implicitly targets `keys + [Wildcard(false)]`
    // and alias origins are `keys`. When `has_stored_alias` is true, dereferencing targets
    // `stored_keys` directly and alias origins are `stored_alias_origins`.
    ContainerKeyList stored_keys;
    ContainerKeyList stored_alias_origins;
    // For wildcard container-element entries (e.g. `{owners, [Wildcard(false)]}`), tracks
    // `shared_ptr` control-block keys guaranteed to be owned by at least one live element in
    // the container on all incoming paths (joined by intersection; cleared on element-erasing ops).
    ContainerKeyList guaranteed_shared_keys;
    bool has_stored_alias = false;
    bool stored_may_be_unknown = false;
    bool may_be_empty = false;
    bool may_be_unknown = false;
    bool is_shared = false;

    static SmartPtrPointeeState make_empty(bool shared) {
        SmartPtrPointeeState s;
        s.may_be_empty = true;
        s.is_shared = shared;
        return s;
    }

    static SmartPtrPointeeState make_single(const ContainerKey& pointee, bool shared) {
        SmartPtrPointeeState s;
        s.keys.push_back(pointee);
        s.is_shared = shared;
        return s;
    }

    bool is_must_owning(const ContainerKey& pointee) const {
        return !may_be_empty && !may_be_unknown && keys.size() == 1 && keys[0] == pointee;
    }

    void materialize_stored_alias() {
        if (has_stored_alias) return;
        has_stored_alias = true;
        stored_may_be_unknown = may_be_unknown;
        for (const ContainerKey& k : keys) {
            add_unique_container_key(stored_alias_origins, k);
            ContainerKey deref_k = k;
            if (deref_k.steps.size() < kMaxContainerPathDepth) {
                deref_k.steps.push_back(ContainerStep::make_wildcard(/*indirect=*/false));
            }
            add_unique_container_key(stored_keys, deref_k);
        }
    }

    bool join_stored_from(const SmartPtrPointeeState& other) {
        if (!has_stored_alias && !other.has_stored_alias) return false;
        bool changed = false;
        if (!has_stored_alias) {
            materialize_stored_alias();
            changed = true;
        }
        auto union_from = [&](const SmartPtrPointeeState& src) {
            for (const ContainerKey& ck : src.stored_keys) {
                if (add_unique_container_key(stored_keys, ck)) changed = true;
            }
            for (const ContainerKey& ck : src.stored_alias_origins) {
                if (add_unique_container_key(stored_alias_origins, ck)) changed = true;
            }
            if (src.stored_may_be_unknown && !stored_may_be_unknown) {
                stored_may_be_unknown = true;
                changed = true;
            }
        };
        if (other.has_stored_alias) {
            union_from(other);
        } else {
            SmartPtrPointeeState tmp = other;
            tmp.materialize_stored_alias();
            union_from(tmp);
        }
        return changed;
    }

    bool join_from(const SmartPtrPointeeState& other) {
        bool changed = false;
        if (join_stored_from(other)) changed = true;
        for (const ContainerKey& ck : other.keys) {
            if (add_unique_container_key(keys, ck)) changed = true;
        }
        if (other.may_be_empty && !may_be_empty) {
            may_be_empty = true;
            changed = true;
        }
        if (other.may_be_unknown && !may_be_unknown) {
            may_be_unknown = true;
            changed = true;
        }
        if (other.is_shared && !is_shared) {
            is_shared = true;
            changed = true;
        }
        if (!guaranteed_shared_keys.empty()) {
            ContainerKeyList kept;
            for (const ContainerKey& ck : guaranteed_shared_keys) {
                if (llvm::is_contained(other.guaranteed_shared_keys, ck)) {
                    kept.push_back(ck);
                } else {
                    changed = true;
                }
            }
            if (kept.size() != guaranteed_shared_keys.size()) {
                guaranteed_shared_keys = std::move(kept);
            }
        }
        return changed;
    }

    void add_container_element(const SmartPtrPointeeState& elem, bool exact_container) {
        join_stored_from(elem);
        for (const ContainerKey& ck : elem.keys) {
            add_unique_container_key(keys, ck);
        }
        if (elem.may_be_empty) may_be_empty = true;
        if (elem.may_be_unknown) may_be_unknown = true;
        if (elem.is_shared) is_shared = true;
        if (exact_container && elem.is_shared && !elem.may_be_empty && !elem.may_be_unknown &&
            elem.keys.size() == 1) {
            add_unique_container_key(guaranteed_shared_keys, elem.keys[0]);
        }
    }
};

struct TempSmartPtrSubobject {
    std::optional<ContainerStep> step;
    SmartPtrPointeeState state;
};

struct TempSmartPtrState {
    bool is_direct_smart_ptr = false;
    SmartPtrPointeeState direct_state;
    llvm::SmallVector<TempSmartPtrSubobject, 4> subobjects;

    bool empty() const {
        if (is_direct_smart_ptr) {
            return direct_state.keys.empty() && !direct_state.has_stored_alias &&
                   !direct_state.may_be_unknown;
        }
        return subobjects.empty();
    }

    bool join_from(const TempSmartPtrState& other) {
        bool changed = false;
        if (other.is_direct_smart_ptr) {
            if (!is_direct_smart_ptr) {
                is_direct_smart_ptr = true;
                direct_state = other.direct_state;
                changed = true;
            } else if (direct_state.join_from(other.direct_state)) {
                changed = true;
            }
        }
        for (const TempSmartPtrSubobject& osub : other.subobjects) {
            bool matched = false;
            for (TempSmartPtrSubobject& esub : subobjects) {
                if (esub.step == osub.step && esub.state.is_shared == osub.state.is_shared) {
                    if (esub.state.join_from(osub.state)) changed = true;
                    matched = true;
                    break;
                }
            }
            if (!matched) {
                subobjects.push_back(osub);
                changed = true;
            }
        }
        return changed;
    }
};

struct TupleElementAlias {
    unsigned index = 0;
    AliasInfo info;
};

using TupleElementAliasList = llvm::SmallVector<TupleElementAlias, 2>;

inline bool add_tuple_elem_alias(TupleElementAliasList& out,
                                 unsigned index,
                                 const AliasInfo& info) {
    for (TupleElementAlias& existing : out) {
        if (existing.index == index) {
            return existing.info.join_from(info);
        }
    }
    out.push_back(TupleElementAlias{index, info});
    return true;
}

struct AliasTarget {
    const ValueDecl* var = nullptr;
    std::optional<unsigned> tuple_index;

    bool operator==(const AliasTarget& other) const {
        return var == other.var && tuple_index == other.tuple_index;
    }

    bool is_tuple_elem() const { return tuple_index.has_value(); }
};

inline bool add_unique_alias_target(llvm::SmallVectorImpl<AliasTarget>& out,
                                    const AliasTarget& target) {
    for (const AliasTarget& existing : out) {
        if (existing == target) return false;
    }
    out.push_back(target);
    return true;
}

struct AliasVarTargetSet {
    llvm::SmallVector<AliasTarget, 2> targets;
    // True if on at least one CFG path or ternary arm this alias may refer to an
    // untracked/unknown variable or tuple element (or nullptr), so rebinds must be weak updates.
    bool may_be_unknown = false;

    bool join_from(const AliasVarTargetSet& other) {
        bool changed = false;
        for (const AliasTarget& t : other.targets) {
            if (add_unique_alias_target(targets, t)) changed = true;
        }
        if (other.may_be_unknown && !may_be_unknown) {
            may_be_unknown = true;
            changed = true;
        }
        return changed;
    }
};

struct TupleElementAliasRef {
    unsigned index = 0;
    AliasVarTargetSet targets;
};

using TupleElementAliasRefList = llvm::SmallVector<TupleElementAliasRef, 2>;

inline bool add_tuple_elem_alias_ref(TupleElementAliasRefList& out,
                                     unsigned index,
                                     const AliasVarTargetSet& targets) {
    for (TupleElementAliasRef& existing : out) {
        if (existing.index == index) {
            return existing.targets.join_from(targets);
        }
    }
    out.push_back(TupleElementAliasRef{index, targets});
    return true;
}

struct TupleElementContainerRef {
    unsigned index = 0;
    TrackedKeySet keys;
};

using TupleElementContainerRefList = llvm::SmallVector<TupleElementContainerRef, 2>;

inline bool add_tuple_elem_container_ref(TupleElementContainerRefList& out,
                                         unsigned index,
                                         const TrackedKeySet& keys) {
    for (TupleElementContainerRef& existing : out) {
        if (existing.index == index) {
            return existing.keys.join_from(keys);
        }
    }
    out.push_back(TupleElementContainerRef{index, keys});
    return true;
}

using CaptureElemPath = llvm::SmallVector<unsigned, 2>;

inline bool add_unique_capture_path(llvm::SmallVectorImpl<CaptureElemPath>& out,
                                    const CaptureElemPath& path) {
    for (const CaptureElemPath& existing : out) {
        if (existing == path) return false;
    }
    out.push_back(path);
    return true;
}

inline bool capture_path_has_prefix(const CaptureElemPath& path,
                                    const CaptureElemPath& prefix) {
    if (path.size() < prefix.size()) return false;
    for (size_t i = 0; i < prefix.size(); ++i) {
        if (path[i] != prefix[i]) return false;
    }
    return true;
}

struct CaptureStateTree {
    bool has_root_ref_lambda = false;
    bool has_root_local_borrow = false;
    llvm::SmallVector<CaptureElemPath, 2> elem_ref_lambdas;
    llvm::SmallVector<CaptureElemPath, 2> elem_local_borrows;

    bool any_ref_lambda() const { return has_root_ref_lambda || !elem_ref_lambdas.empty(); }
    bool any_local_borrow() const { return has_root_local_borrow || !elem_local_borrows.empty(); }
    bool has_elems() const { return !elem_ref_lambdas.empty() || !elem_local_borrows.empty(); }
    bool empty() const { return !any_ref_lambda() && !any_local_borrow(); }

    bool join_from(const CaptureStateTree& other) {
        bool changed = false;
        if (other.has_root_ref_lambda && !has_root_ref_lambda) {
            has_root_ref_lambda = true;
            changed = true;
        }
        if (other.has_root_local_borrow && !has_root_local_borrow) {
            has_root_local_borrow = true;
            changed = true;
        }
        for (const CaptureElemPath& p : other.elem_ref_lambdas) {
            if (add_unique_capture_path(elem_ref_lambdas, p)) changed = true;
        }
        for (const CaptureElemPath& p : other.elem_local_borrows) {
            if (add_unique_capture_path(elem_local_borrows, p)) changed = true;
        }
        return changed;
    }

    CaptureStateTree slice(const CaptureElemPath& prefix) const {
        if (prefix.empty()) return *this;
        CaptureStateTree out;
        for (const CaptureElemPath& p : elem_ref_lambdas) {
            if (!capture_path_has_prefix(p, prefix)) continue;
            if (p.size() == prefix.size()) {
                out.has_root_ref_lambda = true;
            } else {
                CaptureElemPath sub(p.begin() + prefix.size(), p.end());
                add_unique_capture_path(out.elem_ref_lambdas, sub);
            }
        }
        for (const CaptureElemPath& p : elem_local_borrows) {
            if (!capture_path_has_prefix(p, prefix)) continue;
            if (p.size() == prefix.size()) {
                out.has_root_local_borrow = true;
            } else {
                CaptureElemPath sub(p.begin() + prefix.size(), p.end());
                add_unique_capture_path(out.elem_local_borrows, sub);
            }
        }
        return out;
    }

    void add_shifted(const CaptureElemPath& prefix, const CaptureStateTree& incoming) {
        if (prefix.empty()) {
            join_from(incoming);
            return;
        }
        if (incoming.has_root_ref_lambda) {
            add_unique_capture_path(elem_ref_lambdas, prefix);
        }
        for (const CaptureElemPath& p : incoming.elem_ref_lambdas) {
            CaptureElemPath full = prefix;
            full.append(p.begin(), p.end());
            add_unique_capture_path(elem_ref_lambdas, full);
        }
        if (incoming.has_root_local_borrow) {
            add_unique_capture_path(elem_local_borrows, prefix);
        }
        for (const CaptureElemPath& p : incoming.elem_local_borrows) {
            CaptureElemPath full = prefix;
            full.append(p.begin(), p.end());
            add_unique_capture_path(elem_local_borrows, full);
        }
    }

    void overwrite_prefix(const CaptureElemPath& prefix, const CaptureStateTree& incoming) {
        if (prefix.empty()) {
            *this = incoming;
            return;
        }
        elem_ref_lambdas.erase(
            std::remove_if(elem_ref_lambdas.begin(), elem_ref_lambdas.end(),
                           [&](const CaptureElemPath& p) {
                               return capture_path_has_prefix(p, prefix);
                           }),
            elem_ref_lambdas.end());
        elem_local_borrows.erase(
            std::remove_if(elem_local_borrows.begin(), elem_local_borrows.end(),
                           [&](const CaptureElemPath& p) {
                               return capture_path_has_prefix(p, prefix);
                           }),
            elem_local_borrows.end());
        add_shifted(prefix, incoming);
    }
};

struct CallbackSlotTarget {
    const ValueDecl* base = nullptr;
    CaptureElemPath path;

    bool operator==(const CallbackSlotTarget& other) const {
        return base == other.base && path == other.path;
    }
};

inline bool add_unique_callback_slot(llvm::SmallVectorImpl<CallbackSlotTarget>& out,
                                     const CallbackSlotTarget& target) {
    for (const CallbackSlotTarget& existing : out) {
        if (existing == target) return false;
    }
    out.push_back(target);
    return true;
}

struct CallbackSlotTargetSet {
    llvm::SmallVector<CallbackSlotTarget, 2> targets;
    // True iff the expression may refer to storage that is NOT a tracked local callback slot
    // (e.g. global, static local, member of this/non-local, out-param, unknown pointer, dynamic idx).
    bool may_be_unknown = false;
    // True iff the expression may refer to storage that outlives the current function scope
    // (global, static local, member of this/non-local, ref/ptr param, unknown deref/ref).
    bool may_escape = false;

    bool is_must_alias() const {
        return !may_be_unknown && !may_escape && targets.size() == 1;
    }

    bool join_from(const CallbackSlotTargetSet& other) {
        bool changed = false;
        for (const CallbackSlotTarget& t : other.targets) {
            if (add_unique_callback_slot(targets, t)) changed = true;
        }
        if (other.may_be_unknown && !may_be_unknown) {
            may_be_unknown = true;
            changed = true;
        }
        if (other.may_escape && !may_escape) {
            may_escape = true;
            changed = true;
        }
        return changed;
    }
};

struct TupleElementCallbackRef {
    unsigned index = 0;
    CallbackSlotTargetSet targets;
};

using TupleElementCallbackRefList = llvm::SmallVector<TupleElementCallbackRef, 2>;

inline bool add_tuple_elem_callback_ref(TupleElementCallbackRefList& out,
                                        unsigned index,
                                        const CallbackSlotTargetSet& targets) {
    for (TupleElementCallbackRef& existing : out) {
        if (existing.index == index) {
            return existing.targets.join_from(targets);
        }
    }
    out.push_back(TupleElementCallbackRef{index, targets});
    return true;
}

struct CfgState {
    bool initialized = false;
    bool terminated = false;
    bool threw = false;

    bool halted() const { return terminated || threw; }

    // Check (b): local alias variable / structured binding -> container origin(s) + invalidation bit.
    llvm::DenseMap<const ValueDecl*, AliasInfo> aliases;
    // Per-element alias origins for local pair/tuple variables (e.g. `auto p = m.try_emplace(...)`),
    // kept separate from `aliases` so non-iterator fields like `p.second` never warn.
    llvm::DenseMap<const ValueDecl*, TupleElementAliasList> tuple_elem_aliases;
    // Per-element referent targets for reference-valued pair/tuple elements referencing
    // local alias variables/slots (e.g. `auto refs = std::tie(it);`, `std::forward_as_tuple(p)`).
    llvm::DenseMap<const ValueDecl*, TupleElementAliasRefList> tuple_elem_alias_refs;
    // Per-element container storage keys for reference-valued pair/tuple elements referencing
    // containers/arrays (e.g. `auto refs = std::tie(v);`).
    llvm::DenseMap<const ValueDecl*, TupleElementContainerRefList> tuple_elem_container_refs;
    // Maps local reference aliases (`auto& r = it;`, `auto& rsv = sv;`) to the underlying
    // local non-reference alias variable(s) they refer to.
    llvm::DenseMap<const ValueDecl*, AliasVarTargetSet> alias_refs;
    // Maps local pointer aliases (`auto* pit = &it;`, `auto* psv = &sv;`) to the underlying
    // local non-reference alias variable(s) they point to.
    llvm::DenseMap<const ValueDecl*, AliasVarTargetSet> alias_ptrs;
    // Maps local reference aliases (`auto& ref = v;` / range-for `__range1`) to possible storage keys.
    llvm::DenseMap<const ValueDecl*, TrackedKeySet> container_refs;
    // Maps local pointer aliases (`auto* p = &v;`, `std::addressof(v)`, `q = p`) to possible storage keys.
    llvm::DenseMap<const ValueDecl*, TrackedKeySet> ptr_aliases;

    // Check (b): pre-update alias, tuple-element alias, and pointer-target state preserved for
    // `std::exchange(obj, new_val)` call expressions so enclosing initializers/assignments/
    // dereferences observe `obj`'s pre-exchange state.
    llvm::DenseMap<const CallExpr*, ExchangeAliasState> exchange_aliases;
    llvm::DenseMap<const CallExpr*, TupleElementAliasList> exchange_tuple_elem_aliases;
    llvm::DenseMap<const CallExpr*, TrackedKeySet> exchange_ptr_aliases;
    llvm::DenseMap<const CallExpr*, AliasVarTargetSet> exchange_alias_ptrs;

    // Check (b): owning smart-pointer (`std::unique_ptr`, `std::shared_ptr`) storage location ->
    // current pointee ownership identity. Missing entries implicitly own their default pointee
    // `owner_ck + [Wildcard(indirect=true)]`.
    std::vector<std::pair<ContainerKey, SmartPtrPointeeState>> smart_ptr_pointees;
    // Check (b): pre-transfer pointee ownership state preserved for smart-pointer value/release
    // expressions (`unique_ptr::release()`, `std::exchange(up, ...)`, smart-pointer ctors) so
    // enclosing initializers, assignments, dereferences, and `delete` observe the transferred
    // pointee after the source owner has been detached.
    llvm::DenseMap<const Expr*, SmartPtrPointeeState> expr_pointees;
    // Check (b): non-owning `std::weak_ptr` storage location -> observed shared pointee identity
    // (control-block keys and any aliasing stored-pointer target). Kept separate from
    // `smart_ptr_pointees` so a `weak_ptr` never counts as an owner in
    // `another_shared_ptr_must_own` and never invalidates pointees on reset or scope exit.
    std::vector<std::pair<ContainerKey, SmartPtrPointeeState>> weak_ptr_pointees;
    // Check (b): observed pointee state preserved for `std::weak_ptr` prvalue expressions
    // (ctors, `std::exchange`).
    llvm::DenseMap<const Expr*, SmartPtrPointeeState> weak_expr_pointees;
    // Check (b): live unconsumed temporary owning smart pointers (and composite temporaries
    // holding smart pointers), keyed by their `CXXBindTemporaryExpr` and destroyed at
    // `CFGTemporaryDtor` when the enclosing full-expression ends.
    llvm::DenseMap<const CXXBindTemporaryExpr*, TempSmartPtrState> temp_smart_ptrs;

    // Check (c): local variables / owning bindings currently holding a ref/this-capturing lambda.
    llvm::DenseSet<const ValueDecl*> ref_lambdas;
    // Check (c): local non-reference pointer/view/iterator variables / bindings borrowing local storage.
    llvm::DenseSet<const ValueDecl*> local_borrows;
    // Check (c): per-element capture/borrow subobject paths for composite local variables / bindings
    // (e.g. `std::pair`, `std::tuple`, aggregates, `std::array`, C arrays).
    llvm::DenseMap<const ValueDecl*, CaptureStateTree> elem_captures;
    // Check (c): local references / reference structured bindings pointing to local callback/value slots
    // (or marked `may_escape` when referencing non-local storage).
    llvm::DenseMap<const ValueDecl*, CallbackSlotTargetSet> callback_refs;
    // Check (c): per-element callback/value slot references for tuples/pairs with reference elements
    // (e.g. `auto t = std::tie(cb, tag);`, `std::forward_as_tuple(cb, tag)`).
    llvm::DenseMap<const ValueDecl*, TupleElementCallbackRefList> tuple_elem_callback_refs;
    // Check (c): pre-update capture/borrow state preserved for `std::exchange(obj, new_val)`
    // call expressions so enclosing initializers/assignments/returns observe `obj`'s old state.
    llvm::DenseSet<const CallExpr*> exchange_ref_lambdas;
    llvm::DenseSet<const CallExpr*> exchange_local_borrows;
    llvm::DenseMap<const CallExpr*, CaptureStateTree> exchange_captures;

    void erase_capture_state(const ValueDecl* cvd) {
        ref_lambdas.erase(cvd);
        local_borrows.erase(cvd);
        elem_captures.erase(cvd);
        callback_refs.erase(cvd);
        tuple_elem_callback_refs.erase(cvd);
    }

    // Check (e): local movable class variable / owning BindingDecl -> MoveState.
    llvm::DenseMap<const ValueDecl*, MoveState> move_states;
    // Check (e): direct value subobject/element of a local movable variable/array/binding
    // (e.g. `pv.first`, `std::get<0>(pv)`, `s.p`, `arr[0]`, `auto& [p, tag] = pv;`) -> MoveState.
    // Keyed by exact local-storage ContainerKey with non-empty `steps` (no WildcardElem).
    std::vector<std::pair<ContainerKey, MoveState>> subobject_move_states;

    MoveState lookup_move(const ValueDecl* vd) const {
        const auto it = move_states.find(vd);
        if (it != move_states.end()) return it->second;
        return MoveState::Unknown;
    }

    // Look up effective MoveState for a storage location `ck`:
    //   - Plain variable / owning binding (`ck.steps.empty()`): `move_states[ck.base]`.
    //   - Subobject (`!ck.steps.empty()`): check exact entry in `subobject_move_states` first,
    //     then progressively shorter enclosing prefixes up to `move_states[ck.base]`.
    MoveState lookup_move_key(const ContainerKey& ck) const {
        if (!ck.base) return MoveState::Unknown;
        if (!ck.steps.empty()) {
            ContainerKey probe = ck;
            while (!probe.steps.empty()) {
                for (const auto& entry : subobject_move_states) {
                    if (entry.first == probe) return entry.second;
                }
                probe.steps.pop_back();
            }
        }
        return lookup_move(ck.base);
    }

    // Set MoveState for a storage location `ck` and clear any strict descendant subobject
    // entries underneath `ck` (since moving or overwriting an enclosing object moves or
    // resets all of its direct value subobjects).
    void set_move_key(const ContainerKey& ck, MoveState next) {
        if (!ck.base) return;
        subobject_move_states.erase(
            std::remove_if(subobject_move_states.begin(), subobject_move_states.end(),
                           [&](const std::pair<ContainerKey, MoveState>& entry) {
                               return entry.first.steps.size() > ck.steps.size() &&
                                      ck.is_prefix_of(entry.first);
                           }),
            subobject_move_states.end());
        if (ck.is_plain_var()) {
            move_states[ck.base] = next;
            return;
        }
        for (auto& entry : subobject_move_states) {
            if (entry.first == ck) {
                entry.second = next;
                return;
            }
        }
        subobject_move_states.emplace_back(ck, next);
    }

    // Weakly join MoveState for `ck` and any strict descendant subobjects underneath `ck`.
    void join_move_key(const ContainerKey& ck, MoveState incoming) {
        if (!ck.base) return;
        for (auto& entry : subobject_move_states) {
            if (entry.first.steps.size() > ck.steps.size() && ck.is_prefix_of(entry.first)) {
                entry.second = join_move(entry.second, incoming);
            }
        }
        MoveState old_s = lookup_move_key(ck);
        if (old_s == MoveState::Unknown) old_s = MoveState::Valid;
        const MoveState next = join_move(old_s, incoming);
        if (ck.is_plain_var()) {
            move_states[ck.base] = next;
            return;
        }
        for (auto& entry : subobject_move_states) {
            if (entry.first == ck) {
                entry.second = next;
                return;
            }
        }
        subobject_move_states.emplace_back(ck, next);
    }

    // Clear all move state (whole-object and subobject) rooted at `vd` (e.g. loop re-entry).
    void erase_move_tree(const ValueDecl* vd) {
        if (!vd) return;
        move_states.erase(vd);
        subobject_move_states.erase(
            std::remove_if(subobject_move_states.begin(), subobject_move_states.end(),
                           [&](const std::pair<ContainerKey, MoveState>& entry) {
                               return entry.first.base == vd;
                           }),
            subobject_move_states.end());
    }

    void invalidate_container(const ContainerKey& ck,
                              InvalidationKind kind = InvalidationKind::All,
                              unsigned min_descendant_depth = 1) {
        if (kind == InvalidationKind::None) return;
        for (auto& entry : aliases) {
            if (entry.second.depends_on(ck, kind, min_descendant_depth)) {
                entry.second.invalidated = true;
            }
        }
        for (auto& entry : tuple_elem_aliases) {
            for (TupleElementAlias& elem : entry.second) {
                if (elem.info.depends_on(ck, kind, min_descendant_depth)) {
                    elem.info.invalidated = true;
                }
            }
        }
        for (auto& entry : exchange_aliases) {
            if (entry.second.info.depends_on(ck, kind, min_descendant_depth)) {
                if (!entry.second.info.invalidated) {
                    entry.second.info.invalidated = true;
                    entry.second.arg0_already_warned = false;
                }
            }
        }
        for (auto& entry : exchange_tuple_elem_aliases) {
            for (TupleElementAlias& elem : entry.second) {
                if (elem.info.depends_on(ck, kind, min_descendant_depth)) {
                    elem.info.invalidated = true;
                }
            }
        }
    }

    void invalidate_containers(const ContainerKeyList& cks,
                               InvalidationKind kind = InvalidationKind::All,
                               unsigned min_descendant_depth = 1) {
        if (kind == InvalidationKind::None) return;
        for (const ContainerKey& ck : cks) {
            invalidate_container(ck, kind, min_descendant_depth);
        }
    }

    static ContainerKey relocate_container_key(const ContainerKey& existing,
                                               const ContainerKey& src_ck,
                                               const ContainerKey& dst_ck,
                                               bool erase_first_const_index) {
        ContainerKey relocated = dst_ck;
        const size_t suffix_start = src_ck.steps.size();
        const size_t suffix_len = existing.steps.size() - suffix_start;
        if (relocated.steps.size() + suffix_len > kMaxContainerPathDepth) {
            return relocated;
        }
        for (size_t i = suffix_start; i < existing.steps.size(); ++i) {
            ContainerStep step = existing.steps[i];
            if (erase_first_const_index && i == suffix_start &&
                step.kind == ContainerStep::Kind::ConstIndex) {
                step = ContainerStep::make_wildcard(step.is_indirect);
            }
            relocated.steps.push_back(step);
        }
        return relocated;
    }

    static void transfer_alias_info_origins(AliasInfo& info,
                                            const ContainerKeyList& src_cks,
                                            const ContainerKeyList& dst_cks,
                                            bool erase_first_const_index,
                                            bool replace_source) {
        if (src_cks.empty() || dst_cks.empty() || info.origins.empty()) return;
        ContainerKeyList updated;
        bool changed = false;
        for (const ContainerKey& existing : info.origins) {
            bool matched_src = false;
            for (const ContainerKey& src_ck : src_cks) {
                if (!src_ck.is_prefix_of(existing)) continue;
                // Direct iterators of `src` are invalidated on `src`, not relocated to `dst`.
                if (info.is_iterator && src_ck.may_match_exact(existing)) continue;
                matched_src = true;
                for (const ContainerKey& dst_ck : dst_cks) {
                    const ContainerKey reloc =
                        relocate_container_key(existing, src_ck, dst_ck, erase_first_const_index);
                    add_unique_container_key(updated, reloc);
                }
            }
            if (matched_src) {
                changed = true;
                if (!replace_source) {
                    add_unique_container_key(updated, existing);
                }
            } else {
                add_unique_container_key(updated, existing);
            }
        }
        if (changed) {
            info.origins = std::move(updated);
        }
    }

    static void transfer_strict_child_keys(TrackedKeySet& ks,
                                           const ContainerKeyList& src_cks,
                                           const ContainerKeyList& dst_cks,
                                           bool erase_first_const_index,
                                           bool replace_source) {
        if (src_cks.empty() || dst_cks.empty() || ks.keys.empty()) return;
        ContainerKeyList updated;
        bool changed = false;
        for (const ContainerKey& existing : ks.keys) {
            bool matched_src = false;
            for (const ContainerKey& src_ck : src_cks) {
                // Only strict descendants (elements stored inside `src`) move to `dst`;
                // references/pointers to `src` itself remain bound to `src`.
                if (existing.steps.size() <= src_ck.steps.size()) continue;
                if (!src_ck.is_prefix_of(existing)) continue;
                matched_src = true;
                for (const ContainerKey& dst_ck : dst_cks) {
                    const ContainerKey reloc =
                        relocate_container_key(existing, src_ck, dst_ck, erase_first_const_index);
                    add_unique_container_key(updated, reloc);
                }
            }
            if (matched_src) {
                changed = true;
                if (!replace_source) {
                    add_unique_container_key(updated, existing);
                }
            } else {
                add_unique_container_key(updated, existing);
            }
        }
        if (changed) {
            ks.keys = std::move(updated);
        }
    }

    void transfer_node_origins(const ContainerKeyList& src_cks,
                               const ContainerKeyList& dst_cks,
                               bool erase_first_const_index,
                               bool replace_source) {
        if (src_cks.empty() || dst_cks.empty()) return;
        for (auto& entry : aliases) {
            transfer_alias_info_origins(entry.second, src_cks, dst_cks, erase_first_const_index,
                                        replace_source);
        }
        for (auto& entry : tuple_elem_aliases) {
            for (TupleElementAlias& elem : entry.second) {
                transfer_alias_info_origins(elem.info, src_cks, dst_cks, erase_first_const_index,
                                            replace_source);
            }
        }
        for (auto& entry : exchange_aliases) {
            transfer_alias_info_origins(entry.second.info, src_cks, dst_cks,
                                        erase_first_const_index, replace_source);
        }
        for (auto& entry : exchange_tuple_elem_aliases) {
            for (TupleElementAlias& elem : entry.second) {
                transfer_alias_info_origins(elem.info, src_cks, dst_cks, erase_first_const_index,
                                            replace_source);
            }
        }
        for (auto& entry : container_refs) {
            transfer_strict_child_keys(entry.second, src_cks, dst_cks, erase_first_const_index,
                                       replace_source);
        }
        for (auto& entry : tuple_elem_container_refs) {
            for (TupleElementContainerRef& elem : entry.second) {
                transfer_strict_child_keys(elem.keys, src_cks, dst_cks, erase_first_const_index,
                                           replace_source);
            }
        }
        for (auto& entry : ptr_aliases) {
            transfer_strict_child_keys(entry.second, src_cks, dst_cks, erase_first_const_index,
                                       replace_source);
        }
        for (auto& entry : exchange_ptr_aliases) {
            transfer_strict_child_keys(entry.second, src_cks, dst_cks, erase_first_const_index,
                                       replace_source);
        }
    }

    bool join_from(const CfgState& other) {
        if (!initialized) {
            initialized = true;
            terminated = false;
            threw = false;
            aliases = other.aliases;
            tuple_elem_aliases = other.tuple_elem_aliases;
            tuple_elem_alias_refs = other.tuple_elem_alias_refs;
            tuple_elem_container_refs = other.tuple_elem_container_refs;
            exchange_aliases = other.exchange_aliases;
            exchange_tuple_elem_aliases = other.exchange_tuple_elem_aliases;
            exchange_ptr_aliases = other.exchange_ptr_aliases;
            exchange_alias_ptrs = other.exchange_alias_ptrs;
            smart_ptr_pointees = other.smart_ptr_pointees;
            expr_pointees = other.expr_pointees;
            weak_ptr_pointees = other.weak_ptr_pointees;
            weak_expr_pointees = other.weak_expr_pointees;
            temp_smart_ptrs = other.temp_smart_ptrs;
            alias_refs = other.alias_refs;
            alias_ptrs = other.alias_ptrs;
            container_refs = other.container_refs;
            ptr_aliases = other.ptr_aliases;
            ref_lambdas = other.ref_lambdas;
            local_borrows = other.local_borrows;
            elem_captures = other.elem_captures;
            callback_refs = other.callback_refs;
            tuple_elem_callback_refs = other.tuple_elem_callback_refs;
            exchange_ref_lambdas = other.exchange_ref_lambdas;
            exchange_local_borrows = other.exchange_local_borrows;
            exchange_captures = other.exchange_captures;
            move_states = other.move_states;
            subobject_move_states = other.subobject_move_states;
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

        // Join tuple_elem_aliases (union per element index).
        for (const auto& entry : other.tuple_elem_aliases) {
            auto it = tuple_elem_aliases.find(entry.first);
            if (it == tuple_elem_aliases.end()) {
                tuple_elem_aliases[entry.first] = entry.second;
                changed = true;
            } else {
                for (const TupleElementAlias& elem : entry.second) {
                    if (add_tuple_elem_alias(it->second, elem.index, elem.info)) {
                        changed = true;
                    }
                }
            }
        }

        // Join tuple_elem_alias_refs (union of possible underlying alias targets per element).
        for (const auto& entry : other.tuple_elem_alias_refs) {
            auto it = tuple_elem_alias_refs.find(entry.first);
            if (it == tuple_elem_alias_refs.end()) {
                tuple_elem_alias_refs[entry.first] = entry.second;
                changed = true;
            } else {
                for (const TupleElementAliasRef& elem : entry.second) {
                    if (add_tuple_elem_alias_ref(it->second, elem.index, elem.targets)) {
                        changed = true;
                    }
                }
            }
        }

        // Join tuple_elem_container_refs (union of possible container keys per element).
        for (const auto& entry : other.tuple_elem_container_refs) {
            auto it = tuple_elem_container_refs.find(entry.first);
            if (it == tuple_elem_container_refs.end()) {
                tuple_elem_container_refs[entry.first] = entry.second;
                changed = true;
            } else {
                for (const TupleElementContainerRef& elem : entry.second) {
                    if (add_tuple_elem_container_ref(it->second, elem.index, elem.keys)) {
                        changed = true;
                    }
                }
            }
        }

        // Join std::exchange pre-update alias and tuple-element alias states.
        for (const auto& entry : other.exchange_aliases) {
            auto it = exchange_aliases.find(entry.first);
            if (it == exchange_aliases.end()) {
                exchange_aliases[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }
        for (const auto& entry : other.exchange_tuple_elem_aliases) {
            auto it = exchange_tuple_elem_aliases.find(entry.first);
            if (it == exchange_tuple_elem_aliases.end()) {
                exchange_tuple_elem_aliases[entry.first] = entry.second;
                changed = true;
            } else {
                for (const TupleElementAlias& elem : entry.second) {
                    if (add_tuple_elem_alias(it->second, elem.index, elem.info)) {
                        changed = true;
                    }
                }
            }
        }
        for (const auto& entry : other.exchange_ptr_aliases) {
            auto it = exchange_ptr_aliases.find(entry.first);
            if (it == exchange_ptr_aliases.end()) {
                exchange_ptr_aliases[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }
        for (const auto& entry : other.exchange_alias_ptrs) {
            auto it = exchange_alias_ptrs.find(entry.first);
            if (it == exchange_alias_ptrs.end()) {
                exchange_alias_ptrs[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }
        for (const auto& entry : other.expr_pointees) {
            auto it = expr_pointees.find(entry.first);
            if (it == expr_pointees.end()) {
                expr_pointees[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }
        // Join smart_ptr_pointees: an exact owner missing from one incoming path implicitly held
        // its default pointee `make_default_smart_ptr_pointee_key(owner_ck)` on that path; a
        // wildcard container-element entry missing from one path was empty on that path.
        auto is_exact_ck = [](const ContainerKey& ck) {
            for (const ContainerStep& step : ck.steps) {
                if (step.kind == ContainerStep::Kind::WildcardElem) return false;
            }
            return true;
        };
        for (auto& existing : smart_ptr_pointees) {
            bool found_in_other = false;
            for (const auto& other_entry : other.smart_ptr_pointees) {
                if (other_entry.first == existing.first) {
                    found_in_other = true;
                    if (existing.second.join_from(other_entry.second)) changed = true;
                    break;
                }
            }
            if (!found_in_other) {
                if (is_exact_ck(existing.first)) {
                    SmartPtrPointeeState def_sp = SmartPtrPointeeState::make_single(
                        make_default_smart_ptr_pointee_key(existing.first),
                        existing.second.is_shared);
                    if (existing.second.join_from(def_sp)) changed = true;
                } else {
                    if (!existing.second.may_be_empty) {
                        existing.second.may_be_empty = true;
                        changed = true;
                    }
                    if (!existing.second.guaranteed_shared_keys.empty()) {
                        existing.second.guaranteed_shared_keys.clear();
                        changed = true;
                    }
                }
            }
        }
        for (const auto& other_entry : other.smart_ptr_pointees) {
            bool found_in_this = false;
            for (const auto& existing : smart_ptr_pointees) {
                if (existing.first == other_entry.first) {
                    found_in_this = true;
                    break;
                }
            }
            if (!found_in_this) {
                SmartPtrPointeeState joined = other_entry.second;
                if (is_exact_ck(other_entry.first)) {
                    SmartPtrPointeeState def_sp = SmartPtrPointeeState::make_single(
                        make_default_smart_ptr_pointee_key(other_entry.first),
                        other_entry.second.is_shared);
                    joined.join_from(def_sp);
                } else {
                    joined.may_be_empty = true;
                    joined.guaranteed_shared_keys.clear();
                }
                smart_ptr_pointees.emplace_back(other_entry.first, std::move(joined));
                changed = true;
            }
        }
        for (const auto& entry : other.weak_expr_pointees) {
            auto it = weak_expr_pointees.find(entry.first);
            if (it == weak_expr_pointees.end()) {
                weak_expr_pointees[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }
        for (auto& existing : weak_ptr_pointees) {
            bool found_in_other = false;
            for (const auto& other_entry : other.weak_ptr_pointees) {
                if (other_entry.first == existing.first) {
                    found_in_other = true;
                    if (existing.second.join_from(other_entry.second)) changed = true;
                    break;
                }
            }
            if (!found_in_other) {
                if (!existing.second.may_be_empty) {
                    existing.second.may_be_empty = true;
                    changed = true;
                }
                if (!existing.second.guaranteed_shared_keys.empty()) {
                    existing.second.guaranteed_shared_keys.clear();
                    changed = true;
                }
            }
        }
        for (const auto& other_entry : other.weak_ptr_pointees) {
            bool found_in_this = false;
            for (const auto& existing : weak_ptr_pointees) {
                if (existing.first == other_entry.first) {
                    found_in_this = true;
                    break;
                }
            }
            if (!found_in_this) {
                SmartPtrPointeeState joined = other_entry.second;
                joined.may_be_empty = true;
                joined.guaranteed_shared_keys.clear();
                weak_ptr_pointees.emplace_back(other_entry.first, std::move(joined));
                changed = true;
            }
        }
        for (const auto& entry : other.temp_smart_ptrs) {
            auto it = temp_smart_ptrs.find(entry.first);
            if (it == temp_smart_ptrs.end()) {
                temp_smart_ptrs[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }

        // Join alias_refs (union of possible underlying alias variables).
        for (const auto& entry : other.alias_refs) {
            auto it = alias_refs.find(entry.first);
            if (it == alias_refs.end()) {
                alias_refs[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }

        // Join alias_ptrs (union of possible pointed-to alias variables; if a pointer is only
        // tracked on one incoming path, mark it as possibly pointing to an unknown target).
        for (const auto& entry : other.alias_ptrs) {
            auto it = alias_ptrs.find(entry.first);
            if (it == alias_ptrs.end()) {
                AliasVarTargetSet joined = entry.second;
                joined.may_be_unknown = true;
                alias_ptrs[entry.first] = std::move(joined);
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }
        for (auto& entry : alias_ptrs) {
            if (!other.alias_ptrs.count(entry.first) && !entry.second.may_be_unknown) {
                entry.second.may_be_unknown = true;
                changed = true;
            }
        }

        // Join container_refs (union of possible underlying storage origins).
        for (const auto& entry : other.container_refs) {
            auto it = container_refs.find(entry.first);
            if (it == container_refs.end()) {
                container_refs[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }

        // Join ptr_aliases (union of possible pointed-to storage origins; if a pointer is only
        // tracked on one incoming path, mark it as possibly pointing to an unknown target).
        for (const auto& entry : other.ptr_aliases) {
            auto it = ptr_aliases.find(entry.first);
            if (it == ptr_aliases.end()) {
                TrackedKeySet joined = entry.second;
                joined.may_be_unknown = true;
                ptr_aliases[entry.first] = std::move(joined);
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }
        for (auto& entry : ptr_aliases) {
            if (!other.ptr_aliases.count(entry.first) && !entry.second.may_be_unknown) {
                entry.second.may_be_unknown = true;
                changed = true;
            }
        }

        // Join ref_lambdas (union).
        for (const ValueDecl* vd : other.ref_lambdas) {
            if (ref_lambdas.insert(vd).second) changed = true;
        }

        // Join local_borrows (union).
        for (const ValueDecl* vd : other.local_borrows) {
            if (local_borrows.insert(vd).second) changed = true;
        }

        // Join elem_captures (union of subobject capture/borrow paths).
        for (const auto& entry : other.elem_captures) {
            auto it = elem_captures.find(entry.first);
            if (it == elem_captures.end()) {
                elem_captures[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }

        // Join callback_refs (union of referenced callback/value slots).
        for (const auto& entry : other.callback_refs) {
            auto it = callback_refs.find(entry.first);
            if (it == callback_refs.end()) {
                callback_refs[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }

        // Join tuple_elem_callback_refs (union per element index).
        for (const auto& entry : other.tuple_elem_callback_refs) {
            auto it = tuple_elem_callback_refs.find(entry.first);
            if (it == tuple_elem_callback_refs.end()) {
                tuple_elem_callback_refs[entry.first] = entry.second;
                changed = true;
            } else {
                for (const TupleElementCallbackRef& elem : entry.second) {
                    if (add_tuple_elem_callback_ref(it->second, elem.index, elem.targets)) {
                        changed = true;
                    }
                }
            }
        }

        // Join std::exchange expression capture/borrow results (union).
        for (const CallExpr* call : other.exchange_ref_lambdas) {
            if (exchange_ref_lambdas.insert(call).second) changed = true;
        }
        for (const CallExpr* call : other.exchange_local_borrows) {
            if (exchange_local_borrows.insert(call).second) changed = true;
        }
        for (const auto& entry : other.exchange_captures) {
            auto it = exchange_captures.find(entry.first);
            if (it == exchange_captures.end()) {
                exchange_captures[entry.first] = entry.second;
                changed = true;
            } else {
                if (it->second.join_from(entry.second)) changed = true;
            }
        }

        // Join subobject_move_states BEFORE mutating move_states so that keys absent on one
        // incoming edge inherit that edge's enclosing move state (e.g. Valid vs Moved).
        llvm::SmallVector<std::pair<ContainerKey, MoveState>, 4> joined_subobjects;
        auto add_joined_subobject = [&](const ContainerKey& ck) {
            for (const auto& existing : joined_subobjects) {
                if (existing.first == ck) return;
            }
            const MoveState s_this = lookup_move_key(ck);
            const MoveState s_other = other.lookup_move_key(ck);
            joined_subobjects.emplace_back(ck, join_move(s_this, s_other));
        };
        for (const auto& entry : subobject_move_states) {
            add_joined_subobject(entry.first);
        }
        for (const auto& entry : other.subobject_move_states) {
            add_joined_subobject(entry.first);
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

        for (const auto& entry : joined_subobjects) {
            bool found = false;
            for (auto& existing : subobject_move_states) {
                if (existing.first == entry.first) {
                    found = true;
                    if (existing.second != entry.second) {
                        existing.second = entry.second;
                        changed = true;
                    }
                    break;
                }
            }
            if (!found) {
                subobject_move_states.push_back(entry);
                changed = true;
            }
        }

        return changed;
    }
};

// Collect statements inside unevaluated operands (sizeof, alignof, noexcept, requires,
// and non-potentially-evaluated typeid) so we never warn on uses inside unevaluated contexts.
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
        if (const auto* te = dyn_cast<CXXTypeidExpr>(s)) {
            if (!te->isPotentiallyEvaluated()) {
                in_unevaluated = true;
                const bool ok = RecursiveASTVisitor::TraverseStmt(s);
                in_unevaluated = false;
                return ok;
            }
        }
        return RecursiveASTVisitor::TraverseStmt(s);
    }
};

// Collect prvalue owning smart-pointer expressions in discarded-value positions (expression
// statements, `(void)expr`, `for` init/inc expressions, comma LHS) whose temporary smart pointer
// is destroyed at the end of the full-expression rather than transferred into a new owner.
class DiscardedSmartPtrCollector : public RecursiveASTVisitor<DiscardedSmartPtrCollector> {
    llvm::DenseSet<const Expr*>& out;

    void mark_discarded(const Expr* e) {
        while (e) {
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
            } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
                e = p->getSubExpr();
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                e = bte->getSubExpr();
            } else if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
                e = fcast->getSubExpr();
            } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
                switch (ice->getCastKind()) {
                    case CK_NoOp:
                    case CK_ConstructorConversion:
                    case CK_UserDefinedConversion:
                        e = ice->getSubExpr();
                        continue;
                    default:
                        break;
                }
                break;
            } else {
                break;
            }
        }
        if (!e) return;
        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            mark_discarded(cond->getTrueExpr());
            mark_discarded(cond->getFalseExpr());
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                mark_discarded(bo->getRHS());
                return;
            }
        }
        if (!e->isPRValue()) return;
        const QualType ty = e->getType().getNonReferenceType().getCanonicalType();
        if (!ty.isNull() &&
            (is_std_owning_smart_ptr_record(ty->getAsCXXRecordDecl()) ||
             is_container_record_type(ty))) {
            out.insert(e);
        }
    }

    void mark_if_expr_stmt(const Stmt* s) {
        if (const auto* expr = dyn_cast_or_null<Expr>(s)) {
            mark_discarded(expr);
        }
    }

public:
    explicit DiscardedSmartPtrCollector(llvm::DenseSet<const Expr*>& out) : out(out) {}

    bool VisitCompoundStmt(CompoundStmt* cs) {
        for (Stmt* child : cs->body()) {
            mark_if_expr_stmt(child);
        }
        return true;
    }

    bool VisitIfStmt(IfStmt* ifs) {
        mark_if_expr_stmt(ifs->getThen());
        mark_if_expr_stmt(ifs->getElse());
        return true;
    }

    bool VisitWhileStmt(WhileStmt* ws) {
        mark_if_expr_stmt(ws->getBody());
        return true;
    }

    bool VisitDoStmt(DoStmt* ds) {
        mark_if_expr_stmt(ds->getBody());
        return true;
    }

    bool VisitForStmt(ForStmt* fs) {
        mark_if_expr_stmt(fs->getInit());
        mark_if_expr_stmt(fs->getInc());
        mark_if_expr_stmt(fs->getBody());
        return true;
    }

    bool VisitCXXForRangeStmt(CXXForRangeStmt* frs) {
        mark_if_expr_stmt(frs->getBody());
        return true;
    }

    bool VisitSwitchStmt(SwitchStmt* ss) {
        mark_if_expr_stmt(ss->getBody());
        return true;
    }

    bool VisitSwitchCase(SwitchCase* sc) {
        mark_if_expr_stmt(sc->getSubStmt());
        return true;
    }

    bool VisitLabelStmt(LabelStmt* ls) {
        mark_if_expr_stmt(ls->getSubStmt());
        return true;
    }

    bool VisitCastExpr(CastExpr* ce) {
        if (ce->getCastKind() == CK_ToVoid) {
            mark_discarded(ce->getSubExpr());
        }
        return true;
    }

    bool VisitBinaryOperator(BinaryOperator* bo) {
        if (bo->getOpcode() == BO_Comma) {
            mark_discarded(bo->getLHS());
        }
        return true;
    }
};

class LifetimeExtGateVisitor : public RecursiveASTVisitor<LifetimeExtGateVisitor> {
    ASTContext& context;
    std::string checkout;
    llvm::DenseSet<const FunctionDecl*> analyzed_functions;
    llvm::DenseSet<const FunctionDecl*> traversed_lambda_specs;
    llvm::DenseSet<const CallExpr*> assign_lhs_std_get_calls;
    llvm::DenseSet<const CallExpr*> suppressed_uam_subobject_calls;
    llvm::DenseSet<const Stmt*> deferred_comma_exprs;
    llvm::DenseSet<const Expr*> discarded_smart_ptr_exprs;
    llvm::DenseSet<const CXXBindTemporaryExpr*> cfg_temp_dtor_exprs;
    llvm::DenseSet<const Expr*> cfg_temp_dtor_subexprs;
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
        if (is_non_owning_view_type(elem) || is_non_owning_element_proxy_type(elem)) return true;
        return false;
    }

    bool is_trackable_movable_type(QualType base_ty) const {
        if (base_ty.isNull()) return false;
        const QualType canon = base_ty.getNonReferenceType().getCanonicalType();
        const CXXRecordDecl* rd = canon->getAsCXXRecordDecl();
        if (!rd || rd->isLambda() || !rd->hasDefinition()) return false;
        if (canon.isTriviallyCopyableType(context)) return false;
        return true;
    }

    bool is_trackable_movable_decl(const ValueDecl* d) const {
        if (!d || d->isImplicit()) return false;
        const ValueDecl* cvd = canonical_value_decl(d);
        if (const auto* bd = dyn_cast<BindingDecl>(cvd)) {
            const auto* dd = dyn_cast_or_null<DecompositionDecl>(bd->getDecomposedDecl());
            if (!dd || !dd->hasLocalStorage()) return false;
            if (is_reference_to_existing_object(dd)) return false;
            const QualType qt = bd->getType();
            if (qt.isNull() || qt->isReferenceType()) return false;
            return is_trackable_movable_type(qt);
        }
        const auto* vd = dyn_cast<VarDecl>(cvd);
        if (!vd || !vd->hasLocalStorage() || isa<DecompositionDecl>(vd)) return false;
        const QualType qt = vd->getType();
        if (qt.isNull()) return false;
        QualType base_ty = qt;
        if (qt->isReferenceType()) {
            // Also track non-const rvalue-reference parameters (e.g. forwarding templates
            // `template <class T> void sink(T&& x)` instantiated with an rvalue `T`), except
            // the source parameter of a class's own move constructor / move assignment operator
            // where moving a base subobject (`Base(std::move(o))`) before `o.field_` is valid.
            if (!isa<ParmVarDecl>(vd) || !qt->isRValueReferenceType() ||
                qt.getNonReferenceType().isConstQualified()) {
                return false;
            }
            if (const auto* ctor = dyn_cast_or_null<CXXConstructorDecl>(vd->getDeclContext())) {
                if (ctor->isMoveConstructor()) return false;
            } else if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(vd->getDeclContext())) {
                if (md->isMoveAssignmentOperator()) return false;
            }
            base_ty = qt.getNonReferenceType();
        }
        return is_trackable_movable_type(base_ty);
    }

    bool is_fixed_layout_element_type(QualType parent_ty, int64_t idx, QualType& out_elem_ty) const {
        if (parent_ty.isNull() || idx < 0) return false;
        parent_ty = parent_ty.getNonReferenceType().getCanonicalType();
        if (const auto* arr = context.getAsArrayType(parent_ty)) {
            out_elem_ty = arr->getElementType().getCanonicalType();
            return !out_elem_ty.isNull() && !out_elem_ty->isReferenceType() &&
                   !out_elem_ty->isPointerType();
        }
        const CXXRecordDecl* rd = parent_ty->getAsCXXRecordDecl();
        if (!rd) return false;
        if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
            if (cts->isInStdNamespace() && cts->getIdentifier() && cts->getName() == "array") {
                const TemplateArgumentList& ctargs = cts->getTemplateArgs();
                if (ctargs.size() >= 1 && ctargs[0].getKind() == TemplateArgument::Type) {
                    out_elem_ty = ctargs[0].getAsType().getCanonicalType();
                    return !out_elem_ty.isNull() && !out_elem_ty->isReferenceType() &&
                           !out_elem_ty->isPointerType();
                }
                return false;
            }
        }
        if (is_tuple_or_pair_type(parent_ty)) {
            const QualType ety =
                extract_tuple_type_element_type(parent_ty, static_cast<unsigned>(idx));
            if (ety.isNull() || ety->isReferenceType() || ety->isPointerType()) return false;
            out_elem_ty = ety.getCanonicalType();
            return true;
        }
        return false;
    }

    bool is_trackable_movable_key(const ContainerKey& ck) const {
        if (!ck.base) return false;
        if (ck.is_plain_var()) {
            return is_trackable_movable_decl(ck.base);
        }
        QualType cur_ty;
        if (const auto* bd = dyn_cast<BindingDecl>(ck.base)) {
            const auto* dd = dyn_cast_or_null<DecompositionDecl>(bd->getDecomposedDecl());
            if (!dd || !dd->hasLocalStorage() || is_reference_to_existing_object(dd)) return false;
            const QualType bty = bd->getType();
            if (bty.isNull() || bty->isReferenceType() || bty->isPointerType()) return false;
            cur_ty = bty.getCanonicalType();
        } else if (const auto* vd = dyn_cast<VarDecl>(ck.base)) {
            if (!vd->hasLocalStorage() || isa<DecompositionDecl>(vd)) return false;
            const QualType vty = vd->getType();
            if (vty.isNull() || vty->isPointerType()) return false;
            if (vty->isReferenceType()) {
                if (!isa<ParmVarDecl>(vd) || !vty->isRValueReferenceType() ||
                    vty.getNonReferenceType().isConstQualified()) {
                    return false;
                }
                if (const auto* ctor = dyn_cast_or_null<CXXConstructorDecl>(vd->getDeclContext())) {
                    if (ctor->isMoveConstructor()) return false;
                } else if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(vd->getDeclContext())) {
                    if (md->isMoveAssignmentOperator()) return false;
                }
                cur_ty = vty.getNonReferenceType().getCanonicalType();
            } else {
                cur_ty = vty.getCanonicalType();
            }
        } else {
            return false;
        }

        for (const ContainerStep& step : ck.steps) {
            if (step.kind == ContainerStep::Kind::Field) {
                if (!step.field) return false;
                const QualType fty = step.field->getType();
                if (fty.isNull() || fty->isReferenceType() || fty->isPointerType()) return false;
                cur_ty = fty.getCanonicalType();
            } else if (step.kind == ContainerStep::Kind::ConstIndex) {
                if (step.is_indirect) return false;
                QualType next_ty;
                if (!is_fixed_layout_element_type(cur_ty, step.index, next_ty)) return false;
                cur_ty = next_ty;
            } else {
                return false;
            }
        }
        return is_trackable_movable_type(cur_ty);
    }

    static ContainerStep make_member_container_step(const FieldDecl* fd) {
        fd = canonical_field_decl(fd);
        if (fd && !fd->getType()->isReferenceType() && !fd->getType()->isPointerType()) {
            if (const auto* parent = dyn_cast_or_null<CXXRecordDecl>(fd->getParent())) {
                if (parent->isInStdNamespace() && parent->getIdentifier() &&
                    (parent->getName() == "pair" || parent->getName() == "tuple_pair") &&
                    fd->getIdentifier()) {
                    if (fd->getName() == "first") return ContainerStep::make_index(0, false);
                    if (fd->getName() == "second") return ContainerStep::make_index(1, false);
                }
            }
        }
        return ContainerStep::make_field(fd);
    }

    static const Expr* unwrap_array_decay(const Expr* e) {
        e = strip_transparent(e);
        if (const auto* ice = dyn_cast_or_null<ImplicitCastExpr>(e)) {
            if (ice->getCastKind() == CK_ArrayToPointerDecay) {
                return ice->getSubExpr();
            }
        }
        return nullptr;
    }

    static bool is_lvalue_returning_assignment_op(const CXXOperatorCallExpr* ocall) {
        if (!ocall || ocall->getNumArgs() != 2) return false;
        const OverloadedOperatorKind ook = ocall->getOperator();
        if (ook != OO_Equal && ook != OO_PlusEqual && ook != OO_MinusEqual) return false;
        if (!ocall->isLValue()) return false;
        const QualType ret_ty = ocall->getType().getNonReferenceType().getCanonicalType();
        const QualType lhs_ty =
            ocall->getArg(0)->getType().getNonReferenceType().getCanonicalType();
        return !ret_ty.isNull() && !lhs_ty.isNull() &&
               ret_ty.getUnqualifiedType() == lhs_ty.getUnqualifiedType();
    }

    std::optional<bool> try_eval_const_bool(const Expr* cond) const {
        if (!cond || cond->isValueDependent() || cond->HasSideEffects(context)) {
            return std::nullopt;
        }
        bool val = false;
        if (cond->EvaluateAsBooleanCondition(val, context)) {
            return val;
        }
        return std::nullopt;
    }

    ContainerStep extract_subscript_step(const Expr* idx_expr, bool indirect = false) const {
        if (!idx_expr) return ContainerStep::make_wildcard(indirect);
        idx_expr = strip_place_casts(idx_expr);
        if (!idx_expr || idx_expr->isValueDependent()) {
            return ContainerStep::make_wildcard(indirect);
        }
        if (idx_expr->getType()->isIntegralOrEnumerationType()) {
            Expr::EvalResult eval;
            if (idx_expr->EvaluateAsInt(eval, context)) {
                const llvm::APSInt val = eval.Val.getInt();
                if (val.isSigned()) {
                    if (val.isSignedIntN(64)) {
                        return ContainerStep::make_index(val.getSExtValue(), indirect);
                    }
                } else if (val.isIntN(63)) {
                    return ContainerStep::make_index(static_cast<int64_t>(val.getZExtValue()),
                                                     indirect);
                }
            }
        }
        return ContainerStep::make_wildcard(indirect);
    }

    void extract_subscript_base_keys(const Expr* recv,
                                     const CfgState& st,
                                     ContainerKeyList& out) const {
        if (!recv) return;
        const Expr* stripped = strip_place_casts(recv);
        const QualType recv_ty =
            stripped ? stripped->getType().getNonReferenceType().getCanonicalType() : QualType();
        if (is_non_owning_view_type(recv_ty)) {
            const size_t before = out.size();
            extract_alias_origins(recv, st, out, false);
            if (out.size() > before) return;
        }
        extract_container_keys(recv, st, out);
    }

    void append_container_step(const ContainerKeyList& base_keys,
                               const ContainerStep& step,
                               ContainerKeyList& out) const {
        for (ContainerKey base_ck : base_keys) {
            if (base_ck.steps.size() >= kMaxContainerPathDepth) continue;
            if (step.kind == ContainerStep::Kind::Field && step.field &&
                step.field->getType()->isPointerType() &&
                llvm::is_contained(base_ck.steps, step)) {
                continue;
            }
            base_ck.steps.push_back(step);
            add_unique_container_key(out, base_ck);
        }
    }

    const Expr* unwrap_iter_move_transparent_adapter(const Expr* e) const {
        while (e) {
            e = strip_transparent(e);
            if (!e) return nullptr;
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
                        break;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    e = bo->getRHS();
                    continue;
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (call->getNumArgs() == 1 &&
                    (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call) ||
                     is_std_to_address_call(call))) {
                    e = call->getArg(0);
                    continue;
                }
                if (const std::optional<StdAlgorithmCall> alg = decode_std_algorithm_call(call)) {
                    if ((alg->name == "make_move_iterator" && alg->num_args == 1) ||
                        (alg->name == "make_counted_iterator" && alg->num_args == 2)) {
                        e = call->getArg(alg->first_arg);
                        continue;
                    }
                }
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
                const CXXConstructorDecl* cd = ctor->getConstructor();
                const CXXRecordDecl* parent = cd ? cd->getParent() : nullptr;
                if (parent && parent->isInStdNamespace() && parent->getIdentifier() &&
                    ctor->getNumArgs() >= 1) {
                    const llvm::StringRef name = parent->getName();
                    if ((name == "move_iterator" && ctor->getNumArgs() == 1) ||
                        (name == "counted_iterator" && ctor->getNumArgs() == 2)) {
                        e = ctor->getArg(0);
                        continue;
                    }
                }
            }
            break;
        }
        return e;
    }

    const Expr* extract_fixed_array_first_elem_base(const Expr* e) const {
        if (!e) return nullptr;
        if (const Expr* arr_base = unwrap_array_decay(e)) {
            return arr_base;
        }
        const QualType ty = e->getType().getNonReferenceType().getCanonicalType();
        if (ty->isArrayType()) {
            return e;
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj && md->getIdentifier() && mcall->getNumArgs() == 0 &&
                (md->getName() == "begin" || md->getName() == "data") &&
                is_std_array_type(obj->getType())) {
                return obj;
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const std::optional<StdAlgorithmCall> alg = decode_std_algorithm_call(call)) {
                if (alg->num_args == 1 && (alg->name == "begin" || alg->name == "data")) {
                    const Expr* range_arg = strip_place_casts(call->getArg(alg->first_arg));
                    if (range_arg) {
                        const QualType rty =
                            range_arg->getType().getNonReferenceType().getCanonicalType();
                        if (is_std_array_type(rty) || rty->isArrayType()) {
                            return range_arg;
                        }
                    }
                }
            }
        }
        return nullptr;
    }

    void extract_iter_move_container_keys(const Expr* iter_arg,
                                          QualType result_ty,
                                          const CfgState& st,
                                          ContainerKeyList& out) const {
        if (!iter_arg) return;
        const Expr* unwrapped = unwrap_iter_move_transparent_adapter(iter_arg);
        if (!unwrapped) return;
        if (const auto* cond = dyn_cast<AbstractConditionalOperator>(unwrapped)) {
            if (const auto* co = dyn_cast<ConditionalOperator>(cond)) {
                if (const std::optional<bool> cval = try_eval_const_bool(co->getCond())) {
                    extract_iter_move_container_keys(
                        *cval ? co->getTrueExpr() : co->getFalseExpr(), result_ty, st, out);
                    return;
                }
            }
            extract_iter_move_container_keys(cond->getTrueExpr(), result_ty, st, out);
            extract_iter_move_container_keys(cond->getFalseExpr(), result_ty, st, out);
            return;
        }
        const QualType elem_ty =
            !result_ty.isNull() ? result_ty.getNonReferenceType().getCanonicalType()
                                : extract_deref_element_type(unwrapped->getType());
        if (elem_ty.isNull() ||
            (!is_container_record_type(elem_ty) && !elem_ty->isArrayType())) {
            return;
        }
        if (const Expr* arr_base = extract_fixed_array_first_elem_base(unwrapped)) {
            ContainerKeyList base_keys;
            extract_container_keys(arr_base, st, base_keys);
            append_container_step(base_keys, ContainerStep::make_index(0, false), out);
            return;
        }
        const QualType arg_ty = unwrapped->getType().getNonReferenceType().getCanonicalType();
        if (arg_ty->isPointerType() && !arg_ty->isFunctionPointerType()) {
            TrackedKeySet ptr_info;
            extract_container_ptr_keys(unwrapped, st, ptr_info);
            if (!ptr_info.keys.empty()) {
                for (const ContainerKey& ck : ptr_info.keys) {
                    add_unique_container_key(out, ck);
                }
                return;
            }
            const size_t before = out.size();
            extract_container_keys(unwrapped, st, out);
            if (out.size() > before) return;
        }
        ContainerKeyList origins;
        extract_alias_origins(unwrapped, st, origins, false);
        if (!origins.empty()) {
            append_container_step(origins, ContainerStep::make_wildcard(false), out);
        }
    }

    static const SmartPtrPointeeState* find_smart_ptr_pointee(const ContainerKey& ck,
                                                              const CfgState& st) {
        for (const auto& entry : st.smart_ptr_pointees) {
            if (entry.first == ck) return &entry.second;
        }
        return nullptr;
    }

    static SmartPtrPointeeState* find_smart_ptr_pointee_mut(const ContainerKey& ck,
                                                            CfgState& st) {
        for (auto& entry : st.smart_ptr_pointees) {
            if (entry.first == ck) return &entry.second;
        }
        return nullptr;
    }

    static bool is_exact_container_key(const ContainerKey& ck) {
        for (const ContainerStep& step : ck.steps) {
            if (step.kind == ContainerStep::Kind::WildcardElem) return false;
        }
        return true;
    }

    static void set_smart_ptr_pointee_exact(const ContainerKey& ck,
                                            const SmartPtrPointeeState& val,
                                            CfgState& st) {
        if (auto* existing = find_smart_ptr_pointee_mut(ck, st)) {
            *existing = val;
            return;
        }
        st.smart_ptr_pointees.emplace_back(ck, val);
    }

    static void weak_join_smart_ptr_pointee(const ContainerKey& ck,
                                            const SmartPtrPointeeState& incoming,
                                            CfgState& st) {
        if (is_exact_container_key(ck)) {
            if (auto* existing = find_smart_ptr_pointee_mut(ck, st)) {
                existing->join_from(incoming);
            } else {
                SmartPtrPointeeState joined = SmartPtrPointeeState::make_single(
                    make_default_smart_ptr_pointee_key(ck), incoming.is_shared);
                joined.join_from(incoming);
                st.smart_ptr_pointees.emplace_back(ck, std::move(joined));
            }
            return;
        }
        bool matched_exact_ck = false;
        for (auto& entry : st.smart_ptr_pointees) {
            if (ck.may_match_exact(entry.first)) {
                entry.second.join_from(incoming);
                if (entry.first == ck) matched_exact_ck = true;
            }
        }
        if (!matched_exact_ck) {
            SmartPtrPointeeState stored = incoming;
            stored.guaranteed_shared_keys.clear();
            stored.may_be_empty = true;
            st.smart_ptr_pointees.emplace_back(ck, std::move(stored));
        }
    }

    static void resolve_smart_ptr_pointee_keys(const ContainerKeyList& owner_cks,
                                               const CfgState& st,
                                               ContainerKeyList& out,
                                               bool* may_be_unknown = nullptr) {
        for (const ContainerKey& ck : owner_cks) {
            if (is_exact_container_key(ck)) {
                if (const SmartPtrPointeeState* sp = find_smart_ptr_pointee(ck, st)) {
                    for (const ContainerKey& p : sp->keys) {
                        add_unique_container_key(out, p);
                    }
                    if (may_be_unknown && sp->may_be_unknown) *may_be_unknown = true;
                } else {
                    bool matched_wildcard = false;
                    for (const auto& entry : st.smart_ptr_pointees) {
                        if (!is_exact_container_key(entry.first) &&
                            entry.first.may_match_exact(ck)) {
                            matched_wildcard = true;
                            for (const ContainerKey& p : entry.second.keys) {
                                add_unique_container_key(out, p);
                            }
                        }
                    }
                    if (matched_wildcard && may_be_unknown) *may_be_unknown = true;
                    add_unique_container_key(out, make_default_smart_ptr_pointee_key(ck));
                }
            } else {
                add_unique_container_key(out, make_default_smart_ptr_pointee_key(ck));
                for (const auto& entry : st.smart_ptr_pointees) {
                    if (ck.may_match_exact(entry.first)) {
                        for (const ContainerKey& p : entry.second.keys) {
                            add_unique_container_key(out, p);
                        }
                    }
                }
                if (may_be_unknown) *may_be_unknown = true;
            }
        }
    }

    static SmartPtrPointeeState resolve_smart_ptr_pointee_state(const ContainerKeyList& owner_cks,
                                                                bool owner_may_be_unknown,
                                                                bool is_shared,
                                                                const CfgState& st) {
        SmartPtrPointeeState res;
        res.is_shared = is_shared;
        if (owner_may_be_unknown || owner_cks.empty()) res.may_be_unknown = true;
        for (const ContainerKey& ck : owner_cks) {
            if (is_exact_container_key(ck)) {
                if (const SmartPtrPointeeState* sp = find_smart_ptr_pointee(ck, st)) {
                    res.join_from(*sp);
                } else {
                    bool matched_wildcard = false;
                    for (const auto& entry : st.smart_ptr_pointees) {
                        if (!is_exact_container_key(entry.first) &&
                            entry.first.may_match_exact(ck)) {
                            matched_wildcard = true;
                            res.join_from(entry.second);
                        }
                    }
                    if (matched_wildcard) {
                        res.may_be_unknown = true;
                    }
                    SmartPtrPointeeState def_sp = SmartPtrPointeeState::make_single(
                        make_default_smart_ptr_pointee_key(ck), is_shared);
                    res.join_from(def_sp);
                }
            } else {
                SmartPtrPointeeState def_sp = SmartPtrPointeeState::make_single(
                    make_default_smart_ptr_pointee_key(ck), is_shared);
                res.join_from(def_sp);
                res.may_be_unknown = true;
                for (const auto& entry : st.smart_ptr_pointees) {
                    if (ck.may_match_exact(entry.first)) {
                        res.join_from(entry.second);
                    }
                }
            }
        }
        res.is_shared = is_shared;
        return res;
    }

    void append_smart_ptr_stored_deref_keys(const SmartPtrPointeeState& sp,
                                            const ContainerStep& default_step,
                                            ContainerKeyList& out,
                                            bool* may_be_unknown = nullptr) const {
        if (sp.has_stored_alias) {
            const bool is_plain_deref =
                default_step.kind == ContainerStep::Kind::WildcardElem &&
                !default_step.is_indirect;
            if (is_plain_deref) {
                for (const ContainerKey& k : sp.stored_keys) {
                    add_unique_container_key(out, k);
                }
            } else {
                append_container_step(sp.stored_keys, default_step, out);
            }
            if (may_be_unknown && (sp.stored_may_be_unknown || sp.stored_keys.empty())) {
                *may_be_unknown = true;
            }
            return;
        }
        append_container_step(sp.keys, default_step, out);
        if (may_be_unknown && (sp.may_be_unknown || sp.keys.empty())) {
            *may_be_unknown = true;
        }
    }

    static const Expr* strip_smart_ptr_value_wrappers(const Expr* e) {
        while (e) {
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
            } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
                e = p->getSubExpr();
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                e = bte->getSubExpr();
            } else if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
                e = fcast->getSubExpr();
            } else if (const auto* cast = dyn_cast<CastExpr>(e)) {
                switch (cast->getCastKind()) {
                    case CK_NoOp:
                    case CK_LValueToRValue:
                    case CK_DerivedToBase:
                    case CK_UncheckedDerivedToBase:
                    case CK_BaseToDerived:
                    case CK_ConstructorConversion:
                    case CK_UserDefinedConversion:
                        e = cast->getSubExpr();
                        continue;
                    default:
                        return e;
                }
            } else {
                break;
            }
        }
        return e;
    }

    static const CXXBindTemporaryExpr* extract_bound_temp_expr(const Expr* e) {
        while (e) {
            if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                return bte;
            } else if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
            } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
                e = p->getSubExpr();
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
            } else if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
                e = fcast->getSubExpr();
            } else if (const auto* cast = dyn_cast<CastExpr>(e)) {
                switch (cast->getCastKind()) {
                    case CK_NoOp:
                    case CK_LValueToRValue:
                    case CK_DerivedToBase:
                    case CK_UncheckedDerivedToBase:
                    case CK_BaseToDerived:
                    case CK_ConstructorConversion:
                    case CK_UserDefinedConversion:
                        e = cast->getSubExpr();
                        continue;
                    default:
                        return nullptr;
                }
            } else if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (call->getNumArgs() == 1 && is_std_identity_ref_call(call)) {
                    e = call->getArg(0);
                    continue;
                }
                return nullptr;
            } else {
                break;
            }
        }
        return nullptr;
    }

    bool resolve_temp_subobject_smart_ptr_state(const Expr* e,
                                                const CfgState& st,
                                                SmartPtrPointeeState& out) const {
        if (!e) return false;
        if (const CXXBindTemporaryExpr* bte = extract_bound_temp_expr(e)) {
            if (const auto it = st.temp_smart_ptrs.find(bte); it != st.temp_smart_ptrs.end()) {
                if (it->second.is_direct_smart_ptr) {
                    out = it->second.direct_state;
                    return true;
                }
            }
        }
        const Expr* unwrapped = strip_smart_ptr_value_wrappers(e);
        if (!unwrapped) return false;
        auto join_subobjects = [&](const TempSmartPtrState& ts,
                                   const std::optional<ContainerStep>& wanted_step,
                                   const std::optional<ContainerStep>& alt_step) -> bool {
            bool found = false;
            for (const TempSmartPtrSubobject& sub : ts.subobjects) {
                bool match = false;
                if (!wanted_step && !alt_step) {
                    match = true;
                } else if (!sub.step) {
                    match = true;
                } else if (wanted_step && *sub.step == *wanted_step) {
                    match = true;
                } else if (alt_step && *sub.step == *alt_step) {
                    match = true;
                }
                if (!match) continue;
                if (!found) {
                    out = sub.state;
                    found = true;
                } else {
                    out.join_from(sub.state);
                }
            }
            return found;
        };
        if (const auto* me = dyn_cast<MemberExpr>(unwrapped)) {
            if (const CXXBindTemporaryExpr* bte = extract_bound_temp_expr(me->getBase())) {
                if (const auto it = st.temp_smart_ptrs.find(bte);
                    it != st.temp_smart_ptrs.end()) {
                    if (const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl())) {
                        const ContainerStep field_step = make_member_container_step(fd);
                        std::optional<ContainerStep> pair_step;
                        if (fd->getIdentifier()) {
                            if (fd->getName() == "first") {
                                pair_step = ContainerStep::make_index(0);
                            } else if (fd->getName() == "second") {
                                pair_step = ContainerStep::make_index(1);
                            }
                        }
                        return join_subobjects(it->second, field_step, pair_step);
                    }
                }
            }
            return false;
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(unwrapped)) {
            if (ocall->getOperator() == OO_Subscript && ocall->getNumArgs() >= 2) {
                if (const CXXBindTemporaryExpr* bte = extract_bound_temp_expr(ocall->getArg(0))) {
                    if (const auto it = st.temp_smart_ptrs.find(bte);
                        it != st.temp_smart_ptrs.end()) {
                        const ContainerStep idx_step =
                            extract_subscript_step(ocall->getArg(1), /*indirect=*/false);
                        if (idx_step.kind == ContainerStep::Kind::ConstIndex) {
                            return join_subobjects(it->second, idx_step, std::nullopt);
                        }
                        return join_subobjects(it->second, std::nullopt, std::nullopt);
                    }
                }
            }
            return false;
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(unwrapped)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj) {
                if (const CXXBindTemporaryExpr* bte = extract_bound_temp_expr(obj)) {
                    if (const auto it = st.temp_smart_ptrs.find(bte);
                        it != st.temp_smart_ptrs.end()) {
                        const OverloadedOperatorKind ook = md->getOverloadedOperator();
                        if ((ook == OO_Subscript ||
                             (md->getIdentifier() && md->getName() == "at")) &&
                            mcall->getNumArgs() >= 1) {
                            const ContainerStep idx_step =
                                extract_subscript_step(mcall->getArg(0), /*indirect=*/false);
                            if (idx_step.kind == ContainerStep::Kind::ConstIndex) {
                                return join_subobjects(it->second, idx_step, std::nullopt);
                            }
                            return join_subobjects(it->second, std::nullopt, std::nullopt);
                        }
                        if (md->getIdentifier() &&
                            (md->getName() == "front" || md->getName() == "back" ||
                             md->getName() == "value")) {
                            return join_subobjects(it->second, std::nullopt, std::nullopt);
                        }
                    }
                }
            }
            return false;
        }
        if (const auto* call = dyn_cast<CallExpr>(unwrapped)) {
            if (const std::optional<unsigned> idx = extract_std_get_index(call);
                idx && call->getNumArgs() >= 1) {
                if (const CXXBindTemporaryExpr* bte = extract_bound_temp_expr(call->getArg(0))) {
                    if (const auto it = st.temp_smart_ptrs.find(bte);
                        it != st.temp_smart_ptrs.end()) {
                        return join_subobjects(it->second,
                                               ContainerStep::make_index(static_cast<int64_t>(*idx)),
                                               std::nullopt);
                    }
                }
            }
        }
        return false;
    }

    void resolve_smart_ptr_stored_deref_keys(const Expr* obj,
                                             const ContainerStep& default_step,
                                             bool use_subscript_base,
                                             const CfgState& st,
                                             ContainerKeyList& out,
                                             bool* may_be_unknown = nullptr) const {
        if (obj) {
            if (const auto ep = st.expr_pointees.find(obj); ep != st.expr_pointees.end()) {
                append_smart_ptr_stored_deref_keys(ep->second, default_step, out, may_be_unknown);
                return;
            }
            if (const Expr* unwrapped = strip_smart_ptr_value_wrappers(obj)) {
                if (const auto ep = st.expr_pointees.find(unwrapped);
                    ep != st.expr_pointees.end()) {
                    append_smart_ptr_stored_deref_keys(ep->second, default_step, out,
                                                       may_be_unknown);
                    return;
                }
                if (const auto* cond = dyn_cast<ConditionalOperator>(unwrapped)) {
                    resolve_smart_ptr_stored_deref_keys(cond->getTrueExpr(), default_step,
                                                        use_subscript_base, st, out,
                                                        may_be_unknown);
                    resolve_smart_ptr_stored_deref_keys(cond->getFalseExpr(), default_step,
                                                        use_subscript_base, st, out,
                                                        may_be_unknown);
                    return;
                }
                if (const auto* bo = dyn_cast<BinaryOperator>(unwrapped)) {
                    if (bo->getOpcode() == BO_Comma) {
                        resolve_smart_ptr_stored_deref_keys(bo->getRHS(), default_step,
                                                            use_subscript_base, st, out,
                                                            may_be_unknown);
                        return;
                    }
                }
            }
            SmartPtrPointeeState temp_sp;
            if (resolve_temp_subobject_smart_ptr_state(obj, st, temp_sp)) {
                append_smart_ptr_stored_deref_keys(temp_sp, default_step, out, may_be_unknown);
                return;
            }
        }
        ContainerKeyList base_keys;
        if (use_subscript_base) {
            extract_subscript_base_keys(obj, st, base_keys);
        } else {
            extract_container_keys(obj, st, base_keys);
        }
        if (may_be_unknown && (base_keys.empty() || expr_container_may_be_unknown(obj, st))) {
            *may_be_unknown = true;
        }
        for (const ContainerKey& ck : base_keys) {
            if (is_exact_container_key(ck)) {
                if (const SmartPtrPointeeState* sp = find_smart_ptr_pointee(ck, st)) {
                    append_smart_ptr_stored_deref_keys(*sp, default_step, out, may_be_unknown);
                } else {
                    bool matched_wildcard = false;
                    for (const auto& entry : st.smart_ptr_pointees) {
                        if (!is_exact_container_key(entry.first) &&
                            entry.first.may_match_exact(ck)) {
                            matched_wildcard = true;
                            append_smart_ptr_stored_deref_keys(entry.second, default_step, out,
                                                               may_be_unknown);
                        }
                    }
                    if (matched_wildcard && may_be_unknown) *may_be_unknown = true;
                    ContainerKeyList def_list;
                    def_list.push_back(make_default_smart_ptr_pointee_key(ck));
                    append_container_step(def_list, default_step, out);
                }
            } else {
                ContainerKeyList def_list;
                def_list.push_back(make_default_smart_ptr_pointee_key(ck));
                append_container_step(def_list, default_step, out);
                for (const auto& entry : st.smart_ptr_pointees) {
                    if (ck.may_match_exact(entry.first)) {
                        append_smart_ptr_stored_deref_keys(entry.second, default_step, out,
                                                           may_be_unknown);
                    }
                }
                if (may_be_unknown) *may_be_unknown = true;
            }
        }
    }

    void resolve_smart_ptr_stored_alias_origins(const Expr* obj,
                                                const CfgState& st,
                                                ContainerKeyList& out) const {
        auto add_sp_origins = [&](const SmartPtrPointeeState& sp) {
            const ContainerKeyList& src = sp.has_stored_alias ? sp.stored_alias_origins : sp.keys;
            for (const ContainerKey& p : src) {
                add_unique_container_key(out, p);
            }
        };
        if (obj) {
            if (const auto ep = st.expr_pointees.find(obj); ep != st.expr_pointees.end()) {
                add_sp_origins(ep->second);
                return;
            }
            if (const Expr* unwrapped = strip_smart_ptr_value_wrappers(obj)) {
                if (const auto ep = st.expr_pointees.find(unwrapped);
                    ep != st.expr_pointees.end()) {
                    add_sp_origins(ep->second);
                    return;
                }
                if (const auto* cond = dyn_cast<ConditionalOperator>(unwrapped)) {
                    resolve_smart_ptr_stored_alias_origins(cond->getTrueExpr(), st, out);
                    resolve_smart_ptr_stored_alias_origins(cond->getFalseExpr(), st, out);
                    return;
                }
                if (const auto* bo = dyn_cast<BinaryOperator>(unwrapped)) {
                    if (bo->getOpcode() == BO_Comma) {
                        resolve_smart_ptr_stored_alias_origins(bo->getRHS(), st, out);
                        return;
                    }
                }
            }
            SmartPtrPointeeState temp_sp;
            if (resolve_temp_subobject_smart_ptr_state(obj, st, temp_sp)) {
                add_sp_origins(temp_sp);
                return;
            }
        }
        ContainerKeyList base_keys;
        extract_container_receiver_origins(obj, st, base_keys);
        for (const ContainerKey& ck : base_keys) {
            if (is_exact_container_key(ck)) {
                if (const SmartPtrPointeeState* sp = find_smart_ptr_pointee(ck, st)) {
                    add_sp_origins(*sp);
                } else {
                    for (const auto& entry : st.smart_ptr_pointees) {
                        if (!is_exact_container_key(entry.first) &&
                            entry.first.may_match_exact(ck)) {
                            add_sp_origins(entry.second);
                        }
                    }
                    add_unique_container_key(out, make_default_smart_ptr_pointee_key(ck));
                }
            } else {
                add_unique_container_key(out, make_default_smart_ptr_pointee_key(ck));
                for (const auto& entry : st.smart_ptr_pointees) {
                    if (ck.may_match_exact(entry.first)) {
                        add_sp_origins(entry.second);
                    }
                }
            }
        }
    }

    static bool another_shared_ptr_must_own(const ContainerKey& pointee,
                                            const ContainerKeyList& excluded_owners,
                                            const CfgState& st) {
        for (const auto& entry : st.smart_ptr_pointees) {
            if (!entry.second.is_shared) continue;
            bool owns = false;
            if (is_exact_container_key(entry.first)) {
                owns = entry.second.is_must_owning(pointee);
            } else {
                owns = llvm::is_contained(entry.second.guaranteed_shared_keys, pointee);
            }
            if (!owns) continue;
            bool excluded = false;
            for (const ContainerKey& ex : excluded_owners) {
                if (ex == entry.first) {
                    excluded = true;
                    break;
                }
            }
            if (!excluded) return true;
        }
        return false;
    }

    static void invalidate_smart_ptr_pointees(const ContainerKeyList& pointees,
                                              bool is_shared,
                                              const ContainerKeyList& excluded_owners,
                                              CfgState& st,
                                              InvalidationKind kind = InvalidationKind::All) {
        if (kind == InvalidationKind::None) return;
        for (const ContainerKey& p : pointees) {
            if (is_shared && another_shared_ptr_must_own(p, excluded_owners, st)) {
                continue;
            }
            st.invalidate_container(p, kind);
        }
    }

    static void detach_smart_ptr_owners(const ContainerKeyList& owner_cks,
                                        bool owner_may_be_unknown,
                                        bool is_shared,
                                        CfgState& st) {
        if (owner_cks.empty()) return;
        if (is_exact_single_container_key(owner_cks) && !owner_may_be_unknown) {
            set_smart_ptr_pointee_exact(owner_cks[0], SmartPtrPointeeState::make_empty(is_shared),
                                        st);
            return;
        }
        const SmartPtrPointeeState empty_state = SmartPtrPointeeState::make_empty(is_shared);
        for (const ContainerKey& ck : owner_cks) {
            weak_join_smart_ptr_pointee(ck, empty_state, st);
        }
    }

    static void assign_smart_ptr_owners(const ContainerKeyList& owner_cks,
                                        bool owner_may_be_unknown,
                                        const SmartPtrPointeeState& incoming,
                                        CfgState& st) {
        if (owner_cks.empty()) return;
        if (is_exact_single_container_key(owner_cks) && !owner_may_be_unknown) {
            set_smart_ptr_pointee_exact(owner_cks[0], incoming, st);
            return;
        }
        for (const ContainerKey& ck : owner_cks) {
            weak_join_smart_ptr_pointee(ck, incoming, st);
        }
    }

    void extract_raw_ptr_pointee_keys(const Expr* e,
                                      const CfgState& st,
                                      SmartPtrPointeeState& out) const {
        while (e) {
            e = strip_transparent(e);
            if (!e) return;
            if (const auto* cast = dyn_cast<CastExpr>(e)) {
                switch (cast->getCastKind()) {
                    case CK_LValueToRValue:
                    case CK_NoOp:
                    case CK_DerivedToBase:
                    case CK_UncheckedDerivedToBase:
                    case CK_BaseToDerived:
                    case CK_AddressSpaceConversion:
                    case CK_BitCast:
                        e = cast->getSubExpr();
                        continue;
                    default:
                        return;
                }
            }
            break;
        }
        if (!e) return;

        if (const auto ep = st.expr_pointees.find(e); ep != st.expr_pointees.end()) {
            out.join_from(ep->second);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            extract_raw_ptr_pointee_keys(cond->getTrueExpr(), st, out);
            extract_raw_ptr_pointee_keys(cond->getFalseExpr(), st, out);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_raw_ptr_pointee_keys(bo->getRHS(), st, out);
                return;
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (call->getNumArgs() == 1 &&
                (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call) ||
                 is_std_to_address_call(call))) {
                extract_raw_ptr_pointee_keys(call->getArg(0), st, out);
                return;
            }
        }

        TrackedKeySet ptr_keys;
        extract_container_ptr_keys(e, st, ptr_keys);
        for (const ContainerKey& ck : ptr_keys.keys) {
            if (ck.steps.size() >= 2 &&
                ck.steps.back().kind == ContainerStep::Kind::WildcardElem &&
                !ck.steps.back().is_indirect) {
                ContainerKey parent = ck;
                parent.steps.pop_back();
                if (is_smart_ptr_pointee_key(parent)) {
                    add_unique_container_key(out.keys, parent);
                    continue;
                }
            }
            if (is_smart_ptr_pointee_key(ck)) {
                add_unique_container_key(out.keys, ck);
            }
        }

        ContainerKeyList origins;
        extract_alias_origins(e, st, origins, false);
        for (const ContainerKey& o : origins) {
            if (is_smart_ptr_pointee_key(o)) {
                add_unique_container_key(out.keys, o);
            }
        }
    }

    bool dynamic_pointer_cast_may_fail(const CallExpr* call,
                                       const SmartPtrPointeeState& state) const {
        if (!call || call->getNumArgs() < 1 || state.has_stored_alias) return true;
        auto extract_shared_ptr_elem = [](QualType qt) -> QualType {
            qt = qt.getNonReferenceType().getCanonicalType();
            const auto* cts =
                dyn_cast_or_null<ClassTemplateSpecializationDecl>(qt->getAsCXXRecordDecl());
            if (!cts || cts->getTemplateArgs().size() < 1 ||
                cts->getTemplateArgs()[0].getKind() != TemplateArgument::Type) {
                return QualType();
            }
            return cts->getTemplateArgs()[0].getAsType().getCanonicalType();
        };
        const QualType dst_elem = extract_shared_ptr_elem(call->getType());
        const QualType src_elem = extract_shared_ptr_elem(call->getArg(0)->getType());
        if (dst_elem.isNull() || src_elem.isNull() || dst_elem->isArrayType() ||
            src_elem->isArrayType() || dst_elem->isVoidType() || src_elem->isVoidType()) {
            return true;
        }
        const QualType dst_unqual = dst_elem.getUnqualifiedType();
        const QualType src_unqual = src_elem.getUnqualifiedType();
        if (src_unqual == dst_unqual) return false;
        const CXXRecordDecl* src_rd = src_unqual->getAsCXXRecordDecl();
        const CXXRecordDecl* dst_rd = dst_unqual->getAsCXXRecordDecl();
        if (!src_rd || !dst_rd || !src_rd->hasDefinition() || !dst_rd->hasDefinition()) {
            return true;
        }
        CXXBasePaths paths(/*FindAmbiguities=*/true, /*RecordPaths=*/true,
                           /*DetectVirtual=*/false);
        if (!src_rd->isDerivedFrom(dst_rd, paths) ||
            paths.isAmbiguous(context.getCanonicalType(dst_unqual))) {
            return true;
        }
        for (const CXXBasePath& path : paths) {
            if (path.Access != AS_public) return true;
        }
        return false;
    }

    SmartPtrPointeeState extract_smart_ptr_value_pointees(
        const Expr* e,
        bool is_shared,
        const void* fallback_site,
        CfgState& st,
        ContainerKeyList* src_cks_out = nullptr,
        bool* src_may_be_unknown_out = nullptr,
        bool materialize_src_if_shared = false) const {
        if (e) {
            if (const auto ep = st.expr_pointees.find(e); ep != st.expr_pointees.end()) {
                SmartPtrPointeeState res = ep->second;
                res.is_shared = is_shared;
                return res;
            }
        }

        const Expr* unwrapped = strip_smart_ptr_value_wrappers(e);
        if (!unwrapped) {
            SmartPtrPointeeState s =
                SmartPtrPointeeState::make_single(make_alloc_site_key(fallback_site), is_shared);
            s.may_be_unknown = true;
            return s;
        }

        const QualType ty = unwrapped->getType().getNonReferenceType().getCanonicalType();
        if (ty->isNullPtrType() ||
            unwrapped->isNullPointerConstant(context, Expr::NPC_ValueDependentIsNull)) {
            return SmartPtrPointeeState::make_empty(is_shared);
        }

        if (const auto ep = st.expr_pointees.find(unwrapped); ep != st.expr_pointees.end()) {
            SmartPtrPointeeState res = ep->second;
            res.is_shared = is_shared;
            return res;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(unwrapped)) {
            ContainerKeyList t_src;
            ContainerKeyList f_src;
            bool t_unk = false;
            bool f_unk = false;
            SmartPtrPointeeState t = extract_smart_ptr_value_pointees(
                cond->getTrueExpr(), is_shared, cond->getTrueExpr(), st,
                src_cks_out ? &t_src : nullptr, src_may_be_unknown_out ? &t_unk : nullptr,
                materialize_src_if_shared);
            SmartPtrPointeeState f = extract_smart_ptr_value_pointees(
                cond->getFalseExpr(), is_shared, cond->getFalseExpr(), st,
                src_cks_out ? &f_src : nullptr, src_may_be_unknown_out ? &f_unk : nullptr,
                materialize_src_if_shared);
            t.join_from(f);
            if (src_cks_out) {
                for (const ContainerKey& ck : t_src) add_unique_container_key(*src_cks_out, ck);
                for (const ContainerKey& ck : f_src) add_unique_container_key(*src_cks_out, ck);
            }
            if (src_may_be_unknown_out && (!t_src.empty() || !f_src.empty() || t_unk || f_unk)) {
                *src_may_be_unknown_out = true;
            }
            return t;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(unwrapped)) {
            if (bo->getOpcode() == BO_Comma) {
                return extract_smart_ptr_value_pointees(
                    bo->getRHS(), is_shared, fallback_site, st, src_cks_out,
                    src_may_be_unknown_out, materialize_src_if_shared);
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(unwrapped)) {
            if (call->getNumArgs() == 1 && is_std_identity_ref_call(call)) {
                return extract_smart_ptr_value_pointees(
                    call->getArg(0), is_shared, fallback_site, st, src_cks_out,
                    src_may_be_unknown_out, materialize_src_if_shared);
            }
            bool is_dynamic = false;
            if (is_std_shared_ptr_cast_call(call, &is_dynamic)) {
                SmartPtrPointeeState res = extract_smart_ptr_value_pointees(
                    call->getArg(0), is_shared, fallback_site, st,
                    /*src_cks_out=*/nullptr, /*src_may_be_unknown_out=*/nullptr,
                    materialize_src_if_shared);
                if (is_dynamic && dynamic_pointer_cast_may_fail(call, res)) {
                    res.may_be_empty = true;
                    res.guaranteed_shared_keys.clear();
                }
                return res;
            }
        }

        if (is_std_owning_smart_ptr_record(ty->getAsCXXRecordDecl())) {
            ContainerKeyList src_cks;
            extract_container_keys(unwrapped, st, src_cks);
            if (!src_cks.empty()) {
                const bool src_unk = expr_container_may_be_unknown(unwrapped, st);
                if (materialize_src_if_shared && is_exact_single_container_key(src_cks) &&
                    !src_unk && !find_smart_ptr_pointee(src_cks[0], st)) {
                    set_smart_ptr_pointee_exact(
                        src_cks[0],
                        SmartPtrPointeeState::make_single(
                            make_default_smart_ptr_pointee_key(src_cks[0]), /*shared=*/true),
                        st);
                }
                if (src_cks_out) {
                    for (const ContainerKey& ck : src_cks) {
                        add_unique_container_key(*src_cks_out, ck);
                    }
                }
                if (src_may_be_unknown_out && src_unk) {
                    *src_may_be_unknown_out = true;
                }
                return resolve_smart_ptr_pointee_state(src_cks, src_unk, is_shared, st);
            }
        }

        const void* site = fallback_site ? fallback_site : static_cast<const void*>(unwrapped);
        return SmartPtrPointeeState::make_single(make_alloc_site_key(site), is_shared);
    }

    void handle_smart_ptr_assignment(const Expr* lhs,
                                     const Expr* rhs,
                                     const CXXMethodDecl* assign_md,
                                     const ContainerKeyList& lhs_cks,
                                     bool is_arrow_lhs,
                                     bool lhs_is_shared,
                                     CfgState& st) const {
        (void)is_arrow_lhs;
        const unsigned assign_rhs_pidx =
            (assign_md && assign_md->isExplicitObjectMemberFunction()) ? 1u : 0u;
        const bool is_move_assign =
            assign_md &&
            (assign_md->isMoveAssignmentOperator() ||
             (assign_md->getNumParams() > assign_rhs_pidx &&
              assign_md->getParamDecl(assign_rhs_pidx)->getType()->isRValueReferenceType() &&
              !assign_md->getParamDecl(assign_rhs_pidx)
                   ->getType()
                   .getNonReferenceType()
                   .isConstQualified()));

        ContainerKeyList old_lhs_pointees;
        resolve_smart_ptr_pointee_keys(lhs_cks, st, old_lhs_pointees);

        ContainerKeyList rhs_src_cks;
        bool rhs_src_may_unknown = false;
        SmartPtrPointeeState rhs_state = extract_smart_ptr_value_pointees(
            rhs, lhs_is_shared, rhs, st, &rhs_src_cks, &rhs_src_may_unknown,
            /*materialize_src_if_shared=*/!is_move_assign && lhs_is_shared);

        const bool lhs_may_unknown = expr_container_may_be_unknown(lhs, st);
        if (!lhs_may_unknown && !rhs_src_may_unknown &&
            is_same_single_exact_container(lhs_cks, rhs_src_cks)) {
            return;
        }

        if (is_move_assign && !rhs_src_cks.empty()) {
            const CXXRecordDecl* rhs_rd = unwrapped_receiver_record(rhs, false);
            const bool rhs_is_shared = is_std_shared_ptr_record(rhs_rd);
            detach_smart_ptr_owners(rhs_src_cks, rhs_src_may_unknown, rhs_is_shared, st);
        }

        assign_smart_ptr_owners(lhs_cks, lhs_may_unknown, rhs_state, st);

        const bool lhs_strong = is_exact_single_container_key(lhs_cks) && !lhs_may_unknown;
        const ContainerKeyList empty_excl;
        invalidate_smart_ptr_pointees(old_lhs_pointees, lhs_is_shared,
                                      lhs_strong ? empty_excl : lhs_cks, st);
    }

    void transfer_swap_smart_ptr_pointees(const ContainerKeyList& cks0,
                                          bool may_unknown0,
                                          const ContainerKeyList& cks1,
                                          bool may_unknown1,
                                          bool is_shared,
                                          CfgState& st) const {
        if (cks0.empty() && cks1.empty()) return;
        if (!may_unknown0 && !may_unknown1 && is_same_single_exact_container(cks0, cks1)) return;
        const SmartPtrPointeeState p0 =
            resolve_smart_ptr_pointee_state(cks0, may_unknown0, is_shared, st);
        const SmartPtrPointeeState p1 =
            resolve_smart_ptr_pointee_state(cks1, may_unknown1, is_shared, st);
        assign_smart_ptr_owners(cks0, may_unknown0, p1, st);
        assign_smart_ptr_owners(cks1, may_unknown1, p0, st);
    }

    static SmartPtrPointeeState normalize_weak_ptr_state(SmartPtrPointeeState s) {
        s.is_shared = true;
        s.may_be_empty = true;
        s.guaranteed_shared_keys.clear();
        return s;
    }

    static const SmartPtrPointeeState* find_weak_ptr_pointee(const ContainerKey& ck,
                                                             const CfgState& st) {
        for (const auto& entry : st.weak_ptr_pointees) {
            if (entry.first == ck) return &entry.second;
        }
        return nullptr;
    }

    static SmartPtrPointeeState* find_weak_ptr_pointee_mut(const ContainerKey& ck, CfgState& st) {
        for (auto& entry : st.weak_ptr_pointees) {
            if (entry.first == ck) return &entry.second;
        }
        return nullptr;
    }

    static void set_weak_ptr_pointee_exact(const ContainerKey& ck,
                                           const SmartPtrPointeeState& val,
                                           CfgState& st) {
        SmartPtrPointeeState norm = normalize_weak_ptr_state(val);
        if (auto* existing = find_weak_ptr_pointee_mut(ck, st)) {
            *existing = std::move(norm);
            return;
        }
        st.weak_ptr_pointees.emplace_back(ck, std::move(norm));
    }

    static void weak_join_weak_ptr_pointee(const ContainerKey& ck,
                                           const SmartPtrPointeeState& incoming,
                                           CfgState& st) {
        SmartPtrPointeeState norm = normalize_weak_ptr_state(incoming);
        if (is_exact_container_key(ck)) {
            if (auto* existing = find_weak_ptr_pointee_mut(ck, st)) {
                existing->join_from(norm);
            } else {
                st.weak_ptr_pointees.emplace_back(ck, std::move(norm));
            }
            return;
        }
        bool matched_exact_ck = false;
        for (auto& entry : st.weak_ptr_pointees) {
            if (ck.may_match_exact(entry.first)) {
                entry.second.join_from(norm);
                if (entry.first == ck) matched_exact_ck = true;
            }
        }
        if (!matched_exact_ck) {
            st.weak_ptr_pointees.emplace_back(ck, std::move(norm));
        }
    }

    static void detach_weak_ptr_owners(const ContainerKeyList& cks,
                                       bool may_unknown,
                                       CfgState& st) {
        if (cks.empty()) return;
        const SmartPtrPointeeState empty_state = SmartPtrPointeeState::make_empty(/*shared=*/true);
        if (is_exact_single_container_key(cks) && !may_unknown) {
            set_weak_ptr_pointee_exact(cks[0], empty_state, st);
            return;
        }
        for (const ContainerKey& ck : cks) {
            weak_join_weak_ptr_pointee(ck, empty_state, st);
        }
    }

    static void assign_weak_ptr_owners(const ContainerKeyList& cks,
                                       bool may_unknown,
                                       const SmartPtrPointeeState& incoming,
                                       CfgState& st) {
        if (cks.empty()) return;
        const SmartPtrPointeeState norm = normalize_weak_ptr_state(incoming);
        if (is_exact_single_container_key(cks) && !may_unknown) {
            set_weak_ptr_pointee_exact(cks[0], norm, st);
            return;
        }
        for (const ContainerKey& ck : cks) {
            weak_join_weak_ptr_pointee(ck, norm, st);
        }
    }

    static SmartPtrPointeeState resolve_weak_ptr_pointee_state(const ContainerKeyList& cks,
                                                               bool may_unknown,
                                                               const CfgState& st) {
        SmartPtrPointeeState out = SmartPtrPointeeState::make_empty(/*shared=*/true);
        if (cks.empty()) {
            out.may_be_unknown = true;
            return out;
        }
        bool any = false;
        for (const ContainerKey& ck : cks) {
            if (is_exact_container_key(ck)) {
                if (const SmartPtrPointeeState* wp = find_weak_ptr_pointee(ck, st)) {
                    if (!any) {
                        out = *wp;
                        any = true;
                    } else {
                        out.join_from(*wp);
                    }
                } else {
                    bool matched_wildcard = false;
                    for (const auto& entry : st.weak_ptr_pointees) {
                        if (!is_exact_container_key(entry.first) &&
                            entry.first.may_match_exact(ck)) {
                            matched_wildcard = true;
                            if (!any) {
                                out = entry.second;
                                any = true;
                            } else {
                                out.join_from(entry.second);
                            }
                        }
                    }
                    // Untracked member/global weak_ptr (local weak_ptrs are explicitly recorded on
                    // declaration): synthesize a consistent default observed identity keyed by `ck`
                    // so repeated `lock()` calls on the same untracked weak_ptr share identity
                    // without aliasing any unrelated local `shared_ptr`.
                    const auto* vd = dyn_cast_or_null<VarDecl>(ck.base);
                    const bool is_untracked_nonlocal =
                        !vd || !vd->hasLocalStorage() || isa<ParmVarDecl>(vd) ||
                        !ck.steps.empty();
                    if (!matched_wildcard && is_untracked_nonlocal) {
                        SmartPtrPointeeState def_wp = SmartPtrPointeeState::make_single(
                            make_default_smart_ptr_pointee_key(ck), /*shared=*/true);
                        def_wp.may_be_empty = true;
                        if (!any) {
                            out = std::move(def_wp);
                            any = true;
                        } else {
                            out.join_from(def_wp);
                        }
                    }
                }
            } else {
                for (const auto& entry : st.weak_ptr_pointees) {
                    if (ck.may_match_exact(entry.first)) {
                        if (!any) {
                            out = entry.second;
                            any = true;
                        } else {
                            out.join_from(entry.second);
                        }
                    }
                }
                out.may_be_unknown = true;
            }
        }
        if (may_unknown) out.may_be_unknown = true;
        return normalize_weak_ptr_state(std::move(out));
    }

    SmartPtrPointeeState extract_weak_ptr_value_pointees(
        const Expr* e,
        CfgState& st,
        ContainerKeyList* src_cks_out = nullptr,
        bool* src_may_be_unknown_out = nullptr) const {
        if (e) {
            if (const auto ep = st.weak_expr_pointees.find(e);
                ep != st.weak_expr_pointees.end()) {
                return normalize_weak_ptr_state(ep->second);
            }
        }
        const Expr* unwrapped = strip_smart_ptr_value_wrappers(e);
        if (!unwrapped) {
            return SmartPtrPointeeState::make_empty(/*shared=*/true);
        }
        if (const auto ep = st.weak_expr_pointees.find(unwrapped);
            ep != st.weak_expr_pointees.end()) {
            return normalize_weak_ptr_state(ep->second);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(unwrapped)) {
            ContainerKeyList t_src;
            ContainerKeyList f_src;
            bool t_unk = false;
            bool f_unk = false;
            SmartPtrPointeeState t = extract_weak_ptr_value_pointees(
                cond->getTrueExpr(), st, src_cks_out ? &t_src : nullptr,
                src_may_be_unknown_out ? &t_unk : nullptr);
            SmartPtrPointeeState f = extract_weak_ptr_value_pointees(
                cond->getFalseExpr(), st, src_cks_out ? &f_src : nullptr,
                src_may_be_unknown_out ? &f_unk : nullptr);
            t.join_from(f);
            if (src_cks_out) {
                for (const ContainerKey& ck : t_src) add_unique_container_key(*src_cks_out, ck);
                for (const ContainerKey& ck : f_src) add_unique_container_key(*src_cks_out, ck);
            }
            if (src_may_be_unknown_out && (!t_src.empty() || !f_src.empty() || t_unk || f_unk)) {
                *src_may_be_unknown_out = true;
            }
            return normalize_weak_ptr_state(std::move(t));
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(unwrapped)) {
            if (bo->getOpcode() == BO_Comma) {
                return extract_weak_ptr_value_pointees(bo->getRHS(), st, src_cks_out,
                                                       src_may_be_unknown_out);
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(unwrapped)) {
            if (call->getNumArgs() == 1 && is_std_identity_ref_call(call)) {
                return extract_weak_ptr_value_pointees(call->getArg(0), st, src_cks_out,
                                                       src_may_be_unknown_out);
            }
        }
        const QualType ty = unwrapped->getType().getNonReferenceType().getCanonicalType();
        const CXXRecordDecl* rd = ty.isNull() ? nullptr : ty->getAsCXXRecordDecl();
        if (is_std_shared_ptr_record(rd)) {
            SmartPtrPointeeState sp = extract_smart_ptr_value_pointees(
                unwrapped, /*is_shared=*/true, unwrapped, st, nullptr, nullptr,
                /*materialize_src_if_shared=*/true);
            return normalize_weak_ptr_state(std::move(sp));
        }
        if (is_std_weak_ptr_record(rd)) {
            ContainerKeyList src_cks;
            extract_container_keys(unwrapped, st, src_cks);
            if (!src_cks.empty()) {
                const bool src_unk = expr_container_may_be_unknown(unwrapped, st);
                if (src_cks_out) {
                    for (const ContainerKey& ck : src_cks) {
                        add_unique_container_key(*src_cks_out, ck);
                    }
                }
                if (src_may_be_unknown_out && src_unk) {
                    *src_may_be_unknown_out = true;
                }
                return resolve_weak_ptr_pointee_state(src_cks, src_unk, st);
            }
        }
        return SmartPtrPointeeState::make_empty(/*shared=*/true);
    }

    void handle_weak_ptr_assignment(const Expr* lhs,
                                    const Expr* rhs,
                                    const CXXMethodDecl* assign_md,
                                    const ContainerKeyList& lhs_cks,
                                    CfgState& st) const {
        const unsigned assign_rhs_pidx =
            (assign_md && assign_md->isExplicitObjectMemberFunction()) ? 1u : 0u;
        const bool is_move_assign =
            assign_md &&
            (assign_md->isMoveAssignmentOperator() ||
             (assign_md->getNumParams() > assign_rhs_pidx &&
              assign_md->getParamDecl(assign_rhs_pidx)->getType()->isRValueReferenceType() &&
              !assign_md->getParamDecl(assign_rhs_pidx)
                   ->getType()
                   .getNonReferenceType()
                   .isConstQualified()));

        ContainerKeyList rhs_src_cks;
        bool rhs_src_may_unknown = false;
        SmartPtrPointeeState rhs_state =
            extract_weak_ptr_value_pointees(rhs, st, &rhs_src_cks, &rhs_src_may_unknown);

        const bool lhs_may_unknown = expr_container_may_be_unknown(lhs, st);
        if (!lhs_may_unknown && !rhs_src_may_unknown &&
            is_same_single_exact_container(lhs_cks, rhs_src_cks)) {
            return;
        }
        if (is_move_assign && !rhs_src_cks.empty()) {
            detach_weak_ptr_owners(rhs_src_cks, rhs_src_may_unknown, st);
        }
        assign_weak_ptr_owners(lhs_cks, lhs_may_unknown, rhs_state, st);
    }

    void transfer_swap_weak_ptr_pointees(const ContainerKeyList& cks0,
                                         bool may_unknown0,
                                         const ContainerKeyList& cks1,
                                         bool may_unknown1,
                                         CfgState& st) const {
        if (cks0.empty() && cks1.empty()) return;
        if (!may_unknown0 && !may_unknown1 && is_same_single_exact_container(cks0, cks1)) return;
        const SmartPtrPointeeState p0 = resolve_weak_ptr_pointee_state(cks0, may_unknown0, st);
        const SmartPtrPointeeState p1 = resolve_weak_ptr_pointee_state(cks1, may_unknown1, st);
        assign_weak_ptr_owners(cks0, may_unknown0, p1, st);
        assign_weak_ptr_owners(cks1, may_unknown1, p0, st);
    }

    static bool container_direct_weak_ptr_elem(const CXXRecordDecl* rd) {
        if (!rd || !rd->isInStdNamespace() || !rd->getIdentifier()) return false;
        const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rd);
        if (!cts) return false;
        const TemplateArgumentList& targs = cts->getTemplateArgs();
        const llvm::StringRef name = rd->getName();
        unsigned elem_arg_idx = 0;
        if (name == "map" || name == "multimap" || name == "unordered_map" ||
            name == "unordered_multimap" || name == "flat_map" || name == "flat_multimap") {
            elem_arg_idx = 1;
        } else if (name == "vector" || name == "deque" || name == "list" ||
                   name == "forward_list" || name == "set" || name == "multiset" ||
                   name == "unordered_set" || name == "unordered_multiset" ||
                   name == "flat_set" || name == "flat_multiset" || name == "array" ||
                   name == "stack" || name == "queue" || name == "priority_queue" ||
                   name == "optional") {
            elem_arg_idx = 0;
        } else {
            return false;
        }
        if (targs.size() <= elem_arg_idx ||
            targs[elem_arg_idx].getKind() != TemplateArgument::Type) {
            return false;
        }
        const QualType ety =
            targs[elem_arg_idx].getAsType().getNonReferenceType().getCanonicalType();
        return !ety.isNull() && is_std_weak_ptr_record(ety->getAsCXXRecordDecl());
    }

    static void store_container_elem_weak_ptrs(const ContainerKeyList& obj_cks,
                                               bool obj_may_unknown,
                                               const SmartPtrPointeeState& state,
                                               CfgState& st) {
        if (obj_cks.empty()) return;
        const SmartPtrPointeeState norm = normalize_weak_ptr_state(state);
        for (const ContainerKey& ck : obj_cks) {
            if (ck.steps.size() >= kMaxContainerPathDepth) continue;
            ContainerKey wild_ck = ck;
            wild_ck.steps.push_back(ContainerStep::make_wildcard(/*indirect=*/false));
            weak_join_weak_ptr_pointee(wild_ck, norm, st);
        }
        (void)obj_may_unknown;
    }

    static void clear_container_elem_weak_ptrs(const ContainerKeyList& obj_cks,
                                               bool obj_may_unknown,
                                               bool whole_container,
                                               CfgState& st) {
        if (obj_cks.empty()) return;
        if (whole_container && is_exact_single_container_key(obj_cks) && !obj_may_unknown) {
            const ContainerKey& root = obj_cks[0];
            st.weak_ptr_pointees.erase(
                std::remove_if(st.weak_ptr_pointees.begin(), st.weak_ptr_pointees.end(),
                               [&](const std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                                   return entry.first.steps.size() > root.steps.size() &&
                                          root.is_prefix_of(entry.first);
                               }),
                st.weak_ptr_pointees.end());
        }
    }

    static void relocate_weak_ptr_subtrees(const ContainerKeyList& src_cks,
                                           bool src_may_unknown,
                                           const ContainerKeyList& dst_cks,
                                           bool dst_may_unknown,
                                           bool move_src,
                                           CfgState& st) {
        if (src_cks.empty() || dst_cks.empty()) return;
        if (!src_may_unknown && !dst_may_unknown &&
            is_same_single_exact_container(src_cks, dst_cks)) {
            return;
        }
        auto matches_src = [&](const ContainerKey& k) {
            for (const ContainerKey& sk : src_cks) {
                if (k.steps.size() > sk.steps.size() && sk.is_prefix_of(k)) return true;
            }
            return false;
        };
        llvm::SmallVector<std::pair<ContainerKey, SmartPtrPointeeState>, 4> collected;
        const bool detach_src =
            move_src && is_exact_single_container_key(src_cks) && !src_may_unknown;
        if (detach_src) {
            st.weak_ptr_pointees.erase(
                std::remove_if(st.weak_ptr_pointees.begin(), st.weak_ptr_pointees.end(),
                               [&](const std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                                   if (!matches_src(entry.first)) return false;
                                   collected.push_back(entry);
                                   return true;
                               }),
                st.weak_ptr_pointees.end());
        } else {
            for (const auto& entry : st.weak_ptr_pointees) {
                if (matches_src(entry.first)) collected.push_back(entry);
            }
        }
        const bool exact_dst = is_exact_single_container_key(dst_cks) && !dst_may_unknown;
        for (const auto& entry : collected) {
            const ContainerKey* matched_sk = nullptr;
            for (const ContainerKey& sk : src_cks) {
                if (entry.first.steps.size() > sk.steps.size() && sk.is_prefix_of(entry.first)) {
                    matched_sk = &sk;
                    break;
                }
            }
            if (!matched_sk) continue;
            for (const ContainerKey& dk : dst_cks) {
                const ContainerKey reloc =
                    CfgState::relocate_container_key(entry.first, *matched_sk, dk, false);
                if (exact_dst && is_exact_container_key(reloc)) {
                    set_weak_ptr_pointee_exact(reloc, entry.second, st);
                } else {
                    weak_join_weak_ptr_pointee(reloc, entry.second, st);
                }
            }
        }
    }

    static void swap_container_weak_ptr_subtrees(const ContainerKeyList& cks0,
                                                 bool may_unknown0,
                                                 const ContainerKeyList& cks1,
                                                 bool may_unknown1,
                                                 CfgState& st) {
        if (cks0.empty() || cks1.empty()) return;
        if (!may_unknown0 && !may_unknown1 && is_same_single_exact_container(cks0, cks1)) return;
        auto collect_sub = [&](const ContainerKeyList& roots, bool exact_root) {
            llvm::SmallVector<std::pair<ContainerKey, SmartPtrPointeeState>, 4> sub;
            auto matches = [&](const ContainerKey& k) {
                for (const ContainerKey& rk : roots) {
                    if (k.steps.size() > rk.steps.size() && rk.is_prefix_of(k)) return true;
                }
                return false;
            };
            if (exact_root) {
                st.weak_ptr_pointees.erase(
                    std::remove_if(st.weak_ptr_pointees.begin(), st.weak_ptr_pointees.end(),
                                   [&](const std::pair<ContainerKey, SmartPtrPointeeState>& e) {
                                       if (!matches(e.first)) return false;
                                       sub.push_back(e);
                                       return true;
                                   }),
                    st.weak_ptr_pointees.end());
            } else {
                for (const auto& e : st.weak_ptr_pointees) {
                    if (matches(e.first)) sub.push_back(e);
                }
            }
            return sub;
        };
        const bool exact0 = is_exact_single_container_key(cks0) && !may_unknown0;
        const bool exact1 = is_exact_single_container_key(cks1) && !may_unknown1;
        auto sub0 = collect_sub(cks0, exact0);
        auto sub1 = collect_sub(cks1, exact1);
        auto install_sub = [&](const auto& sub, const ContainerKeyList& from_roots,
                               const ContainerKeyList& to_roots, bool exact_to) {
            for (const auto& entry : sub) {
                const ContainerKey* matched = nullptr;
                for (const ContainerKey& fk : from_roots) {
                    if (entry.first.steps.size() > fk.steps.size() &&
                        fk.is_prefix_of(entry.first)) {
                        matched = &fk;
                        break;
                    }
                }
                if (!matched) continue;
                for (const ContainerKey& tk : to_roots) {
                    const ContainerKey reloc =
                        CfgState::relocate_container_key(entry.first, *matched, tk, false);
                    if (exact_to && is_exact_container_key(reloc)) {
                        set_weak_ptr_pointee_exact(reloc, entry.second, st);
                    } else {
                        weak_join_weak_ptr_pointee(reloc, entry.second, st);
                    }
                }
            }
        };
        install_sub(sub1, cks1, cks0, exact0);
        install_sub(sub0, cks0, cks1, exact1);
    }

    void install_weak_ptr_subobjects_from_expr(const ContainerKey& dst_ck,
                                               QualType dst_ty,
                                               const Expr* init,
                                               CfgState& st,
                                               unsigned depth = 0) const {
        if (depth > 8 || dst_ck.steps.size() >= kMaxContainerPathDepth || dst_ty.isNull()) return;
        const QualType canon = dst_ty.getNonReferenceType().getCanonicalType();
        if (is_non_owning_local_storage_type(canon)) return;
        const CXXRecordDecl* rd = canon->getAsCXXRecordDecl();
        if (is_std_owning_smart_ptr_record(rd)) return;
        if (is_std_weak_ptr_record(rd)) {
            if (!init) {
                set_weak_ptr_pointee_exact(dst_ck, SmartPtrPointeeState::make_empty(/*shared=*/true),
                                           st);
                return;
            }
            SmartPtrPointeeState state = extract_weak_ptr_value_pointees(init, st);
            set_weak_ptr_pointee_exact(dst_ck, state, st);
            return;
        }
        if (!init) return;
        const Expr* stripped = strip_smart_ptr_value_wrappers(init);
        if (!stripped) return;

        if (const auto* le = dyn_cast<LambdaExpr>(stripped)) {
            for_each_lambda_by_value_capture(
                le, [&](const FieldDecl* fd, const LambdaCapture&, const Expr* cap_init) {
                    if (dst_ck.steps.size() >= kMaxContainerPathDepth) return;
                    ContainerKey field_ck = dst_ck;
                    field_ck.steps.push_back(make_member_container_step(fd));
                    install_weak_ptr_subobjects_from_expr(field_ck, fd->getType(), cap_init, st,
                                                          depth + 1);
                });
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(stripped)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* crd = cd ? cd->getParent() : nullptr;
            const bool is_same_type_copy_or_move =
                cd && ctor->getNumArgs() >= 1 && ctor->getArg(0) &&
                !isa<CXXDefaultArgExpr>(ctor->getArg(0)) &&
                (cd->isCopyOrMoveConstructor() ||
                 (cd->getNumParams() >= 1 &&
                  cd->getParamDecl(0)->getType().getNonReferenceType().getCanonicalType() ==
                      canon));
            if (crd && crd->isInStdNamespace() && crd->getIdentifier() &&
                (crd->getName() == "pair" || crd->getName() == "tuple") &&
                !is_same_type_copy_or_move) {
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const Expr* arg_i = ctor->getArg(i);
                    if (!arg_i || tuple_type_element_is_reference(canon, i)) continue;
                    if (dst_ck.steps.size() >= kMaxContainerPathDepth) continue;
                    ContainerKey elem_ck = dst_ck;
                    elem_ck.steps.push_back(ContainerStep::make_index(i));
                    QualType elem_ty = extract_tuple_type_element_type(canon, i);
                    if (elem_ty.isNull()) elem_ty = arg_i->getType().getNonReferenceType();
                    install_weak_ptr_subobjects_from_expr(elem_ck, elem_ty, arg_i, st, depth + 1);
                }
                return;
            }
            if (is_same_type_copy_or_move) {
                const ParmVarDecl* p0 = cd->getNumParams() >= 1 ? cd->getParamDecl(0) : nullptr;
                const bool moves_src =
                    cd->isMoveConstructor() ||
                    (p0 && p0->getType()->isRValueReferenceType() &&
                     !p0->getType().getNonReferenceType().isConstQualified());
                const Expr* src_arg = strip_smart_ptr_value_wrappers(ctor->getArg(0));
                if (const auto* sc = dyn_cast_or_null<CallExpr>(src_arg)) {
                    if (sc->getNumArgs() == 1 && is_std_identity_ref_call(sc)) {
                        src_arg = strip_smart_ptr_value_wrappers(sc->getArg(0));
                    }
                }
                if (src_arg) {
                    if (isa<LambdaExpr>(src_arg) || isa<InitListExpr>(src_arg)) {
                        install_weak_ptr_subobjects_from_expr(dst_ck, canon, src_arg, st,
                                                              depth + 1);
                        return;
                    }
                    ContainerKeyList src_cks;
                    extract_container_keys(src_arg, st, src_cks);
                    if (!src_cks.empty()) {
                        const ContainerKeyList dst_cks{dst_ck};
                        relocate_weak_ptr_subtrees(src_cks, expr_container_may_be_unknown(src_arg, st),
                                                   dst_cks, /*dst_may_unknown=*/false, moves_src,
                                                   st);
                        return;
                    }
                }
            }
            if (container_direct_weak_ptr_elem(crd)) {
                const ContainerKeyList dst_cks{dst_ck};
                auto collect_weak_arg = [&](auto& self, const Expr* ca) -> void {
                    if (!ca || isa<CXXDefaultArgExpr>(ca)) return;
                    const Expr* u = strip_smart_ptr_value_wrappers(ca);
                    if (!u) return;
                    if (const auto* sile = dyn_cast<CXXStdInitializerListExpr>(u)) {
                        self(self, sile->getSubExpr());
                        return;
                    }
                    if (const auto* ile = dyn_cast<InitListExpr>(u)) {
                        for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                            self(self, ile->getInit(i));
                        }
                        return;
                    }
                    const QualType uty = u->getType().getNonReferenceType().getCanonicalType();
                    const CXXRecordDecl* urd = uty.isNull() ? nullptr : uty->getAsCXXRecordDecl();
                    if (is_std_weak_ptr_record(urd) || is_std_shared_ptr_record(urd)) {
                        store_container_elem_weak_ptrs(dst_cks, false,
                                                       extract_weak_ptr_value_pointees(ca, st), st);
                    }
                };
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    collect_weak_arg(collect_weak_arg, ctor->getArg(i));
                }
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(stripped)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                (callee->getName() == "make_pair" || callee->getName() == "make_tuple")) {
                for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                    const Expr* arg_i = call->getArg(i);
                    if (!arg_i || tuple_type_element_is_reference(canon, i)) continue;
                    if (dst_ck.steps.size() >= kMaxContainerPathDepth) continue;
                    ContainerKey elem_ck = dst_ck;
                    elem_ck.steps.push_back(ContainerStep::make_index(i));
                    QualType elem_ty = extract_tuple_type_element_type(canon, i);
                    if (elem_ty.isNull()) elem_ty = arg_i->getType().getNonReferenceType();
                    install_weak_ptr_subobjects_from_expr(elem_ck, elem_ty, arg_i, st, depth + 1);
                }
                return;
            }
        }

        if (const auto* ile = dyn_cast<InitListExpr>(stripped)) {
            if (rd && rd->hasDefinition() && !is_std_array_type(canon)) {
                unsigned idx = 0;
                for (const FieldDecl* fd : rd->fields()) {
                    if (idx >= ile->getNumInits()) break;
                    const Expr* elem_init = ile->getInit(idx++);
                    if (!fd || !elem_init || fd->getType()->isReferenceType()) continue;
                    if (dst_ck.steps.size() >= kMaxContainerPathDepth) continue;
                    ContainerKey field_ck = dst_ck;
                    field_ck.steps.push_back(make_member_container_step(fd));
                    install_weak_ptr_subobjects_from_expr(field_ck, fd->getType(), elem_init, st,
                                                          depth + 1);
                }
            } else if (is_std_array_type(canon) || canon->isArrayType()) {
                const InitListExpr* elems = ile;
                if (is_std_array_type(canon) && elems->getNumInits() == 1) {
                    if (const auto* inner =
                            dyn_cast_or_null<InitListExpr>(strip_transparent(elems->getInit(0)))) {
                        elems = inner;
                    }
                }
                for (unsigned i = 0; i < elems->getNumInits(); ++i) {
                    const Expr* elem_init = elems->getInit(i);
                    if (!elem_init) continue;
                    if (dst_ck.steps.size() >= kMaxContainerPathDepth) continue;
                    ContainerKey elem_ck = dst_ck;
                    elem_ck.steps.push_back(ContainerStep::make_index(i));
                    install_weak_ptr_subobjects_from_expr(
                        elem_ck, elem_init->getType().getNonReferenceType(), elem_init, st,
                        depth + 1);
                }
            }
        } else if (const auto* plie = dyn_cast<CXXParenListInitExpr>(stripped)) {
            const auto inits = plie->getInitExprs();
            if (rd && rd->hasDefinition() && !is_std_array_type(canon)) {
                unsigned idx = 0;
                for (const FieldDecl* fd : rd->fields()) {
                    if (idx >= inits.size()) break;
                    const Expr* elem_init = inits[idx++];
                    if (!fd || !elem_init || fd->getType()->isReferenceType()) continue;
                    if (dst_ck.steps.size() >= kMaxContainerPathDepth) continue;
                    ContainerKey field_ck = dst_ck;
                    field_ck.steps.push_back(make_member_container_step(fd));
                    install_weak_ptr_subobjects_from_expr(field_ck, fd->getType(), elem_init, st,
                                                          depth + 1);
                }
            }
        }
    }

    void record_prvalue_smart_ptr_call_pointee(const CallExpr* call, CfgState& st) const {
        if (!call || !call->isPRValue()) return;
        if (st.expr_pointees.find(call) != st.expr_pointees.end()) return;
        const QualType ret_ty = call->getType().getNonReferenceType().getCanonicalType();
        if (ret_ty.isNull()) return;
        const CXXRecordDecl* ret_rd = ret_ty->getAsCXXRecordDecl();
        if (is_std_unique_ptr_record(ret_rd)) {
            st.expr_pointees[call] =
                SmartPtrPointeeState::make_single(make_alloc_site_key(call), /*shared=*/false);
        } else if (is_std_shared_ptr_record(ret_rd) && is_std_make_shared_call(call)) {
            st.expr_pointees[call] =
                SmartPtrPointeeState::make_single(make_alloc_site_key(call), /*shared=*/true);
        }
    }

    void record_temp_smart_ptr_binding(const CXXBindTemporaryExpr* bte, CfgState& st) const {
        if (!bte) return;
        st.temp_smart_ptrs.erase(bte);
        const QualType ty = bte->getType().getNonReferenceType().getCanonicalType();
        if (ty.isNull() || is_non_owning_local_storage_type(ty)) return;
        const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
        if (is_std_weak_ptr_record(rd)) return;

        const Expr* raw_sub = bte->getSubExpr();
        const Expr* sub = strip_smart_ptr_value_wrappers(raw_sub);
        if (!sub) return;

        if (is_std_owning_smart_ptr_record(rd)) {
            const bool is_shared = is_std_shared_ptr_record(rd);
            TempSmartPtrState ts;
            ts.is_direct_smart_ptr = true;
            if (const auto ep = st.expr_pointees.find(raw_sub); ep != st.expr_pointees.end()) {
                ts.direct_state = ep->second;
                ts.direct_state.is_shared = is_shared;
            } else if (const auto ep2 = st.expr_pointees.find(sub);
                       ep2 != st.expr_pointees.end()) {
                ts.direct_state = ep2->second;
                ts.direct_state.is_shared = is_shared;
            } else if (!is_shared) {
                ts.direct_state = extract_smart_ptr_value_pointees(sub, false, bte, st);
            } else {
                // Opaque function returning `std::shared_ptr` (e.g. a cache getter) may return
                // a copy sharing ownership with an external owner; do not synthesize refcount 1.
                return;
            }
            if (!ts.empty()) {
                st.temp_smart_ptrs[bte] = std::move(ts);
            }
            return;
        }

        // Composite temporary (aggregate struct, pair/tuple, array, container, closure, wrapper)
        // holding owning smart pointer(s).
        TempSmartPtrState ts;
        auto add_expr_subobj = [&](const std::optional<ContainerStep>& step, const Expr* elem,
                                   bool elem_moved) {
            if (!elem) return;
            InsertedSmartPtrCollection col;
            collect_inserted_smart_ptr_states(elem, elem_moved, /*allow_raw_ptr_adopt=*/false,
                                              /*raw_adopt_is_shared=*/false, st, col);
            for (const auto& dk : col.composite_detach_keys) {
                set_smart_ptr_pointee_exact(dk.first, SmartPtrPointeeState::make_empty(dk.second),
                                            st);
            }
            for (SmartPtrPointeeState& sp : col.states) {
                ts.subobjects.push_back(TempSmartPtrSubobject{step, std::move(sp)});
            }
        };

        if (const auto ep = st.expr_pointees.find(raw_sub); ep != st.expr_pointees.end()) {
            ts.subobjects.push_back(TempSmartPtrSubobject{std::nullopt, ep->second});
        } else if (const auto ep2 = st.expr_pointees.find(sub); ep2 != st.expr_pointees.end()) {
            ts.subobjects.push_back(TempSmartPtrSubobject{std::nullopt, ep2->second});
        } else if (const auto* ile = dyn_cast<InitListExpr>(sub)) {
            if (rd && rd->hasDefinition() && !is_std_array_type(ty)) {
                unsigned idx = 0;
                for (const FieldDecl* fd : rd->fields()) {
                    if (idx >= ile->getNumInits()) break;
                    const Expr* elem_init = ile->getInit(idx++);
                    if (!fd || !elem_init || fd->getType()->isReferenceType()) continue;
                    add_expr_subobj(make_member_container_step(fd), elem_init,
                                    !elem_init->isLValue());
                }
            } else if (is_std_array_type(ty) || ty->isArrayType()) {
                const InitListExpr* elems = ile;
                if (is_std_array_type(ty) && elems->getNumInits() == 1) {
                    if (const auto* inner =
                            dyn_cast_or_null<InitListExpr>(strip_transparent(elems->getInit(0)))) {
                        elems = inner;
                    }
                }
                for (unsigned i = 0; i < elems->getNumInits(); ++i) {
                    const Expr* elem_init = elems->getInit(i);
                    if (!elem_init) continue;
                    add_expr_subobj(ContainerStep::make_index(i), elem_init,
                                    !elem_init->isLValue());
                }
            }
        } else if (const auto* plie = dyn_cast<CXXParenListInitExpr>(sub)) {
            const auto inits = plie->getInitExprs();
            if (rd && rd->hasDefinition() && !is_std_array_type(ty)) {
                unsigned idx = 0;
                for (const FieldDecl* fd : rd->fields()) {
                    if (idx >= inits.size()) break;
                    const Expr* elem_init = inits[idx++];
                    if (!fd || !elem_init || fd->getType()->isReferenceType()) continue;
                    add_expr_subobj(make_member_container_step(fd), elem_init,
                                    !elem_init->isLValue());
                }
            } else if (is_std_array_type(ty) || ty->isArrayType()) {
                for (unsigned i = 0; i < inits.size(); ++i) {
                    const Expr* elem_init = inits[i];
                    if (!elem_init) continue;
                    add_expr_subobj(ContainerStep::make_index(i), elem_init,
                                    !elem_init->isLValue());
                }
            }
        } else if (const auto* ctor = dyn_cast<CXXConstructExpr>(sub)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* crd = cd ? cd->getParent() : nullptr;
            const bool is_same_type_copy_or_move =
                cd && ctor->getNumArgs() >= 1 && ctor->getArg(0) &&
                !isa<CXXDefaultArgExpr>(ctor->getArg(0)) &&
                (cd->isCopyOrMoveConstructor() ||
                 (cd->getNumParams() >= 1 &&
                  cd->getParamDecl(0)->getType().getNonReferenceType().getCanonicalType() == ty));
            if (crd && crd->isInStdNamespace() && crd->getIdentifier() &&
                (crd->getName() == "pair" || crd->getName() == "tuple") &&
                !is_same_type_copy_or_move) {
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const Expr* arg_i = ctor->getArg(i);
                    if (!arg_i || isa<CXXDefaultArgExpr>(arg_i) ||
                        tuple_type_element_is_reference(ty, i)) {
                        continue;
                    }
                    const ParmVarDecl* cp =
                        (cd && i < cd->getNumParams()) ? cd->getParamDecl(i) : nullptr;
                    const bool arg_moved =
                        !arg_i->isLValue() ||
                        (cp && cp->getType()->isRValueReferenceType() &&
                         !cp->getType().getNonReferenceType().isConstQualified());
                    add_expr_subobj(ContainerStep::make_index(i), arg_i, arg_moved);
                }
            } else {
                bool direct_sp_is_shared = false;
                const bool direct_sp_elem =
                    container_direct_smart_ptr_elem_info(crd, direct_sp_is_shared);
                InsertedSmartPtrCollection col;
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const Expr* ca = ctor->getArg(i);
                    if (!ca || isa<CXXDefaultArgExpr>(ca)) continue;
                    const ParmVarDecl* cp =
                        (cd && i < cd->getNumParams()) ? cd->getParamDecl(i) : nullptr;
                    const bool child_moved =
                        !ca->isLValue() ||
                        (cp && cp->getType()->isRValueReferenceType() &&
                         !cp->getType().getNonReferenceType().isConstQualified());
                    collect_inserted_smart_ptr_states(
                        ca, child_moved,
                        /*allow_raw_ptr_adopt=*/direct_sp_elem &&
                            is_std_inline_owning_wrapper_record(crd),
                        direct_sp_is_shared, st, col);
                }
                for (const auto& dk : col.composite_detach_keys) {
                    set_smart_ptr_pointee_exact(
                        dk.first, SmartPtrPointeeState::make_empty(dk.second), st);
                }
                for (SmartPtrPointeeState& sp : col.states) {
                    ts.subobjects.push_back(TempSmartPtrSubobject{std::nullopt, std::move(sp)});
                }
            }
        } else if (const auto* call = dyn_cast<CallExpr>(sub)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                (callee->getName() == "make_pair" || callee->getName() == "make_tuple")) {
                for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                    const Expr* arg_i = call->getArg(i);
                    if (!arg_i || tuple_type_element_is_reference(ty, i)) continue;
                    add_expr_subobj(ContainerStep::make_index(i), arg_i, !arg_i->isLValue());
                }
            }
        } else if (const auto* le = dyn_cast<LambdaExpr>(sub)) {
            add_expr_subobj(std::nullopt, le, /*elem_moved=*/true);
        }

        if (!ts.empty()) {
            st.temp_smart_ptrs[bte] = std::move(ts);
        }
    }

    void consume_temp_smart_ptr_expr(const Expr* e, CfgState& st) const {
        while (e) {
            if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                st.temp_smart_ptrs.erase(bte);
                return;
            } else if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
            } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
                e = p->getSubExpr();
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
            } else if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
                e = fcast->getSubExpr();
            } else if (const auto* cast = dyn_cast<CastExpr>(e)) {
                switch (cast->getCastKind()) {
                    case CK_NoOp:
                    case CK_LValueToRValue:
                    case CK_DerivedToBase:
                    case CK_UncheckedDerivedToBase:
                    case CK_BaseToDerived:
                    case CK_ConstructorConversion:
                    case CK_UserDefinedConversion:
                        e = cast->getSubExpr();
                        continue;
                    default:
                        return;
                }
            } else if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
                consume_temp_smart_ptr_expr(cond->getTrueExpr(), st);
                consume_temp_smart_ptr_expr(cond->getFalseExpr(), st);
                return;
            } else if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    e = bo->getRHS();
                    continue;
                }
                return;
            } else if (const auto* me = dyn_cast<MemberExpr>(e)) {
                if (const CXXBindTemporaryExpr* bte = extract_bound_temp_expr(me->getBase())) {
                    auto it = st.temp_smart_ptrs.find(bte);
                    if (it != st.temp_smart_ptrs.end()) {
                        if (const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl())) {
                            const ContainerStep field_step = make_member_container_step(fd);
                            std::optional<ContainerStep> pair_step;
                            if (fd->getIdentifier()) {
                                if (fd->getName() == "first") {
                                    pair_step = ContainerStep::make_index(0);
                                } else if (fd->getName() == "second") {
                                    pair_step = ContainerStep::make_index(1);
                                }
                            }
                            auto& subs = it->second.subobjects;
                            subs.erase(
                                std::remove_if(subs.begin(), subs.end(),
                                               [&](const TempSmartPtrSubobject& sub) {
                                                   return sub.step &&
                                                          (*sub.step == field_step ||
                                                           (pair_step && *sub.step == *pair_step));
                                               }),
                                subs.end());
                            if (it->second.empty()) {
                                st.temp_smart_ptrs.erase(it);
                            }
                        }
                    }
                }
                return;
            } else if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (call->getNumArgs() == 1 && is_std_identity_ref_call(call)) {
                    e = call->getArg(0);
                    continue;
                }
                if (const std::optional<unsigned> idx = extract_std_get_index(call);
                    idx && call->getNumArgs() >= 1) {
                    if (const CXXBindTemporaryExpr* bte =
                            extract_bound_temp_expr(call->getArg(0))) {
                        auto it = st.temp_smart_ptrs.find(bte);
                        if (it != st.temp_smart_ptrs.end()) {
                            const ContainerStep idx_step =
                                ContainerStep::make_index(static_cast<int64_t>(*idx));
                            auto& subs = it->second.subobjects;
                            subs.erase(std::remove_if(subs.begin(), subs.end(),
                                                      [&](const TempSmartPtrSubobject& sub) {
                                                          return sub.step && *sub.step == idx_step;
                                                      }),
                                       subs.end());
                            if (it->second.empty()) {
                                st.temp_smart_ptrs.erase(it);
                            }
                        }
                    }
                }
                return;
            } else {
                return;
            }
        }
    }

    void destroy_temporary_at_full_expr_end(const CXXBindTemporaryExpr* bte, CfgState& st) const {
        if (!bte) return;
        const auto it = st.temp_smart_ptrs.find(bte);
        if (it == st.temp_smart_ptrs.end()) return;
        const TempSmartPtrState ts = std::move(it->second);
        st.temp_smart_ptrs.erase(it);
        const ContainerKeyList empty_excl;
        if (ts.is_direct_smart_ptr) {
            invalidate_smart_ptr_pointees(ts.direct_state.keys, ts.direct_state.is_shared,
                                          empty_excl, st);
        }
        for (const TempSmartPtrSubobject& sub : ts.subobjects) {
            invalidate_smart_ptr_pointees(sub.state.keys, sub.state.is_shared, empty_excl, st);
        }
    }

    enum class ContainerElemDestructionKind : uint8_t {
        None = 0,
        Partial = 1,
        Whole = 2,
    };

    static ContainerElemDestructionKind container_elem_destruction_kind(
        const CXXMethodDecl* md, const CXXRecordDecl* recv_rd) {
        if (!md || md->isConst() || !md->getIdentifier() ||
            is_std_owning_smart_ptr_record(recv_rd)) {
            return ContainerElemDestructionKind::None;
        }
        const llvm::StringRef name = md->getName();
        if (is_std_inline_owning_wrapper_record(recv_rd)) {
            if (name == "reset" || name == "emplace") {
                return ContainerElemDestructionKind::Whole;
            }
            return ContainerElemDestructionKind::None;
        }
        if (name == "clear" || name == "assign" || name == "assign_range") {
            return ContainerElemDestructionKind::Whole;
        }
        if (name == "fill" && recv_rd && recv_rd->isInStdNamespace() && recv_rd->getIdentifier() &&
            recv_rd->getName() == "array") {
            return ContainerElemDestructionKind::Whole;
        }
        if (name == "erase" || name == "erase_after" || name == "pop_back" ||
            name == "pop_front" || name == "pop" || name == "resize" || name == "remove" ||
            name == "remove_if" || name == "unique" || name == "extract") {
            return ContainerElemDestructionKind::Partial;
        }
        return ContainerElemDestructionKind::None;
    }

    static bool is_container_smart_ptr_inserting_method(const CXXMethodDecl* md,
                                                        const CXXRecordDecl* recv_rd) {
        if (!md || md->isConst() || !md->getIdentifier() ||
            is_std_owning_smart_ptr_record(recv_rd)) {
            return false;
        }
        const llvm::StringRef name = md->getName();
        if (name == "fill") {
            return recv_rd && recv_rd->isInStdNamespace() && recv_rd->getIdentifier() &&
                   recv_rd->getName() == "array";
        }
        return name == "push_back" || name == "emplace_back" || name == "push_front" ||
               name == "emplace_front" || name == "push" || name == "emplace" ||
               name == "emplace_after" || name == "emplace_hint" || name == "insert" ||
               name == "insert_after" || name == "insert_or_assign" || name == "try_emplace" ||
               name == "assign" || name == "push_range" || name == "append_range" ||
               name == "prepend_range" || name == "insert_range" ||
               name == "insert_range_after" || name == "assign_range";
    }

    static bool container_method_shifts_const_indices(const CXXMethodDecl* md) {
        if (!md || !md->getIdentifier()) return false;
        const llvm::StringRef name = md->getName();
        return name == "push_front" || name == "emplace_front" || name == "insert" ||
               name == "insert_after" || name == "emplace" || name == "emplace_after" ||
               name == "prepend_range" || name == "insert_range" ||
               name == "insert_range_after";
    }

    static bool container_method_allows_raw_ptr_adopt(const CXXMethodDecl* md) {
        if (!md || !md->getIdentifier()) return false;
        const llvm::StringRef name = md->getName();
        return name == "emplace_back" || name == "emplace_front" || name == "emplace" ||
               name == "emplace_after" || name == "emplace_hint" || name == "try_emplace" ||
               name == "insert_or_assign";
    }

    static bool container_direct_smart_ptr_elem_info(const CXXRecordDecl* rd, bool& out_is_shared) {
        if (!rd || !rd->isInStdNamespace() || !rd->getIdentifier()) return false;
        const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rd);
        if (!cts) return false;
        const TemplateArgumentList& targs = cts->getTemplateArgs();
        const llvm::StringRef name = rd->getName();
        unsigned elem_arg_idx = 0;
        if (name == "map" || name == "multimap" || name == "unordered_map" ||
            name == "unordered_multimap" || name == "flat_map" || name == "flat_multimap") {
            elem_arg_idx = 1;
        } else if (name == "vector" || name == "deque" || name == "list" ||
                   name == "forward_list" || name == "set" || name == "multiset" ||
                   name == "unordered_set" || name == "unordered_multiset" ||
                   name == "flat_set" || name == "flat_multiset" || name == "array" ||
                   name == "stack" || name == "queue" || name == "priority_queue" ||
                   name == "optional") {
            elem_arg_idx = 0;
        } else {
            return false;
        }
        if (targs.size() <= elem_arg_idx ||
            targs[elem_arg_idx].getKind() != TemplateArgument::Type) {
            return false;
        }
        const QualType ety =
            targs[elem_arg_idx].getAsType().getNonReferenceType().getCanonicalType();
        const CXXRecordDecl* erd = ety.isNull() ? nullptr : ety->getAsCXXRecordDecl();
        if (!is_std_owning_smart_ptr_record(erd)) return false;
        out_is_shared = is_std_shared_ptr_record(erd);
        return true;
    }

    static bool record_may_contain_owning_smart_ptr(const CXXRecordDecl* rd, unsigned depth = 0) {
        if (!rd || depth > 4) return false;
        if (is_std_owning_smart_ptr_record(rd)) return true;
        if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
            if (rd->isInStdNamespace() && rd->getIdentifier()) {
                const llvm::StringRef name = rd->getName();
                const TemplateArgumentList& targs = cts->getTemplateArgs();
                if (name == "map" || name == "multimap" || name == "unordered_map" ||
                    name == "unordered_multimap" || name == "flat_map" ||
                    name == "flat_multimap") {
                    if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type &&
                        type_may_contain_owning_smart_ptr(targs[0].getAsType(), depth + 1)) {
                        return true;
                    }
                    if (targs.size() >= 2 && targs[1].getKind() == TemplateArgument::Type &&
                        type_may_contain_owning_smart_ptr(targs[1].getAsType(), depth + 1)) {
                        return true;
                    }
                    return false;
                }
                if (name == "vector" || name == "deque" || name == "list" ||
                    name == "forward_list" || name == "set" || name == "multiset" ||
                    name == "unordered_set" || name == "unordered_multiset" ||
                    name == "flat_set" || name == "flat_multiset" || name == "array" ||
                    name == "stack" || name == "queue" || name == "priority_queue" ||
                    name == "optional") {
                    if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                        return type_may_contain_owning_smart_ptr(targs[0].getAsType(), depth + 1);
                    }
                    return false;
                }
                if (name == "pair" || name == "tuple" || name == "variant" ||
                    name == "expected") {
                    for (unsigned i = 0; i < targs.size(); ++i) {
                        if (targs[i].getKind() == TemplateArgument::Type &&
                            type_may_contain_owning_smart_ptr(targs[i].getAsType(), depth + 1)) {
                            return true;
                        }
                        if (targs[i].getKind() == TemplateArgument::Pack) {
                            for (const TemplateArgument& pa : targs[i].pack_elements()) {
                                if (pa.getKind() == TemplateArgument::Type &&
                                    type_may_contain_owning_smart_ptr(pa.getAsType(), depth + 1)) {
                                    return true;
                                }
                            }
                        }
                    }
                    return false;
                }
                return false;
            }
        }
        if (rd->hasDefinition()) {
            for (const FieldDecl* fd : rd->fields()) {
                if (fd && !fd->getType()->isReferenceType() &&
                    type_may_contain_owning_smart_ptr(fd->getType(), depth + 1)) {
                    return true;
                }
            }
        }
        return false;
    }

    static bool type_may_contain_owning_smart_ptr(QualType qt, unsigned depth = 0) {
        if (qt.isNull() || depth > 4) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        if (const auto* cat = dyn_cast<ConstantArrayType>(qt.getTypePtr())) {
            return type_may_contain_owning_smart_ptr(cat->getElementType(), depth + 1);
        }
        return record_may_contain_owning_smart_ptr(qt->getAsCXXRecordDecl(), depth);
    }

    template <typename Fn>
    static void for_each_lambda_by_value_capture(const LambdaExpr* le, Fn&& fn) {
        if (!le) return;
        const CXXRecordDecl* closure = le->getLambdaClass();
        if (!closure) return;
        llvm::DenseMap<const ValueDecl*, FieldDecl*> capture_fields;
        FieldDecl* this_capture_field = nullptr;
        closure->getCaptureFields(capture_fields, this_capture_field);

        auto cap_it = le->capture_begin();
        auto cap_end = le->capture_end();
        auto init_it = le->capture_init_begin();
        auto init_end = le->capture_init_end();
        for (; cap_it != cap_end && init_it != init_end; ++cap_it, ++init_it) {
            const LambdaCapture& cap = *cap_it;
            const LambdaCaptureKind kind = cap.getCaptureKind();
            if (kind == LCK_ByRef || kind == LCK_This || kind == LCK_VLAType) continue;
            const FieldDecl* fd = nullptr;
            const Expr* cap_init = *init_it;
            if (cap.capturesVariable()) {
                const ValueDecl* cap_var = cap.getCapturedVar();
                fd = cap_var ? capture_fields.lookup(cap_var) : nullptr;
                if (!cap_init && le->isInitCapture(&cap)) {
                    if (const auto* init_vd = dyn_cast_or_null<VarDecl>(cap_var)) {
                        cap_init = init_vd->getInit();
                    }
                }
            } else if (kind == LCK_StarThis) {
                fd = this_capture_field;
            }
            if (!fd || fd->getType()->isReferenceType() || !cap_init) continue;
            fn(fd, cap, cap_init);
        }
    }

    static void materialize_record_smart_ptr_fields_if_needed(const ContainerKey& src_ck,
                                                              const CXXRecordDecl* src_rd,
                                                              CfgState& st,
                                                              unsigned depth = 0) {
        if (!src_rd || !src_rd->hasDefinition() || depth > 4 ||
            src_ck.steps.size() >= kMaxContainerPathDepth) {
            return;
        }
        if (is_std_owning_smart_ptr_record(src_rd) || src_rd->isInStdNamespace()) return;
        for (const FieldDecl* fd : src_rd->fields()) {
            if (!fd || fd->getType()->isReferenceType()) continue;
            const QualType fty = fd->getType().getCanonicalType();
            const CXXRecordDecl* frd = fty->getAsCXXRecordDecl();
            if (!frd) continue;
            ContainerKey field_ck = src_ck;
            field_ck.steps.push_back(make_member_container_step(fd));
            if (is_std_owning_smart_ptr_record(frd)) {
                if (!find_smart_ptr_pointee(field_ck, st)) {
                    set_smart_ptr_pointee_exact(
                        field_ck,
                        SmartPtrPointeeState::make_single(
                            make_default_smart_ptr_pointee_key(field_ck),
                            is_std_shared_ptr_record(frd)),
                        st);
                }
            } else if (frd->hasDefinition() && !frd->isInStdNamespace()) {
                materialize_record_smart_ptr_fields_if_needed(field_ck, frd, st, depth + 1);
            }
        }
    }

    static bool is_lifetime_extended_temp_ref(const VarDecl* vd) {
        if (!vd || !vd->hasLocalStorage() || isa<DecompositionDecl>(vd)) return false;
        if (!vd->getType()->isReferenceType()) return false;
        const Expr* init = vd->getInit();
        while (init) {
            if (const auto* c = dyn_cast<ExprWithCleanups>(init)) {
                init = c->getSubExpr();
            } else if (const auto* p = dyn_cast<ParenExpr>(init)) {
                init = p->getSubExpr();
            } else {
                break;
            }
        }
        const auto* mte = dyn_cast_or_null<MaterializeTemporaryExpr>(init);
        return mte && mte->getExtendingDecl() == vd;
    }

    struct InsertedSmartPtrCollection {
        llvm::SmallVector<SmartPtrPointeeState, 4> states;
        llvm::SmallVector<std::pair<ContainerKey, bool>, 4> composite_detach_keys;
    };

    void collect_inserted_smart_ptr_states(const Expr* arg,
                                           bool arg_is_moved,
                                           bool allow_raw_ptr_adopt,
                                           bool raw_adopt_is_shared,
                                           CfgState& st,
                                           InsertedSmartPtrCollection& out,
                                           unsigned depth = 0) const {
        if (!arg || depth > 8) return;

        // First check if `arg` itself already has a saved pointee state (e.g. from
        // `consume_smart_ptr_move_arg` or a smart-pointer ctor).
        if (const auto ep = st.expr_pointees.find(arg); ep != st.expr_pointees.end()) {
            const QualType aty = arg->getType().getNonReferenceType().getCanonicalType();
            if (is_std_owning_smart_ptr_record(aty->getAsCXXRecordDecl())) {
                out.states.push_back(ep->second);
                return;
            }
            if (allow_raw_ptr_adopt && aty->isPointerType() && !aty->isFunctionPointerType()) {
                SmartPtrPointeeState adopted = ep->second;
                adopted.is_shared = raw_adopt_is_shared;
                out.states.push_back(std::move(adopted));
                return;
            }
        }

        const Expr* e = strip_transparent(arg);
        while (e) {
            if (const auto* ile_std = dyn_cast<CXXStdInitializerListExpr>(e)) {
                collect_inserted_smart_ptr_states(ile_std->getSubExpr(), /*arg_is_moved=*/false,
                                                  allow_raw_ptr_adopt, raw_adopt_is_shared, st,
                                                  out, depth + 1);
                return;
            }
            if (const auto* cast = dyn_cast<CastExpr>(e)) {
                switch (cast->getCastKind()) {
                    case CK_NoOp:
                    case CK_LValueToRValue:
                    case CK_DerivedToBase:
                    case CK_UncheckedDerivedToBase:
                    case CK_BaseToDerived:
                    case CK_ConstructorConversion:
                    case CK_UserDefinedConversion:
                        e = strip_transparent(cast->getSubExpr());
                        continue;
                    default:
                        break;
                }
            }
            break;
        }
        if (!e) return;

        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                const Expr* elem = ile->getInit(i);
                if (!elem) continue;
                const bool elem_moved = !elem->isLValue();
                collect_inserted_smart_ptr_states(elem, elem_moved, allow_raw_ptr_adopt,
                                                  raw_adopt_is_shared, st, out, depth + 1);
            }
            return;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            collect_inserted_smart_ptr_states(cond->getTrueExpr(), arg_is_moved,
                                              allow_raw_ptr_adopt, raw_adopt_is_shared, st, out,
                                              depth + 1);
            collect_inserted_smart_ptr_states(cond->getFalseExpr(), arg_is_moved,
                                              allow_raw_ptr_adopt, raw_adopt_is_shared, st, out,
                                              depth + 1);
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                collect_inserted_smart_ptr_states(bo->getRHS(), arg_is_moved, allow_raw_ptr_adopt,
                                                  raw_adopt_is_shared, st, out, depth + 1);
                return;
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (call->getNumArgs() == 1 && is_std_identity_ref_call(call)) {
                const bool child_moved = arg_is_moved || is_rvalue_move_or_forward_call(call);
                collect_inserted_smart_ptr_states(call->getArg(0), child_moved,
                                                  allow_raw_ptr_adopt, raw_adopt_is_shared, st,
                                                  out, depth + 1);
                return;
            }
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier()) {
                    const llvm::StringRef fname = callee->getName();
                    if (fname == "make_pair" || fname == "make_tuple" ||
                        fname == "forward_as_tuple") {
                        for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                            const Expr* ca = call->getArg(i);
                            if (!ca) continue;
                            collect_inserted_smart_ptr_states(ca, !ca->isLValue(),
                                                              /*allow_raw_ptr_adopt=*/false,
                                                              raw_adopt_is_shared, st, out,
                                                              depth + 1);
                        }
                        return;
                    }
                }
            }
        }

        const QualType ty = e->getType().getNonReferenceType().getCanonicalType();
        const CXXRecordDecl* rd = ty.isNull() ? nullptr : ty->getAsCXXRecordDecl();
        if (is_std_owning_smart_ptr_record(rd)) {
            const bool is_shared = is_std_shared_ptr_record(rd);
            if (const auto ep = st.expr_pointees.find(e); ep != st.expr_pointees.end()) {
                SmartPtrPointeeState s = ep->second;
                s.is_shared = is_shared;
                out.states.push_back(std::move(s));
                return;
            }
            SmartPtrPointeeState s = extract_smart_ptr_value_pointees(
                e, is_shared, e, st, nullptr, nullptr,
                /*materialize_src_if_shared=*/!arg_is_moved && is_shared);
            out.states.push_back(std::move(s));
            return;
        }

        if (const auto* le = dyn_cast<LambdaExpr>(e)) {
            for_each_lambda_by_value_capture(
                le, [&](const FieldDecl*, const LambdaCapture&, const Expr* cap_init) {
                    const Expr* unwrapped_init = strip_smart_ptr_value_wrappers(cap_init);
                    bool cap_moved = !cap_init->isLValue();
                    if (const auto* ctor = dyn_cast_or_null<CXXConstructExpr>(unwrapped_init)) {
                        const CXXConstructorDecl* cd = ctor->getConstructor();
                        const ParmVarDecl* p0 =
                            (cd && cd->getNumParams() >= 1) ? cd->getParamDecl(0) : nullptr;
                        cap_moved =
                            cd &&
                            (cd->isMoveConstructor() ||
                             (p0 && p0->getType()->isRValueReferenceType() &&
                              !p0->getType().getNonReferenceType().isConstQualified()));
                    }
                    collect_inserted_smart_ptr_states(cap_init, cap_moved,
                                                      /*allow_raw_ptr_adopt=*/false,
                                                      raw_adopt_is_shared, st, out, depth + 1);
                });
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* crd = cd ? cd->getParent() : nullptr;
            if (is_std_weak_ptr_record(crd) || is_non_owning_local_storage_type(ctor->getType())) {
                return;
            }
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const Expr* ca = ctor->getArg(i);
                if (!ca || isa<CXXDefaultArgExpr>(ca)) continue;
                const ParmVarDecl* cp = (cd && i < cd->getNumParams()) ? cd->getParamDecl(i)
                                                                       : nullptr;
                const bool child_moved =
                    !ca->isLValue() ||
                    (cp && cp->getType()->isRValueReferenceType() &&
                     !cp->getType().getNonReferenceType().isConstQualified());
                collect_inserted_smart_ptr_states(ca, child_moved, allow_raw_ptr_adopt,
                                                  raw_adopt_is_shared, st, out, depth + 1);
            }
            return;
        }

        if (allow_raw_ptr_adopt && !ty.isNull() && ty->isPointerType() &&
            !ty->isFunctionPointerType()) {
            SmartPtrPointeeState raw_pointees;
            extract_raw_ptr_pointee_keys(e, st, raw_pointees);
            if (!raw_pointees.keys.empty()) {
                raw_pointees.is_shared = raw_adopt_is_shared;
                out.states.push_back(std::move(raw_pointees));
            }
            return;
        }

        if (is_container_record_type(ty) || (!ty.isNull() && ty->isArrayType())) {
            ContainerKeyList arg_cks;
            extract_container_keys(e, st, arg_cks);
            if (!arg_cks.empty()) {
                const bool exact_src =
                    is_exact_single_container_key(arg_cks) && !expr_container_may_be_unknown(e, st);
                if (exact_src && rd) {
                    materialize_record_smart_ptr_fields_if_needed(arg_cks[0], rd, st);
                }
                for (const auto& entry : st.smart_ptr_pointees) {
                    bool matches = false;
                    for (const ContainerKey& ak : arg_cks) {
                        if (ak.is_prefix_of(entry.first)) {
                            matches = true;
                            break;
                        }
                    }
                    if (!matches) continue;
                    out.states.push_back(entry.second);
                    if (arg_is_moved && exact_src) {
                        out.composite_detach_keys.emplace_back(entry.first,
                                                               entry.second.is_shared);
                    }
                }
            }
        }
    }

    static void store_container_elem_smart_ptrs(
        const ContainerKeyList& obj_cks,
        bool obj_may_unknown,
        const llvm::SmallVectorImpl<SmartPtrPointeeState>& states,
        bool shift_const_indices,
        CfgState& st) {
        if (obj_cks.empty()) return;
        const bool exact_container = is_exact_single_container_key(obj_cks) && !obj_may_unknown;

        if (shift_const_indices) {
            for (const ContainerKey& obj_ck : obj_cks) {
                if (obj_ck.steps.size() >= kMaxContainerPathDepth) continue;
                ContainerKey wild_ck = obj_ck;
                wild_ck.steps.push_back(ContainerStep::make_wildcard(/*indirect=*/false));
                llvm::SmallVector<SmartPtrPointeeState, 4> shifted;
                st.smart_ptr_pointees.erase(
                    std::remove_if(
                        st.smart_ptr_pointees.begin(), st.smart_ptr_pointees.end(),
                        [&](const std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                            if (entry.first.steps.size() == obj_ck.steps.size() + 1 &&
                                obj_ck.is_prefix_of(entry.first) &&
                                entry.first.steps.back().kind == ContainerStep::Kind::ConstIndex) {
                                shifted.push_back(entry.second);
                                return true;
                            }
                            return false;
                        }),
                    st.smart_ptr_pointees.end());
                for (const SmartPtrPointeeState& sh : shifted) {
                    if (auto* existing = find_smart_ptr_pointee_mut(wild_ck, st)) {
                        existing->add_container_element(sh, exact_container);
                    } else {
                        SmartPtrPointeeState init = sh;
                        init.guaranteed_shared_keys.clear();
                        if (exact_container && sh.is_shared && !sh.may_be_empty &&
                            !sh.may_be_unknown && sh.keys.size() == 1) {
                            init.guaranteed_shared_keys.push_back(sh.keys[0]);
                        }
                        st.smart_ptr_pointees.emplace_back(wild_ck, std::move(init));
                    }
                }
            }
        }

        if (states.empty()) return;
        for (const ContainerKey& obj_ck : obj_cks) {
            if (obj_ck.steps.size() >= kMaxContainerPathDepth) continue;
            ContainerKey elem_ck = obj_ck;
            elem_ck.steps.push_back(ContainerStep::make_wildcard(/*indirect=*/false));
            for (const SmartPtrPointeeState& s : states) {
                if (s.keys.empty() && !s.has_stored_alias) continue;
                if (auto* existing = find_smart_ptr_pointee_mut(elem_ck, st)) {
                    existing->add_container_element(s, exact_container);
                } else {
                    SmartPtrPointeeState initial = s;
                    initial.guaranteed_shared_keys.clear();
                    if (exact_container && s.is_shared && !s.may_be_empty && !s.may_be_unknown &&
                        s.keys.size() == 1) {
                        initial.guaranteed_shared_keys.push_back(s.keys[0]);
                    }
                    st.smart_ptr_pointees.emplace_back(elem_ck, std::move(initial));
                }
            }
        }
    }

    static void destroy_container_elem_smart_ptrs(const ContainerKeyList& obj_cks,
                                                  bool obj_may_unknown,
                                                  const CXXRecordDecl* recv_rd,
                                                  bool whole_container,
                                                  CfgState& st) {
        if (obj_cks.empty()) return;
        auto is_strict_descendant = [&](const ContainerKey& entry_ck) {
            for (const ContainerKey& obj_ck : obj_cks) {
                if (entry_ck.steps.size() > obj_ck.steps.size() && obj_ck.is_prefix_of(entry_ck)) {
                    return true;
                }
            }
            return false;
        };

        const bool strong_whole =
            whole_container && is_exact_single_container_key(obj_cks) && !obj_may_unknown;
        if (strong_whole) {
            llvm::SmallVector<std::pair<ContainerKey, SmartPtrPointeeState>, 4> destroyed;
            st.smart_ptr_pointees.erase(
                std::remove_if(st.smart_ptr_pointees.begin(), st.smart_ptr_pointees.end(),
                               [&](const std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                                   if (!is_strict_descendant(entry.first)) return false;
                                   destroyed.push_back(entry);
                                   return true;
                               }),
                st.smart_ptr_pointees.end());
            const ContainerKeyList empty_excl;
            for (const auto& entry : destroyed) {
                invalidate_smart_ptr_pointees(entry.second.keys, entry.second.is_shared,
                                              empty_excl, st);
            }
        } else {
            ContainerKeyList excluded_owners;
            llvm::SmallVector<std::pair<ContainerKeyList, bool>, 4> to_invalidate;
            for (auto& entry : st.smart_ptr_pointees) {
                if (!is_strict_descendant(entry.first)) continue;
                entry.second.guaranteed_shared_keys.clear();
                add_unique_container_key(excluded_owners, entry.first);
                to_invalidate.emplace_back(entry.second.keys, entry.second.is_shared);
            }
            for (const auto& item : to_invalidate) {
                invalidate_smart_ptr_pointees(item.first, item.second, excluded_owners, st);
            }
        }

        // Also handle unmaterialized default smart-pointer pointees owned by elements of a
        // parameter/external container (e.g. `auto it = owners[0]->begin(); owners.clear();`)
        // without touching elements that were moved out, released, or shared elsewhere.
        if (recv_rd && record_may_contain_owning_smart_ptr(recv_rd)) {
            ContainerKeyList default_to_invalidate;
            auto scan_origins = [&](const ContainerKeyList& origins) {
                for (const ContainerKey& o : origins) {
                    for (const ContainerKey& obj_ck : obj_cks) {
                        if (o.base != obj_ck.base || o.steps.size() <= obj_ck.steps.size() + 1) {
                            continue;
                        }
                        bool prefix_ok = true;
                        for (size_t i = 0; i < obj_ck.steps.size(); ++i) {
                            if (!obj_ck.steps[i].may_match(o.steps[i])) {
                                prefix_ok = false;
                                break;
                            }
                        }
                        if (!prefix_ok) continue;
                        // Find the first indirect WildcardElem step after `obj_ck`.
                        size_t indirect_idx = o.steps.size();
                        for (size_t i = obj_ck.steps.size(); i < o.steps.size(); ++i) {
                            if (o.steps[i].kind == ContainerStep::Kind::Field) {
                                const QualType fty =
                                    o.steps[i].field ? o.steps[i].field->getType() : QualType();
                                if (!fty.isNull() &&
                                    (fty->isPointerType() || fty->isReferenceType())) {
                                    break;
                                }
                            } else if (o.steps[i].is_indirect) {
                                if (o.steps[i].kind == ContainerStep::Kind::WildcardElem &&
                                    i > obj_ck.steps.size()) {
                                    indirect_idx = i;
                                }
                                break;
                            }
                        }
                        if (indirect_idx >= o.steps.size()) continue;
                        ContainerKey elem_owner = o;
                        elem_owner.steps.truncate(indirect_idx);
                        ContainerKey default_pointee = o;
                        default_pointee.steps.truncate(indirect_idx + 1);
                        if (find_smart_ptr_pointee(elem_owner, st)) continue;
                        bool held_outside = false;
                        for (const auto& entry : st.smart_ptr_pointees) {
                            if (is_strict_descendant(entry.first)) continue;
                            if (llvm::is_contained(entry.second.keys, default_pointee)) {
                                held_outside = true;
                                break;
                            }
                        }
                        if (!held_outside) {
                            add_unique_container_key(default_to_invalidate, default_pointee);
                        }
                    }
                }
            };
            for (const auto& entry : st.aliases) scan_origins(entry.second.origins);
            for (const auto& entry : st.tuple_elem_aliases) {
                for (const TupleElementAlias& elem : entry.second) scan_origins(elem.info.origins);
            }
            for (const auto& entry : st.exchange_aliases) scan_origins(entry.second.info.origins);
            for (const auto& entry : st.exchange_tuple_elem_aliases) {
                for (const TupleElementAlias& elem : entry.second) scan_origins(elem.info.origins);
            }
            st.invalidate_containers(default_to_invalidate);
        }
    }

    static void relocate_smart_ptr_subtrees(const ContainerKeyList& src_cks,
                                            bool src_may_unknown,
                                            const ContainerKeyList& dst_cks,
                                            bool dst_may_unknown,
                                            bool move_src,
                                            bool erase_first_const_index,
                                            CfgState& st) {
        if (src_cks.empty() || dst_cks.empty()) return;
        llvm::SmallVector<std::pair<ContainerKey, SmartPtrPointeeState>, 4> collected;
        const bool detach_src =
            move_src && is_exact_single_container_key(src_cks) && !src_may_unknown;
        auto match_src = [&](const ContainerKey& entry_ck, const ContainerKey*& matched_src) {
            for (const ContainerKey& src_ck : src_cks) {
                if (entry_ck.steps.size() > src_ck.steps.size() && src_ck.is_prefix_of(entry_ck)) {
                    matched_src = &src_ck;
                    return true;
                }
            }
            return false;
        };
        if (detach_src) {
            st.smart_ptr_pointees.erase(
                std::remove_if(st.smart_ptr_pointees.begin(), st.smart_ptr_pointees.end(),
                               [&](std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                                   const ContainerKey* m = nullptr;
                                   if (!match_src(entry.first, m)) return false;
                                   collected.push_back(entry);
                                   if (is_exact_container_key(entry.first)) {
                                       entry.second =
                                           SmartPtrPointeeState::make_empty(entry.second.is_shared);
                                       return false;
                                   }
                                   return true;
                               }),
                st.smart_ptr_pointees.end());
        } else {
            for (const auto& entry : st.smart_ptr_pointees) {
                const ContainerKey* m = nullptr;
                if (match_src(entry.first, m)) {
                    collected.push_back(entry);
                }
            }
        }
        if (collected.empty()) return;

        const bool exact_dst = is_exact_single_container_key(dst_cks) && !dst_may_unknown;
        for (const auto& entry : collected) {
            const ContainerKey* matched_src = nullptr;
            if (!match_src(entry.first, matched_src)) continue;
            for (const ContainerKey& dst_ck : dst_cks) {
                const ContainerKey reloc = CfgState::relocate_container_key(
                    entry.first, *matched_src, dst_ck, erase_first_const_index);
                if (exact_dst && is_exact_container_key(reloc)) {
                    set_smart_ptr_pointee_exact(reloc, entry.second, st);
                } else if (exact_dst) {
                    if (auto* existing = find_smart_ptr_pointee_mut(reloc, st)) {
                        existing->add_container_element(entry.second, /*exact_container=*/true);
                        for (const ContainerKey& gk : entry.second.guaranteed_shared_keys) {
                            add_unique_container_key(existing->guaranteed_shared_keys, gk);
                        }
                    } else {
                        st.smart_ptr_pointees.emplace_back(reloc, entry.second);
                    }
                } else {
                    weak_join_smart_ptr_pointee(reloc, entry.second, st);
                }
            }
        }
    }

    static void swap_container_smart_ptr_subtrees(const ContainerKeyList& cks0,
                                                  bool unk0,
                                                  const ContainerKeyList& cks1,
                                                  bool unk1,
                                                  CfgState& st) {
        if (cks0.empty() || cks1.empty()) return;
        if (!unk0 && !unk1 && is_same_single_exact_container(cks0, cks1)) return;
        auto collect_sub = [&](const ContainerKeyList& roots, bool remove_exact,
                               llvm::SmallVectorImpl<std::pair<ContainerKey, SmartPtrPointeeState>>&
                                   out) {
            auto matches = [&](const ContainerKey& k) {
                for (const ContainerKey& r : roots) {
                    if (k.steps.size() > r.steps.size() && r.is_prefix_of(k)) return true;
                }
                return false;
            };
            if (remove_exact) {
                st.smart_ptr_pointees.erase(
                    std::remove_if(st.smart_ptr_pointees.begin(), st.smart_ptr_pointees.end(),
                                   [&](const std::pair<ContainerKey, SmartPtrPointeeState>& e) {
                                       if (!matches(e.first)) return false;
                                       out.push_back(e);
                                       return true;
                                   }),
                    st.smart_ptr_pointees.end());
            } else {
                for (const auto& e : st.smart_ptr_pointees) {
                    if (matches(e.first)) out.push_back(e);
                }
            }
        };
        const bool exact0 = is_exact_single_container_key(cks0) && !unk0;
        const bool exact1 = is_exact_single_container_key(cks1) && !unk1;
        llvm::SmallVector<std::pair<ContainerKey, SmartPtrPointeeState>, 4> sub0;
        llvm::SmallVector<std::pair<ContainerKey, SmartPtrPointeeState>, 4> sub1;
        collect_sub(cks0, exact0, sub0);
        collect_sub(cks1, exact1, sub1);
        if (sub0.empty() && sub1.empty()) return;

        auto install_sub = [&](const llvm::SmallVectorImpl<std::pair<ContainerKey,
                                                                     SmartPtrPointeeState>>& items,
                               const ContainerKeyList& from_roots,
                               const ContainerKeyList& to_roots, bool to_exact) {
            for (const auto& entry : items) {
                const ContainerKey* matched = nullptr;
                for (const ContainerKey& r : from_roots) {
                    if (entry.first.steps.size() > r.steps.size() && r.is_prefix_of(entry.first)) {
                        matched = &r;
                        break;
                    }
                }
                if (!matched) continue;
                for (const ContainerKey& dst : to_roots) {
                    const ContainerKey reloc =
                        CfgState::relocate_container_key(entry.first, *matched, dst, false);
                    if (to_exact && is_exact_container_key(reloc)) {
                        set_smart_ptr_pointee_exact(reloc, entry.second, st);
                    } else if (to_exact) {
                        if (auto* existing = find_smart_ptr_pointee_mut(reloc, st)) {
                            existing->add_container_element(entry.second, /*exact_container=*/true);
                            for (const ContainerKey& gk : entry.second.guaranteed_shared_keys) {
                                add_unique_container_key(existing->guaranteed_shared_keys, gk);
                            }
                        } else {
                            st.smart_ptr_pointees.emplace_back(reloc, entry.second);
                        }
                    } else {
                        weak_join_smart_ptr_pointee(reloc, entry.second, st);
                    }
                }
            }
        };
        install_sub(sub1, cks1, cks0, exact0);
        install_sub(sub0, cks0, cks1, exact1);
    }

    void handle_container_smart_ptr_assignment(const Expr* lhs,
                                               const Expr* rhs,
                                               const CXXMethodDecl* assign_md,
                                               const ContainerKeyList& lhs_cks,
                                               const CXXRecordDecl* lhs_recv_rd,
                                               CfgState& st) const {
        if (lhs_cks.empty()) return;
        if (is_std_weak_ptr_record(lhs_recv_rd) ||
            (lhs && is_non_owning_local_storage_type(lhs->getType().getNonReferenceType()))) {
            return;
        }
        const bool lhs_may_unknown = expr_container_may_be_unknown(lhs, st);

        const unsigned assign_rhs_pidx =
            (assign_md && assign_md->isExplicitObjectMemberFunction()) ? 1u : 0u;
        const bool is_move_assign =
            (assign_md &&
             (assign_md->isMoveAssignmentOperator() ||
              (assign_md->getNumParams() > assign_rhs_pidx &&
               assign_md->getParamDecl(assign_rhs_pidx)->getType()->isRValueReferenceType() &&
               !assign_md->getParamDecl(assign_rhs_pidx)
                    ->getType()
                    .getNonReferenceType()
                    .isConstQualified()))) ||
            (rhs && !rhs->isLValue());

        // Check for container-to-container copy/move assignment (including self-assignment).
        const Expr* rhs_unwrapped = strip_smart_ptr_value_wrappers(rhs);
        const Expr* rhs_src_expr = rhs_unwrapped;
        if (const auto* call = dyn_cast_or_null<CallExpr>(rhs_src_expr)) {
            if (call->getNumArgs() == 1 && is_std_identity_ref_call(call)) {
                rhs_src_expr = strip_smart_ptr_value_wrappers(call->getArg(0));
            }
        }

        // Snapshot rhs container subtrees OR inserted elements before destroying lhs.
        ContainerKeyList rhs_cks;
        bool rhs_may_unknown = false;
        bool rhs_is_tracked_container = false;
        if (rhs_src_expr && !isa<InitListExpr>(rhs_src_expr) &&
            !isa<CXXStdInitializerListExpr>(rhs_src_expr) &&
            !isa<CXXConstructExpr>(rhs_src_expr)) {
            extract_container_keys(rhs_src_expr, st, rhs_cks);
            rhs_may_unknown = expr_container_may_be_unknown(rhs_src_expr, st);
            if (!lhs_may_unknown && !rhs_may_unknown &&
                is_same_single_exact_container(lhs_cks, rhs_cks)) {
                return;
            }
            for (const auto& entry : st.smart_ptr_pointees) {
                for (const ContainerKey& rk : rhs_cks) {
                    if (entry.first.steps.size() > rk.steps.size() &&
                        rk.is_prefix_of(entry.first)) {
                        rhs_is_tracked_container = true;
                        break;
                    }
                }
                if (rhs_is_tracked_container) break;
            }
        }

        InsertedSmartPtrCollection incoming;
        if (!rhs_is_tracked_container && rhs) {
            if (const auto ep = st.expr_pointees.find(rhs); ep != st.expr_pointees.end()) {
                incoming.states.push_back(ep->second);
            } else if (rhs_unwrapped) {
                if (const auto ep2 = st.expr_pointees.find(rhs_unwrapped);
                    ep2 != st.expr_pointees.end()) {
                    incoming.states.push_back(ep2->second);
                } else {
                    collect_inserted_smart_ptr_states(rhs, is_move_assign,
                                                      /*allow_raw_ptr_adopt=*/false,
                                                      /*raw_adopt_is_shared=*/false, st, incoming);
                }
            }
        }

        // Snapshot rhs subtrees before destroying lhs so overlapping subtrees work cleanly.
        llvm::SmallVector<std::pair<ContainerKey, SmartPtrPointeeState>, 4> rhs_subtrees;
        if (rhs_is_tracked_container) {
            const bool detach_rhs =
                is_move_assign && is_exact_single_container_key(rhs_cks) && !rhs_may_unknown;
            auto matches_rhs = [&](const ContainerKey& k) {
                for (const ContainerKey& rk : rhs_cks) {
                    if (k.steps.size() > rk.steps.size() && rk.is_prefix_of(k)) return true;
                }
                return false;
            };
            if (detach_rhs) {
                st.smart_ptr_pointees.erase(
                    std::remove_if(st.smart_ptr_pointees.begin(), st.smart_ptr_pointees.end(),
                                   [&](const std::pair<ContainerKey, SmartPtrPointeeState>& e) {
                                       if (!matches_rhs(e.first)) return false;
                                       rhs_subtrees.push_back(e);
                                       return true;
                                   }),
                    st.smart_ptr_pointees.end());
            } else {
                for (const auto& e : st.smart_ptr_pointees) {
                    if (matches_rhs(e.first)) rhs_subtrees.push_back(e);
                }
            }
        }

        // Detach any moved composite sources (e.g. `owners = {std::move(kv)}`).
        for (const auto& dk : incoming.composite_detach_keys) {
            set_smart_ptr_pointee_exact(dk.first, SmartPtrPointeeState::make_empty(dk.second), st);
        }

        // Destroy old elements owned by `lhs`.
        destroy_container_elem_smart_ptrs(lhs_cks, lhs_may_unknown, lhs_recv_rd,
                                          /*whole_container=*/true, st);

        // Install incoming elements/subtrees under `lhs`.
        if (rhs_is_tracked_container) {
            const bool exact_lhs = is_exact_single_container_key(lhs_cks) && !lhs_may_unknown;
            for (const auto& entry : rhs_subtrees) {
                const ContainerKey* matched_rk = nullptr;
                for (const ContainerKey& rk : rhs_cks) {
                    if (entry.first.steps.size() > rk.steps.size() &&
                        rk.is_prefix_of(entry.first)) {
                        matched_rk = &rk;
                        break;
                    }
                }
                if (!matched_rk) continue;
                for (const ContainerKey& lk : lhs_cks) {
                    const ContainerKey reloc =
                        CfgState::relocate_container_key(entry.first, *matched_rk, lk, false);
                    if (exact_lhs && is_exact_container_key(reloc)) {
                        set_smart_ptr_pointee_exact(reloc, entry.second, st);
                    } else if (exact_lhs) {
                        if (auto* existing = find_smart_ptr_pointee_mut(reloc, st)) {
                            existing->add_container_element(entry.second, /*exact_container=*/true);
                            for (const ContainerKey& gk : entry.second.guaranteed_shared_keys) {
                                add_unique_container_key(existing->guaranteed_shared_keys, gk);
                            }
                        } else {
                            st.smart_ptr_pointees.emplace_back(reloc, entry.second);
                        }
                    } else {
                        weak_join_smart_ptr_pointee(reloc, entry.second, st);
                    }
                }
            }
        } else if (!incoming.states.empty()) {
            store_container_elem_smart_ptrs(lhs_cks, lhs_may_unknown, incoming.states,
                                            /*shift_const_indices=*/false, st);
        }
    }

    void consume_smart_ptr_move_arg(const Expr* arg,
                                    bool save_expr_pointee,
                                    CfgState& st) const {
        if (!arg) return;
        consume_temp_smart_ptr_expr(arg, st);
        const Expr* unwrapped = strip_smart_ptr_value_wrappers(arg);
        if (!unwrapped) return;
        const QualType ty = unwrapped->getType().getNonReferenceType().getCanonicalType();
        const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
        if (is_std_weak_ptr_record(rd)) {
            ContainerKeyList src_cks;
            bool src_may_unknown = false;
            SmartPtrPointeeState state =
                extract_weak_ptr_value_pointees(arg, st, &src_cks, &src_may_unknown);
            if (save_expr_pointee) {
                st.weak_expr_pointees[arg] = state;
            }
            if (!src_cks.empty()) {
                detach_weak_ptr_owners(src_cks, src_may_unknown, st);
            }
            return;
        }
        if (!is_std_owning_smart_ptr_record(rd)) return;
        const bool is_shared = is_std_shared_ptr_record(rd);
        ContainerKeyList src_cks;
        bool src_may_unknown = false;
        SmartPtrPointeeState state = extract_smart_ptr_value_pointees(
            arg, is_shared, arg, st, &src_cks, &src_may_unknown);
        if (save_expr_pointee) {
            st.expr_pointees[arg] = state;
        }
        if (!src_cks.empty()) {
            detach_smart_ptr_owners(src_cks, src_may_unknown, is_shared, st);
        }
    }

    void destroy_temporary_lambda_smart_ptrs(const LambdaExpr* le, CfgState& st) const {
        if (!le) return;
        InsertedSmartPtrCollection captured;
        collect_inserted_smart_ptr_states(le, /*arg_is_moved=*/true,
                                          /*allow_raw_ptr_adopt=*/false,
                                          /*raw_adopt_is_shared=*/false, st, captured);
        for (const auto& dk : captured.composite_detach_keys) {
            set_smart_ptr_pointee_exact(dk.first, SmartPtrPointeeState::make_empty(dk.second), st);
        }
        const ContainerKeyList empty_excl;
        for (const SmartPtrPointeeState& sp : captured.states) {
            invalidate_smart_ptr_pointees(sp.keys, sp.is_shared, empty_excl, st);
        }
    }

    void install_smart_ptr_subobjects_from_expr(const ContainerKey& dst_ck,
                                                QualType dst_ty,
                                                const Expr* init,
                                                CfgState& st,
                                                unsigned depth = 0) const {
        if (depth > 8 || dst_ck.steps.size() >= kMaxContainerPathDepth || dst_ty.isNull()) return;
        const QualType canon = dst_ty.getNonReferenceType().getCanonicalType();
        const CXXRecordDecl* rd = canon->getAsCXXRecordDecl();
        if (is_std_weak_ptr_record(rd) || is_non_owning_local_storage_type(canon)) return;
        if (is_std_owning_smart_ptr_record(rd)) {
            const bool is_shared = is_std_shared_ptr_record(rd);
            if (!init) {
                SmartPtrPointeeState def_state =
                    SmartPtrPointeeState::make_single(make_alloc_site_key(dst_ck.base), is_shared);
                def_state.may_be_empty = true;
                set_smart_ptr_pointee_exact(dst_ck, def_state, st);
                return;
            }
            const void* fallback_site =
                (depth == 0) ? static_cast<const void*>(dst_ck.base)
                             : static_cast<const void*>(init);
            SmartPtrPointeeState state = extract_smart_ptr_value_pointees(
                init, is_shared, fallback_site, st, nullptr, nullptr,
                /*materialize_src_if_shared=*/is_shared && init->isLValue());
            set_smart_ptr_pointee_exact(dst_ck, state, st);
            return;
        }

        if (!init) return;
        const Expr* stripped = strip_smart_ptr_value_wrappers(init);
        if (!stripped) return;

        // Lambda closure: associate by-value captured smart pointers (and captured structs,
        // containers, or nested closures holding smart pointers) with the closure's capture
        // fields under `dst_ck`.
        if (const auto* le = dyn_cast<LambdaExpr>(stripped)) {
            for_each_lambda_by_value_capture(
                le, [&](const FieldDecl* fd, const LambdaCapture&, const Expr* cap_init) {
                    if (dst_ck.steps.size() >= kMaxContainerPathDepth) return;
                    ContainerKey field_ck = dst_ck;
                    field_ck.steps.push_back(make_member_container_step(fd));
                    install_smart_ptr_subobjects_from_expr(field_ck, fd->getType(), cap_init, st,
                                                           depth + 1);
                });
            return;
        }

        // ArrayInitLoopExpr (e.g. lambda capturing a C-array of smart pointers by value).
        if (const auto* aile = dyn_cast<ArrayInitLoopExpr>(stripped)) {
            if (const OpaqueValueExpr* common = aile->getCommonExpr()) {
                if (const Expr* src = strip_smart_ptr_value_wrappers(common->getSourceExpr())) {
                    ContainerKeyList src_cks;
                    extract_container_keys(src, st, src_cks);
                    if (!src_cks.empty()) {
                        const ContainerKeyList dst_cks{dst_ck};
                        relocate_smart_ptr_subtrees(
                            src_cks, expr_container_may_be_unknown(src, st), dst_cks,
                            /*dst_may_unknown=*/false, /*move_src=*/false,
                            /*erase_first_const_index=*/false, st);
                    }
                }
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(stripped)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* crd = cd ? cd->getParent() : nullptr;
            const bool is_same_type_copy_or_move =
                cd && ctor->getNumArgs() >= 1 && ctor->getArg(0) &&
                !isa<CXXDefaultArgExpr>(ctor->getArg(0)) &&
                (cd->isCopyOrMoveConstructor() ||
                 (cd->getNumParams() >= 1 &&
                  cd->getParamDecl(0)->getType().getNonReferenceType().getCanonicalType() ==
                      canon));

            if (crd && crd->isInStdNamespace() && crd->getIdentifier() &&
                (crd->getName() == "pair" || crd->getName() == "tuple") &&
                !is_same_type_copy_or_move) {
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const Expr* arg_i = ctor->getArg(i);
                    if (!arg_i || tuple_type_element_is_reference(canon, i)) continue;
                    ContainerKey elem_ck = dst_ck;
                    if (elem_ck.steps.size() >= kMaxContainerPathDepth) continue;
                    elem_ck.steps.push_back(ContainerStep::make_index(i));
                    QualType elem_ty = extract_tuple_type_element_type(canon, i);
                    if (elem_ty.isNull()) elem_ty = arg_i->getType().getNonReferenceType();
                    install_smart_ptr_subobjects_from_expr(elem_ck, elem_ty, arg_i, st, depth + 1);
                }
                return;
            }

            // Record/container/closure copy/move construction (`auto keep2 = keep;`,
            // `auto owners2 = std::move(owners);`) or container/wrapper initialization with smart
            // pointers or closures (`std::vector<std::shared_ptr<T>> owners{sp};`,
            // `std::function<int()> fn = [p]{...};`).
            const ContainerKeyList dst_cks{dst_ck};
            if (is_same_type_copy_or_move) {
                const ParmVarDecl* p0 = cd->getNumParams() >= 1 ? cd->getParamDecl(0) : nullptr;
                const bool moves_src =
                    cd->isMoveConstructor() ||
                    (p0 && p0->getType()->isRValueReferenceType() &&
                     !p0->getType().getNonReferenceType().isConstQualified());
                const Expr* src_arg = strip_smart_ptr_value_wrappers(ctor->getArg(0));
                if (const auto* sc = dyn_cast_or_null<CallExpr>(src_arg)) {
                    if (sc->getNumArgs() == 1 && is_std_identity_ref_call(sc)) {
                        src_arg = strip_smart_ptr_value_wrappers(sc->getArg(0));
                    }
                }
                if (src_arg) {
                    if (isa<LambdaExpr>(src_arg) || isa<InitListExpr>(src_arg) ||
                        isa<ArrayInitLoopExpr>(src_arg)) {
                        install_smart_ptr_subobjects_from_expr(dst_ck, canon, src_arg, st,
                                                               depth + 1);
                        return;
                    }
                    if (const auto ep = st.expr_pointees.find(src_arg);
                        ep != st.expr_pointees.end()) {
                        llvm::SmallVector<SmartPtrPointeeState, 1> single{ep->second};
                        store_container_elem_smart_ptrs(dst_cks, /*obj_may_unknown=*/false, single,
                                                        /*shift_const_indices=*/false, st);
                        return;
                    }
                    ContainerKeyList src_cks;
                    extract_container_keys(src_arg, st, src_cks);
                    if (!src_cks.empty()) {
                        const bool src_unk = expr_container_may_be_unknown(src_arg, st);
                        if (is_exact_single_container_key(src_cks) && !src_unk) {
                            materialize_record_smart_ptr_fields_if_needed(src_cks[0], crd, st);
                        }
                        relocate_smart_ptr_subtrees(src_cks, src_unk, dst_cks,
                                                    /*dst_may_unknown=*/false, moves_src,
                                                    /*erase_first_const_index=*/false, st);
                        return;
                    }
                }
            }
            bool direct_sp_is_shared = false;
            const bool direct_sp_elem =
                container_direct_smart_ptr_elem_info(crd, direct_sp_is_shared);
            InsertedSmartPtrCollection incoming;
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const Expr* ca = ctor->getArg(i);
                if (!ca || isa<CXXDefaultArgExpr>(ca)) continue;
                const ParmVarDecl* cp =
                    (cd && i < cd->getNumParams()) ? cd->getParamDecl(i) : nullptr;
                const bool child_moved =
                    !ca->isLValue() ||
                    (cp && cp->getType()->isRValueReferenceType() &&
                     !cp->getType().getNonReferenceType().isConstQualified());
                collect_inserted_smart_ptr_states(ca, child_moved,
                                                  /*allow_raw_ptr_adopt=*/direct_sp_elem &&
                                                      is_std_inline_owning_wrapper_record(crd),
                                                  direct_sp_is_shared, st, incoming);
            }
            for (const auto& dk : incoming.composite_detach_keys) {
                set_smart_ptr_pointee_exact(dk.first, SmartPtrPointeeState::make_empty(dk.second),
                                            st);
            }
            if (!incoming.states.empty()) {
                store_container_elem_smart_ptrs(dst_cks, /*obj_may_unknown=*/false,
                                                incoming.states, /*shift_const_indices=*/false,
                                                st);
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(stripped)) {
            if (const auto ep = st.expr_pointees.find(call); ep != st.expr_pointees.end()) {
                const ContainerKeyList dst_cks{dst_ck};
                llvm::SmallVector<SmartPtrPointeeState, 1> single{ep->second};
                store_container_elem_smart_ptrs(dst_cks, /*obj_may_unknown=*/false, single,
                                                /*shift_const_indices=*/false, st);
                return;
            }
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                (callee->getName() == "make_pair" || callee->getName() == "make_tuple")) {
                for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                    const Expr* arg_i = call->getArg(i);
                    if (!arg_i || tuple_type_element_is_reference(canon, i)) continue;
                    ContainerKey elem_ck = dst_ck;
                    if (elem_ck.steps.size() >= kMaxContainerPathDepth) continue;
                    elem_ck.steps.push_back(ContainerStep::make_index(i));
                    QualType elem_ty = extract_tuple_type_element_type(canon, i);
                    if (elem_ty.isNull()) elem_ty = arg_i->getType().getNonReferenceType();
                    install_smart_ptr_subobjects_from_expr(elem_ck, elem_ty, arg_i, st, depth + 1);
                }
                return;
            }
        }

        if (const auto* ile = dyn_cast<InitListExpr>(stripped)) {
            if (rd && rd->hasDefinition() && !is_std_array_type(canon)) {
                unsigned idx = 0;
                for (const FieldDecl* fd : rd->fields()) {
                    if (idx >= ile->getNumInits()) break;
                    const Expr* elem_init = ile->getInit(idx++);
                    if (!fd || !elem_init || fd->getType()->isReferenceType()) continue;
                    ContainerKey field_ck = dst_ck;
                    if (field_ck.steps.size() >= kMaxContainerPathDepth) continue;
                    field_ck.steps.push_back(make_member_container_step(fd));
                    install_smart_ptr_subobjects_from_expr(field_ck, fd->getType(), elem_init, st,
                                                           depth + 1);
                }
            } else if (is_std_array_type(canon) || canon->isArrayType()) {
                const InitListExpr* elems = ile;
                if (is_std_array_type(canon) && elems->getNumInits() == 1) {
                    if (const auto* inner = dyn_cast_or_null<InitListExpr>(
                            strip_transparent(elems->getInit(0)))) {
                        elems = inner;
                    }
                }
                for (unsigned i = 0; i < elems->getNumInits(); ++i) {
                    const Expr* elem_init = elems->getInit(i);
                    if (!elem_init) continue;
                    ContainerKey elem_ck = dst_ck;
                    if (elem_ck.steps.size() >= kMaxContainerPathDepth) continue;
                    elem_ck.steps.push_back(ContainerStep::make_index(i));
                    install_smart_ptr_subobjects_from_expr(
                        elem_ck, elem_init->getType().getNonReferenceType(), elem_init, st,
                        depth + 1);
                }
            }
        }
    }

    void update_smart_ptr_for_decl(const ValueDecl* cvd, const Expr* init, CfgState& st) const {
        if (!cvd) return;
        // Clear any stale entries rooted at `cvd` (e.g. loop re-entry).
        st.smart_ptr_pointees.erase(
            std::remove_if(st.smart_ptr_pointees.begin(), st.smart_ptr_pointees.end(),
                           [&](const std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                               return entry.first.base == cvd;
                           }),
            st.smart_ptr_pointees.end());
        st.weak_ptr_pointees.erase(
            std::remove_if(st.weak_ptr_pointees.begin(), st.weak_ptr_pointees.end(),
                           [&](const std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                               return entry.first.base == cvd;
                           }),
            st.weak_ptr_pointees.end());

        const QualType vty = cvd->getType();
        const bool is_ext_temp = is_lifetime_extended_temp_ref(dyn_cast<VarDecl>(cvd));
        if (vty.isNull() || (vty->isReferenceType() && !is_ext_temp)) return;
        install_smart_ptr_subobjects_from_expr(ContainerKey{cvd, {}}, vty.getNonReferenceType(),
                                               init, st);
        install_weak_ptr_subobjects_from_expr(ContainerKey{cvd, {}}, vty.getNonReferenceType(),
                                              init, st);
    }

    void update_smart_ptr_for_decomposition(const DecompositionDecl* dd,
                                            const Expr* init,
                                            CfgState& st) const {
        if (!dd) return;
        const ValueDecl* cdd = canonical_value_decl(dd);
        llvm::SmallVector<const ValueDecl*, 4> clear_bases;
        clear_bases.push_back(cdd);
        for (const BindingDecl* bd : dd->flat_bindings()) {
            if (bd) clear_bases.push_back(canonical_value_decl(bd));
        }
        st.smart_ptr_pointees.erase(
            std::remove_if(st.smart_ptr_pointees.begin(), st.smart_ptr_pointees.end(),
                           [&](const std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                               return llvm::is_contained(clear_bases, entry.first.base);
                           }),
            st.smart_ptr_pointees.end());
        st.weak_ptr_pointees.erase(
            std::remove_if(st.weak_ptr_pointees.begin(), st.weak_ptr_pointees.end(),
                           [&](const std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                               return llvm::is_contained(clear_bases, entry.first.base);
                           }),
            st.weak_ptr_pointees.end());

        if (!init || is_reference_to_existing_object(dd)) return;

        const QualType dd_ty = dd->getType().getNonReferenceType().getCanonicalType();
        const Expr* stripped = strip_smart_ptr_value_wrappers(init);
        if (!stripped) return;

        auto bind_from_elem_expr = [&](const ValueDecl* cbd, const CXXRecordDecl* brd,
                                       const Expr* elem_init) {
            const bool is_shared = is_std_shared_ptr_record(brd);
            if (!elem_init) {
                SmartPtrPointeeState def_state =
                    SmartPtrPointeeState::make_single(make_alloc_site_key(cbd), is_shared);
                def_state.may_be_empty = true;
                set_smart_ptr_pointee_exact(ContainerKey{cbd, {}}, def_state, st);
                return;
            }
            const auto ep = st.expr_pointees.find(elem_init);
            SmartPtrPointeeState state =
                (ep != st.expr_pointees.end())
                    ? ep->second
                    : extract_smart_ptr_value_pointees(
                          elem_init, is_shared, elem_init, st, nullptr, nullptr,
                          /*materialize_src_if_shared=*/is_shared);
            state.is_shared = is_shared;
            set_smart_ptr_pointee_exact(ContainerKey{cbd, {}}, state, st);
        };

        // Check for composite copy/move from an existing tracked object (e.g.
        // `auto [u, n] = std::move(p);` or `auto [u, n] = p;`).
        const Expr* composite_src = nullptr;
        bool composite_moves = false;
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(stripped)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (cd && ctor->getNumArgs() == 1 &&
                (cd->isCopyOrMoveConstructor() ||
                 (cd->getNumParams() >= 1 &&
                  cd->getParamDecl(0)->getType().getNonReferenceType().getCanonicalType() ==
                      dd_ty))) {
                const ParmVarDecl* p0 = cd->getNumParams() >= 1 ? cd->getParamDecl(0) : nullptr;
                composite_src = ctor->getArg(0);
                composite_moves =
                    cd->isMoveConstructor() ||
                    (p0 && p0->getType()->isRValueReferenceType() &&
                     !p0->getType().getNonReferenceType().isConstQualified());
            }
        }
        if (composite_src) {
            ContainerKeyList src_base_cks;
            extract_container_keys(composite_src, st, src_base_cks);
            if (!src_base_cks.empty()) {
                const bool src_unk = expr_container_may_be_unknown(composite_src, st);
                unsigned idx = 0;
                for (const BindingDecl* bd : dd->flat_bindings()) {
                    const unsigned cur_idx = idx++;
                    if (!bd) continue;
                    if (tuple_type_element_is_reference(dd_ty, cur_idx)) continue;
                    const QualType bty = bd->getType().getNonReferenceType().getCanonicalType();
                    const CXXRecordDecl* brd = bty->getAsCXXRecordDecl();

                    ContainerStep step = ContainerStep::make_index(static_cast<int64_t>(cur_idx));
                    if (const Expr* binding_expr = strip_place_casts(bd->getBinding())) {
                        if (const auto* me = dyn_cast<MemberExpr>(binding_expr)) {
                            if (const auto* fd =
                                    dyn_cast_or_null<FieldDecl>(me->getMemberDecl())) {
                                step = make_member_container_step(fd);
                            }
                        }
                    }
                    ContainerKeyList elem_src_cks;
                    append_container_step(src_base_cks, step, elem_src_cks);
                    if (!is_std_owning_smart_ptr_record(brd)) {
                        if (is_std_weak_ptr_record(brd)) {
                            SmartPtrPointeeState wp_state =
                                resolve_weak_ptr_pointee_state(elem_src_cks, src_unk, st);
                            if (composite_moves) {
                                detach_weak_ptr_owners(elem_src_cks, src_unk, st);
                            }
                            set_weak_ptr_pointee_exact(ContainerKey{canonical_value_decl(bd), {}},
                                                       wp_state, st);
                            continue;
                        }
                        if (is_exact_single_container_key(elem_src_cks) && !src_unk && brd) {
                            materialize_record_smart_ptr_fields_if_needed(elem_src_cks[0], brd, st);
                        }
                        const ContainerKeyList dst_cks{ContainerKey{canonical_value_decl(bd), {}}};
                        relocate_smart_ptr_subtrees(elem_src_cks, src_unk, dst_cks,
                                                    /*dst_may_unknown=*/false, composite_moves,
                                                    /*erase_first_const_index=*/false, st);
                        relocate_weak_ptr_subtrees(elem_src_cks, src_unk, dst_cks,
                                                   /*dst_may_unknown=*/false, composite_moves, st);
                        continue;
                    }
                    const bool is_shared = is_std_shared_ptr_record(brd);
                    if (!composite_moves && is_shared &&
                        is_exact_single_container_key(elem_src_cks) && !src_unk &&
                        !find_smart_ptr_pointee(elem_src_cks[0], st)) {
                        set_smart_ptr_pointee_exact(
                            elem_src_cks[0],
                            SmartPtrPointeeState::make_single(
                                make_default_smart_ptr_pointee_key(elem_src_cks[0]),
                                /*shared=*/true),
                            st);
                    }
                    SmartPtrPointeeState state =
                        resolve_smart_ptr_pointee_state(elem_src_cks, src_unk, is_shared, st);
                    if (composite_moves) {
                        detach_smart_ptr_owners(elem_src_cks, src_unk, is_shared, st);
                    }
                    set_smart_ptr_pointee_exact(ContainerKey{canonical_value_decl(bd), {}}, state,
                                                st);
                }
                return;
            }
        }

        // Direct element-wise initializers (`std::pair(...)`, `std::tuple(...)`,
        // `std::make_pair(...)`, `std::make_tuple(...)`, aggregate `InitListExpr`, `std::array`).
        const Expr* const* elem_inits = nullptr;
        unsigned num_elem_inits = 0;
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(stripped)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* crd = cd ? cd->getParent() : nullptr;
            if (crd && crd->isInStdNamespace() && crd->getIdentifier() &&
                (crd->getName() == "pair" || crd->getName() == "tuple")) {
                elem_inits = ctor->getArgs();
                num_elem_inits = ctor->getNumArgs();
            }
        } else if (const auto* call = dyn_cast<CallExpr>(stripped)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                (callee->getName() == "make_pair" || callee->getName() == "make_tuple")) {
                elem_inits = call->getArgs();
                num_elem_inits = call->getNumArgs();
            }
        } else if (const auto* ile = dyn_cast<InitListExpr>(stripped)) {
            const InitListExpr* elems = ile;
            if (is_std_array_type(dd_ty) && elems->getNumInits() == 1) {
                if (const auto* inner =
                        dyn_cast_or_null<InitListExpr>(strip_transparent(elems->getInit(0)))) {
                    elems = inner;
                }
            }
            elem_inits = elems->getInits();
            num_elem_inits = elems->getNumInits();
        }

        unsigned idx = 0;
        for (const BindingDecl* bd : dd->flat_bindings()) {
            const unsigned cur_idx = idx++;
            if (!bd) continue;
            if (tuple_type_element_is_reference(dd_ty, cur_idx)) continue;
            const QualType bty = bd->getType().getNonReferenceType().getCanonicalType();
            const CXXRecordDecl* brd = bty->getAsCXXRecordDecl();
            const Expr* elem_init =
                (elem_inits && cur_idx < num_elem_inits) ? elem_inits[cur_idx] : nullptr;
            if (is_std_owning_smart_ptr_record(brd)) {
                bind_from_elem_expr(canonical_value_decl(bd), brd, elem_init);
            } else if (elem_init) {
                install_smart_ptr_subobjects_from_expr(ContainerKey{canonical_value_decl(bd), {}},
                                                       bty, elem_init, st);
                install_weak_ptr_subobjects_from_expr(ContainerKey{canonical_value_decl(bd), {}},
                                                      bty, elem_init, st);
            } else if (is_std_weak_ptr_record(brd)) {
                set_weak_ptr_pointee_exact(ContainerKey{canonical_value_decl(bd), {}},
                                           SmartPtrPointeeState::make_empty(/*shared=*/true), st);
            }
        }
    }

    static bool is_non_owning_local_storage_type(QualType qt) {
        if (qt.isNull() || qt->isReferenceType()) return true;
        const QualType canon = qt.getCanonicalType();
        if (canon->isPointerType()) return true;
        return is_non_owning_view_type(canon) || is_non_owning_element_proxy_type(canon) ||
               is_iterator_like_type(canon) || is_std_reference_wrapper_type(canon);
    }

    void destroy_local_var_at_scope_exit(const VarDecl* vd, CfgState& st) const {
        if (!vd) return;
        const VarDecl* cvd = canonical_var_decl(vd);
        if (!cvd || !cvd->hasLocalStorage()) return;
        const bool is_ext_temp = is_lifetime_extended_temp_ref(cvd);
        if (const auto* dd = dyn_cast<DecompositionDecl>(cvd)) {
            if (is_reference_to_existing_object(dd)) return;
        } else if (cvd->getType()->isReferenceType() && !is_ext_temp) {
            return;
        }

        llvm::SmallVector<const ValueDecl*, 4> dying_bases;
        dying_bases.push_back(cvd);
        if (const auto* dd = dyn_cast<DecompositionDecl>(cvd)) {
            for (const BindingDecl* bd : dd->flat_bindings()) {
                if (bd) dying_bases.push_back(canonical_value_decl(bd));
            }
        }

        llvm::SmallVector<std::pair<ContainerKey, SmartPtrPointeeState>, 4> destroyed;
        bool had_direct_entry = false;
        st.smart_ptr_pointees.erase(
            std::remove_if(st.smart_ptr_pointees.begin(), st.smart_ptr_pointees.end(),
                           [&](const std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                               if (!llvm::is_contained(dying_bases, entry.first.base)) {
                                   return false;
                               }
                               if (entry.first.base == cvd && entry.first.steps.empty()) {
                                   had_direct_entry = true;
                               }
                               destroyed.push_back(entry);
                               return true;
                           }),
            st.smart_ptr_pointees.end());
        st.weak_ptr_pointees.erase(
            std::remove_if(st.weak_ptr_pointees.begin(), st.weak_ptr_pointees.end(),
                           [&](const std::pair<ContainerKey, SmartPtrPointeeState>& entry) {
                               return llvm::is_contained(dying_bases, entry.first.base);
                           }),
            st.weak_ptr_pointees.end());

        const ContainerKeyList empty_excl;
        for (const auto& entry : destroyed) {
            invalidate_smart_ptr_pointees(entry.second.keys, entry.second.is_shared, empty_excl,
                                          st);
        }

        if (!had_direct_entry && !isa<DecompositionDecl>(cvd)) {
            const QualType vty = cvd->getType().getNonReferenceType().getCanonicalType();
            const CXXRecordDecl* rd = vty->getAsCXXRecordDecl();
            if (is_std_owning_smart_ptr_record(rd)) {
                ContainerKeyList fallback;
                fallback.push_back(make_default_smart_ptr_pointee_key(ContainerKey{cvd, {}}));
                invalidate_smart_ptr_pointees(fallback, is_std_shared_ptr_record(rd), empty_excl,
                                              st);
            }
        }

        // Invalidate aliases of the dying local object's own storage and direct value
        // subobjects, while excluding references, pointers, non-owning views/proxies/iterators,
        // and indirectly owned pointees (`ContainerKey::is_prefix_of` refuses to cross
        // pointer/reference fields or indirect smart-pointer/element steps).
        if (const auto* dd = dyn_cast<DecompositionDecl>(cvd)) {
            const QualType dd_ty = dd->getType().getNonReferenceType().getCanonicalType();
            if (!is_non_owning_local_storage_type(dd->getType())) {
                st.invalidate_container(ContainerKey{cvd, {}});
            }
            unsigned idx = 0;
            for (const BindingDecl* bd : dd->flat_bindings()) {
                const unsigned cur_idx = idx++;
                if (!bd) continue;
                if (tuple_type_element_is_reference(dd_ty, cur_idx) ||
                    is_non_owning_local_storage_type(bd->getType())) {
                    continue;
                }
                st.invalidate_container(ContainerKey{canonical_value_decl(bd), {}});
            }
        } else if (!is_non_owning_local_storage_type(cvd->getType())) {
            st.invalidate_container(ContainerKey{cvd, {}});
        }
    }

    // Extract possible ContainerKey(s) from an expression referencing a container variable,
    // member field, or element accessed via subscript / `at` / `front` / `back` / iterator deref.
    void extract_container_keys(const Expr* e,
                                const CfgState& st,
                                ContainerKeyList& out) const {
        e = strip_place_casts(e);
        if (!e) return;

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                extract_container_keys(*cval ? cond->getTrueExpr() : cond->getFalseExpr(), st, out);
                return;
            }
            extract_container_keys(cond->getTrueExpr(), st, out);
            extract_container_keys(cond->getFalseExpr(), st, out);
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_container_keys(bo->getRHS(), st, out);
            } else if (bo->getOpcode() == BO_Assign) {
                const QualType ty = bo->getType().getNonReferenceType().getCanonicalType();
                if (ty->isPointerType() && !ty->isFunctionPointerType()) {
                    TrackedKeySet ptr_info;
                    extract_container_ptr_keys(bo, st, ptr_info);
                    if (!ptr_info.keys.empty()) {
                        for (const ContainerKey& ck : ptr_info.keys) {
                            add_unique_container_key(out, ck);
                        }
                        return;
                    }
                }
                extract_container_keys(bo->getLHS(), st, out);
            }
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                const QualType ty = uo->getType().getNonReferenceType().getCanonicalType();
                if (ty->isPointerType() && !ty->isFunctionPointerType()) {
                    TrackedKeySet ptr_info;
                    extract_container_ptr_keys(uo, st, ptr_info);
                    if (!ptr_info.keys.empty()) {
                        for (const ContainerKey& ck : ptr_info.keys) {
                            add_unique_container_key(out, ck);
                        }
                        return;
                    }
                }
                extract_container_keys(uo->getSubExpr(), st, out);
                return;
            }
            if (uo->getOpcode() == UO_AddrOf) {
                TrackedKeySet ptr_info;
                extract_container_ptr_keys(uo, st, ptr_info);
                for (const ContainerKey& ck : ptr_info.keys) {
                    add_unique_container_key(out, ck);
                }
                return;
            }
            return;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (const Expr* arr_base = unwrap_array_decay(ase->getBase())) {
                ContainerKeyList base_keys;
                extract_container_keys(arr_base, st, base_keys);
                const QualType elem_ty = ase->getType().getNonReferenceType().getCanonicalType();
                append_container_step(base_keys,
                                      extract_subscript_step(ase->getIdx(),
                                                             elem_ty->isPointerType()),
                                      out);
                return;
            }
            extract_container_keys(ase->getBase(), st, out);
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                const QualType ty = call->getType().getNonReferenceType().getCanonicalType();
                if (ty->isPointerType() && !ty->isFunctionPointerType()) {
                    TrackedKeySet ptr_info;
                    extract_container_ptr_keys(call, st, ptr_info);
                    if (!ptr_info.keys.empty()) {
                        for (const ContainerKey& ck : ptr_info.keys) {
                            add_unique_container_key(out, ck);
                        }
                        return;
                    }
                }
                extract_iter_move_container_keys(iter_arg, call->getType(), st, out);
                return;
            }
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                extract_container_keys(ocall->getArg(0), st, out);
                return;
            }
            const OverloadedOperatorKind ook = ocall->getOperator();
            if (ook == OO_Subscript && ocall->getNumArgs() >= 2) {
                const Expr* recv = ocall->getArg(0);
                ContainerKeyList base_keys;
                extract_subscript_base_keys(recv, st, base_keys);
                const QualType elem_ty = ocall->getType().getNonReferenceType().getCanonicalType();
                if (is_std_owning_smart_ptr_record(unwrapped_receiver_record(recv, false))) {
                    resolve_smart_ptr_stored_deref_keys(
                        recv, extract_subscript_step(ocall->getArg(1), elem_ty->isPointerType()),
                        /*use_subscript_base=*/true, st, out);
                    return;
                }
                append_container_step(base_keys,
                                      extract_subscript_step(ocall->getArg(1),
                                                             elem_ty->isPointerType()),
                                      out);
                return;
            }
            if ((ook == OO_Star || ook == OO_Arrow) && ocall->getNumArgs() == 1) {
                const Expr* recv = ocall->getArg(0);
                const CXXRecordDecl* recv_rd = unwrapped_receiver_record(recv, false);
                QualType elem_ty = ocall->getType().getNonReferenceType().getCanonicalType();
                if (ook == OO_Arrow && elem_ty->isPointerType()) {
                    elem_ty = elem_ty->getPointeeType().getCanonicalType();
                }
                if (is_std_inline_owning_wrapper_record(recv_rd)) {
                    ContainerKeyList base_keys;
                    extract_container_keys(recv, st, base_keys);
                    append_container_step(base_keys,
                                          ContainerStep::make_wildcard(elem_ty->isPointerType()),
                                          out);
                    return;
                }
                if (is_std_owning_smart_ptr_record(recv_rd)) {
                    resolve_smart_ptr_stored_deref_keys(
                        recv, ContainerStep::make_wildcard(elem_ty->isPointerType()),
                        /*use_subscript_base=*/false, st, out);
                    return;
                }
                ContainerKeyList origins;
                extract_alias_origins(recv, st, origins, false);
                if (!origins.empty()) {
                    const bool is_iter_recv =
                        recv && (is_iterator_like_type(recv->getType()) ||
                                 expr_produces_iterator(recv, st));
                    append_container_step(
                        origins,
                        ContainerStep::make_wildcard(elem_ty->isPointerType() || !is_iter_recv),
                        out);
                }
                return;
            }
            return;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj) {
                const auto* me =
                    dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                const bool is_arrow = me && me->isArrow();
                const CXXRecordDecl* recv_rd = unwrapped_receiver_record(obj, is_arrow);
                const QualType elem_ty = mcall->getType().getNonReferenceType().getCanonicalType();
                const bool indirect = elem_ty->isPointerType();
                const OverloadedOperatorKind ook = md->getOverloadedOperator();
                if (ook == OO_Subscript && mcall->getNumArgs() >= 1) {
                    ContainerKeyList base_keys;
                    extract_subscript_base_keys(obj, st, base_keys);
                    if (is_std_owning_smart_ptr_record(recv_rd)) {
                        resolve_smart_ptr_stored_deref_keys(
                            obj, extract_subscript_step(mcall->getArg(0), indirect),
                            /*use_subscript_base=*/true, st, out);
                        return;
                    }
                    append_container_step(base_keys,
                                          extract_subscript_step(mcall->getArg(0), indirect), out);
                    return;
                }
                if ((ook == OO_Star || ook == OO_Arrow) && mcall->getNumArgs() == 0) {
                    QualType deref_ty = elem_ty;
                    if (ook == OO_Arrow && deref_ty->isPointerType()) {
                        deref_ty = deref_ty->getPointeeType().getCanonicalType();
                    }
                    if (is_std_inline_owning_wrapper_record(recv_rd)) {
                        ContainerKeyList base_keys;
                        extract_subscript_base_keys(obj, st, base_keys);
                        append_container_step(
                            base_keys, ContainerStep::make_wildcard(deref_ty->isPointerType()),
                            out);
                        return;
                    }
                    if (is_std_owning_smart_ptr_record(recv_rd)) {
                        resolve_smart_ptr_stored_deref_keys(
                            obj, ContainerStep::make_wildcard(deref_ty->isPointerType()),
                            /*use_subscript_base=*/true, st, out);
                        return;
                    }
                }
                if (md->getIdentifier()) {
                    const llvm::StringRef name = md->getName();
                    if (name == "at" && mcall->getNumArgs() >= 1) {
                        ContainerKeyList base_keys;
                        extract_subscript_base_keys(obj, st, base_keys);
                        append_container_step(base_keys,
                                              extract_subscript_step(mcall->getArg(0), indirect),
                                              out);
                        return;
                    }
                    if (name == "front" && mcall->getNumArgs() == 0) {
                        ContainerKeyList base_keys;
                        extract_subscript_base_keys(obj, st, base_keys);
                        append_container_step(base_keys, ContainerStep::make_index(0, indirect),
                                              out);
                        return;
                    }
                    if ((name == "back" || name == "top") && mcall->getNumArgs() == 0) {
                        ContainerKeyList base_keys;
                        extract_subscript_base_keys(obj, st, base_keys);
                        append_container_step(base_keys, ContainerStep::make_wildcard(indirect),
                                              out);
                        return;
                    }
                    if ((name == "emplace_back" || name == "emplace_front" || name == "emplace") &&
                        md->getReturnType()->isReferenceType()) {
                        ContainerKeyList base_keys;
                        extract_subscript_base_keys(obj, st, base_keys);
                        append_container_step(base_keys, ContainerStep::make_wildcard(indirect),
                                              out);
                        return;
                    }
                    if ((name == "value" || name == "error") && mcall->getNumArgs() == 0 &&
                        md->getReturnType()->isReferenceType() &&
                        is_std_inline_owning_wrapper_record(recv_rd)) {
                        ContainerKeyList base_keys;
                        extract_subscript_base_keys(obj, st, base_keys);
                        append_container_step(base_keys, ContainerStep::make_wildcard(indirect),
                                              out);
                        return;
                    }
                    if ((name == "get" ||
                         (name == "release" && is_std_unique_ptr_record(recv_rd))) &&
                        mcall->getNumArgs() == 0 && is_std_owning_smart_ptr_record(recv_rd)) {
                        if (const auto* pt = elem_ty->getAs<PointerType>()) {
                            const QualType pointee = pt->getPointeeType().getCanonicalType();
                            if (is_container_record_type(pointee)) {
                                if (name == "release") {
                                    const auto ep = st.expr_pointees.find(mcall);
                                    if (ep != st.expr_pointees.end()) {
                                        append_smart_ptr_stored_deref_keys(
                                            ep->second,
                                            ContainerStep::make_wildcard(/*indirect=*/false), out);
                                        return;
                                    }
                                }
                                resolve_smart_ptr_stored_deref_keys(
                                    obj, ContainerStep::make_wildcard(/*indirect=*/false),
                                    /*use_subscript_base=*/true, st, out);
                                return;
                            }
                        }
                    }
                    if (const auto* pt = elem_ty->getAs<PointerType>()) {
                        const QualType pointee = pt->getPointeeType().getCanonicalType();
                        if (is_container_record_type(pointee) && is_container_alias_method(md)) {
                            ContainerKeyList base_keys;
                            extract_subscript_base_keys(obj, st, base_keys);
                            append_container_step(base_keys, ContainerStep::make_wildcard(false),
                                                  out);
                            return;
                        }
                    }
                }
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const auto expit = st.exchange_ptr_aliases.find(call);
            if (expit != st.exchange_ptr_aliases.end()) {
                for (const ContainerKey& ck : expit->second.keys) {
                    add_unique_container_key(out, ck);
                }
                return;
            }
            const auto exit = st.exchange_aliases.find(call);
            if (exit != st.exchange_aliases.end()) {
                const QualType cty =
                    call->getType().getNonReferenceType().getCanonicalType();
                if (const auto* pt = cty->getAs<PointerType>()) {
                    const QualType pointee = pt->getPointeeType().getCanonicalType();
                    if (is_container_record_type(pointee) && !exit->second.info.origins.empty()) {
                        append_container_step(exit->second.info.origins,
                                              ContainerStep::make_wildcard(false), out);
                        return;
                    }
                }
            }
            if (call->getNumArgs() == 1) {
                if (is_std_identity_ref_call(call)) {
                    extract_container_keys(call->getArg(0), st, out);
                    return;
                }
                if (is_std_pointer_identity_call(call)) {
                    TrackedKeySet ptr_info;
                    extract_container_ptr_keys(call, st, ptr_info);
                    for (const ContainerKey& ck : ptr_info.keys) {
                        add_unique_container_key(out, ck);
                    }
                    return;
                }
                if (const FunctionDecl* callee = call->getDirectCallee()) {
                    const bool is_addressof =
                        (callee->isInStdNamespace() && callee->getIdentifier() &&
                         callee->getName() == "addressof") ||
                        callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                    if (is_addressof) {
                        TrackedKeySet ptr_info;
                        extract_container_ptr_keys(call, st, ptr_info);
                        for (const ContainerKey& ck : ptr_info.keys) {
                            add_unique_container_key(out, ck);
                        }
                        return;
                    }
                }
                if (is_std_variant_get_call(call) || is_std_any_cast_ref_call(call)) {
                    const QualType elem_ty =
                        call->getType().getNonReferenceType().getCanonicalType();
                    ContainerKeyList base_keys;
                    extract_container_keys(call->getArg(0), st, base_keys);
                    append_container_step(base_keys,
                                          ContainerStep::make_wildcard(elem_ty->isPointerType()),
                                          out);
                    return;
                }
                if (is_std_variant_get_if_call(call) || is_std_any_cast_ptr_call(call)) {
                    const QualType ret_ty =
                        call->getType().getNonReferenceType().getCanonicalType();
                    if (const auto* pt = ret_ty->getAs<PointerType>()) {
                        const QualType pointee = pt->getPointeeType().getCanonicalType();
                        if (is_container_record_type(pointee)) {
                            ContainerKeyList base_keys;
                            extract_container_keys(call->getArg(0), st, base_keys);
                            append_container_step(base_keys, ContainerStep::make_wildcard(false),
                                                  out);
                        }
                    }
                    return;
                }
                if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                    TupleElementContainerRefList crefs;
                    extract_tuple_elem_container_refs(call->getArg(0), st, crefs);
                    bool found = false;
                    for (const TupleElementContainerRef& entry : crefs) {
                        if (entry.index != *idx) continue;
                        for (const ContainerKey& ck : entry.keys.keys) {
                            add_unique_container_key(out, ck);
                            found = true;
                        }
                    }
                    if (found) return;

                    TupleElementAliasRefList arefs;
                    extract_tuple_elem_alias_refs(call->getArg(0), st, arefs);
                    for (const TupleElementAliasRef& entry : arefs) {
                        if (entry.index != *idx) continue;
                        for (const AliasTarget& at : entry.targets.targets) {
                            if (at.tuple_index) continue;
                            const auto pit = st.ptr_aliases.find(at.var);
                            if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                                for (const ContainerKey& ck : pit->second.keys) {
                                    add_unique_container_key(out, ck);
                                    found = true;
                                }
                                continue;
                            }
                            const QualType vty =
                                at.var->getType().getNonReferenceType().getCanonicalType();
                            if (const auto* pt = vty->getAs<PointerType>()) {
                                const QualType pointee = pt->getPointeeType().getCanonicalType();
                                if (is_container_record_type(pointee)) {
                                    const auto ait = st.aliases.find(at.var);
                                    if (ait != st.aliases.end() && !ait->second.origins.empty()) {
                                        append_container_step(ait->second.origins,
                                                              ContainerStep::make_wildcard(false),
                                                              out);
                                        found = true;
                                    } else if (isa<ParmVarDecl>(at.var)) {
                                        add_unique_container_key(out, ContainerKey{at.var, {}});
                                        found = true;
                                    }
                                }
                            }
                        }
                    }
                    if (found) return;

                    if (!std_get_element_is_reference(call->getArg(0), *idx)) {
                        const QualType elem_ty =
                            call->getType().getNonReferenceType().getCanonicalType();
                        if (is_container_record_type(elem_ty) || elem_ty->isArrayType()) {
                            ContainerKeyList base_keys;
                            extract_container_keys(call->getArg(0), st, base_keys);
                            append_container_step(
                                base_keys,
                                ContainerStep::make_index(static_cast<int64_t>(*idx), false), out);
                            return;
                        }
                    }
                }
            }
            return;
        }

        if (isa<CXXThisExpr>(e)) {
            add_unique_container_key(out, ContainerKey{nullptr, {}});
            return;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* vd = canonical_value_decl(dre->getDecl());
            if (!vd) return;
            const auto rit = st.container_refs.find(vd);
            if (rit != st.container_refs.end() && !rit->second.keys.empty()) {
                for (const ContainerKey& ck : rit->second.keys) {
                    add_unique_container_key(out, ck);
                }
                return;
            }
            const auto pit = st.ptr_aliases.find(vd);
            if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                for (const ContainerKey& ck : pit->second.keys) {
                    add_unique_container_key(out, ck);
                }
                return;
            }
            const auto arit = st.alias_refs.find(vd);
            if (arit != st.alias_refs.end()) {
                bool found = false;
                for (const AliasTarget& at : arit->second.targets) {
                    if (at.tuple_index) continue;
                    const auto tpit = st.ptr_aliases.find(at.var);
                    if (tpit != st.ptr_aliases.end() && !tpit->second.keys.empty()) {
                        for (const ContainerKey& ck : tpit->second.keys) {
                            add_unique_container_key(out, ck);
                            found = true;
                        }
                        continue;
                    }
                    const QualType aty = at.var->getType().getNonReferenceType().getCanonicalType();
                    if (const auto* pt = aty->getAs<PointerType>()) {
                        const QualType pointee = pt->getPointeeType().getCanonicalType();
                        if (is_container_record_type(pointee)) {
                            const auto ait = st.aliases.find(at.var);
                            if (ait != st.aliases.end() && !ait->second.origins.empty()) {
                                append_container_step(ait->second.origins,
                                                      ContainerStep::make_wildcard(false), out);
                                found = true;
                            } else if (isa<ParmVarDecl>(at.var)) {
                                add_unique_container_key(out, ContainerKey{at.var, {}});
                                found = true;
                            }
                        }
                    }
                }
                if (found) return;
            }
            const QualType vty = vd->getType().getNonReferenceType().getCanonicalType();
            if (const auto* pt = vty->getAs<PointerType>()) {
                const QualType pointee = pt->getPointeeType().getCanonicalType();
                if (is_container_record_type(pointee)) {
                    const auto ait = st.aliases.find(vd);
                    if (ait != st.aliases.end() && !ait->second.origins.empty()) {
                        append_container_step(ait->second.origins,
                                              ContainerStep::make_wildcard(false), out);
                        return;
                    }
                }
            }
            add_unique_container_key(out, ContainerKey{vd, {}});
            return;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
            if (!fd) return;
            if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                TupleElementContainerRefList crefs;
                extract_tuple_elem_container_refs_from_base(me->getBase(), me->isArrow(), st, crefs);
                bool found = false;
                for (const TupleElementContainerRef& entry : crefs) {
                    if (entry.index != *fidx) continue;
                    for (const ContainerKey& ck : entry.keys.keys) {
                        add_unique_container_key(out, ck);
                        found = true;
                    }
                }
                if (found) return;

                TupleElementAliasRefList arefs;
                extract_tuple_elem_alias_refs_from_base(me->getBase(), me->isArrow(), st, arefs);
                for (const TupleElementAliasRef& entry : arefs) {
                    if (entry.index != *fidx) continue;
                    for (const AliasTarget& at : entry.targets.targets) {
                        if (at.tuple_index) continue;
                        const auto tpit = st.ptr_aliases.find(at.var);
                        if (tpit != st.ptr_aliases.end() && !tpit->second.keys.empty()) {
                            for (const ContainerKey& ck : tpit->second.keys) {
                                add_unique_container_key(out, ck);
                                found = true;
                            }
                        }
                    }
                }
                if (found) return;
            }
            fd = canonical_field_decl(fd);
            const Expr* base = strip_place_casts(me->getBase());
            if (!base) return;
            ContainerKeyList base_keys;
            extract_container_keys(base, st, base_keys);
            if (base_keys.empty() && me->isArrow()) {
                ContainerKeyList ptr_origins;
                extract_alias_origins(me->getBase(), st, ptr_origins, false, false);
                if (!ptr_origins.empty()) {
                    append_container_step(ptr_origins, ContainerStep::make_wildcard(false),
                                          base_keys);
                }
            }
            append_container_step(base_keys, make_member_container_step(fd), out);
            return;
        }
    }

    bool expr_container_may_be_unknown(const Expr* e, const CfgState& st) const {
        e = strip_place_casts(e);
        if (!e) return true;
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const auto expit = st.exchange_ptr_aliases.find(call);
            if (expit != st.exchange_ptr_aliases.end()) {
                return expit->second.may_be_unknown;
            }
            if (is_std_identity_ref_call(call)) {
                return expr_container_may_be_unknown(call->getArg(0), st);
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                TrackedKeySet ks;
                extract_container_ptr_keys(iter_arg, st, ks);
                return ks.may_be_unknown;
            }
            if (is_std_pointer_identity_call(call)) {
                TrackedKeySet ks;
                extract_container_ptr_keys(call, st, ks);
                return ks.may_be_unknown;
            }
            if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                TupleElementContainerRefList crefs;
                extract_tuple_elem_container_refs(call->getArg(0), st, crefs);
                for (const TupleElementContainerRef& entry : crefs) {
                    if (entry.index == *idx && entry.keys.may_be_unknown) return true;
                }
                TupleElementAliasRefList arefs;
                extract_tuple_elem_alias_refs(call->getArg(0), st, arefs);
                for (const TupleElementAliasRef& entry : arefs) {
                    if (entry.index != *idx) continue;
                    if (entry.targets.may_be_unknown) return true;
                    for (const AliasTarget& at : entry.targets.targets) {
                        if (at.tuple_index) return true;
                        const auto pit = st.ptr_aliases.find(at.var);
                        if (pit != st.ptr_aliases.end() && pit->second.may_be_unknown) return true;
                    }
                }
            }
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                TrackedKeySet ks;
                extract_container_ptr_keys(uo->getSubExpr(), st, ks);
                return ks.may_be_unknown;
            }
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (!unwrap_array_decay(ase->getBase())) {
                TrackedKeySet ks;
                extract_container_ptr_keys(ase->getBase(), st, ks);
                return ks.may_be_unknown;
            }
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            return expr_container_may_be_unknown(cond->getTrueExpr(), st) ||
                   expr_container_may_be_unknown(cond->getFalseExpr(), st);
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                return expr_container_may_be_unknown(bo->getRHS(), st);
            }
            if (bo->getOpcode() == BO_Assign) {
                const QualType ty = bo->getType().getNonReferenceType().getCanonicalType();
                if (ty->isPointerType() && !ty->isFunctionPointerType()) {
                    TrackedKeySet ks;
                    extract_container_ptr_keys(bo, st, ks);
                    return ks.may_be_unknown;
                }
                return expr_container_may_be_unknown(bo->getLHS(), st);
            }
            return false;
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                return expr_container_may_be_unknown(ocall->getArg(0), st);
            }
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                const auto rit = st.container_refs.find(vd);
                if (rit != st.container_refs.end()) return rit->second.may_be_unknown;
                const auto pit = st.ptr_aliases.find(vd);
                if (pit != st.ptr_aliases.end()) return pit->second.may_be_unknown;
                const auto arit = st.alias_refs.find(vd);
                if (arit != st.alias_refs.end()) {
                    if (arit->second.may_be_unknown) return true;
                    for (const AliasTarget& at : arit->second.targets) {
                        if (at.tuple_index) return true;
                        const auto tpit = st.ptr_aliases.find(at.var);
                        if (tpit != st.ptr_aliases.end() && tpit->second.may_be_unknown) {
                            return true;
                        }
                    }
                }
            }
        }
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                TupleElementContainerRefList crefs;
                extract_tuple_elem_container_refs_from_base(me->getBase(), me->isArrow(), st, crefs);
                for (const TupleElementContainerRef& entry : crefs) {
                    if (entry.index == *fidx && entry.keys.may_be_unknown) return true;
                }
            }
            if (me->isArrow()) {
                TrackedKeySet base_ks;
                extract_container_ptr_keys(me->getBase(), st, base_ks);
                if (base_ks.may_be_unknown) return true;
            }
            return expr_container_may_be_unknown(me->getBase(), st);
        }
        return false;
    }

    void extract_addr_of_record_keys(const Expr* sub,
                                     const CfgState& st,
                                     TrackedKeySet& out) const {
        sub = strip_place_casts(sub);
        if (!sub) {
            out.may_be_unknown = true;
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(sub)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_addr_of_record_keys(bo->getRHS(), st, out);
                return;
            }
            if (bo->getOpcode() == BO_Assign) {
                extract_addr_of_record_keys(bo->getLHS(), st, out);
                return;
            }
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(sub)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                extract_addr_of_record_keys(ocall->getArg(0), st, out);
                return;
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(sub)) {
            if (is_std_identity_ref_call(call)) {
                extract_addr_of_record_keys(call->getArg(0), st, out);
                return;
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                extract_container_ptr_keys(iter_arg, st, out);
                return;
            }
        }
        const QualType sub_ty = sub->getType().getNonReferenceType().getCanonicalType();
        if (!sub_ty->isRecordType() || is_non_owning_view_type(sub_ty) ||
            is_non_owning_element_proxy_type(sub_ty) || is_iterator_like_type(sub_ty)) {
            out.may_be_unknown = true;
            return;
        }
        if (const auto* sub_uo = dyn_cast<UnaryOperator>(sub)) {
            if (sub_uo->getOpcode() == UO_Deref) {
                extract_container_ptr_keys(sub_uo->getSubExpr(), st, out);
                return;
            }
        }
        if (const auto* sub_ase = dyn_cast<ArraySubscriptExpr>(sub)) {
            if (!unwrap_array_decay(sub_ase->getBase())) {
                extract_container_ptr_keys(sub_ase->getBase(), st, out);
                return;
            }
        }
        if (const auto* sub_dre = dyn_cast<DeclRefExpr>(sub)) {
            if (const ValueDecl* vd = canonical_value_decl(sub_dre->getDecl())) {
                const auto rit = st.container_refs.find(vd);
                if (rit != st.container_refs.end() && !rit->second.keys.empty()) {
                    out.join_from(rit->second);
                    return;
                }
            }
        }
        ContainerKeyList sub_keys;
        extract_container_keys(sub, st, sub_keys);
        if (sub_keys.empty()) {
            out.may_be_unknown = true;
            return;
        }
        if (expr_container_may_be_unknown(sub, st)) {
            out.may_be_unknown = true;
        }
        for (const ContainerKey& ck : sub_keys) {
            add_unique_container_key(out.keys, ck);
        }
    }

    // Extract underlying container storage key(s) from a pointer-to-container expression
    // such as `&v`, `std::addressof(v)`, `cond ? &a : &b`, or another tracked pointer `q = p`.
    void extract_container_ptr_keys(const Expr* e,
                                    const CfgState& st,
                                    TrackedKeySet& out) const {
        while (e) {
            e = strip_transparent(e);
            if (!e) {
                out.may_be_unknown = true;
                return;
            }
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
                        out.may_be_unknown = true;
                        return;
                }
            }
            break;
        }
        if (!e) {
            out.may_be_unknown = true;
            return;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            extract_container_ptr_keys(cond->getTrueExpr(), st, out);
            extract_container_ptr_keys(cond->getFalseExpr(), st, out);
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_container_ptr_keys(bo->getRHS(), st, out);
                return;
            }
            if (bo->getOpcode() == BO_Assign) {
                const VarDecl* lhs_vd = extract_direct_local_var(bo->getLHS());
                if (lhs_vd && !lhs_vd->getType()->isReferenceType() &&
                    (!isa<ParmVarDecl>(lhs_vd) || st.ptr_aliases.count(lhs_vd))) {
                    extract_container_ptr_keys(bo->getLHS(), st, out);
                } else {
                    extract_container_ptr_keys(bo->getRHS(), st, out);
                }
                return;
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_AddrOf) {
                extract_addr_of_record_keys(uo->getSubExpr(), st, out);
                return;
            }
            if (uo->getOpcode() == UO_Deref) {
                const AliasVarTargets ptr_targets =
                    resolve_alias_var_ptr_targets(uo->getSubExpr(), st);
                if (!ptr_targets.targets.empty()) {
                    if (!ptr_targets.is_must_alias) out.may_be_unknown = true;
                    for (const AliasTarget& at : ptr_targets.targets) {
                        if (at.tuple_index) {
                            out.may_be_unknown = true;
                            continue;
                        }
                        const auto pit = st.ptr_aliases.find(at.var);
                        if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                            out.join_from(pit->second);
                        } else {
                            out.may_be_unknown = true;
                        }
                    }
                    return;
                }
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj && mcall->getNumArgs() == 0) {
                const auto* me =
                    dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                const bool is_arrow = me && me->isArrow();
                const CXXRecordDecl* recv_rd = unwrapped_receiver_record(obj, is_arrow);
                const QualType ret_ty =
                    mcall->getType().getNonReferenceType().getCanonicalType();
                const auto* pt = ret_ty->getAs<PointerType>();
                if (pt && is_container_record_type(pt->getPointeeType().getCanonicalType())) {
                    const OverloadedOperatorKind ook = md->getOverloadedOperator();
                    if (is_std_owning_smart_ptr_record(recv_rd) &&
                        ((md->getIdentifier() &&
                          (md->getName() == "get" ||
                           (md->getName() == "release" && is_std_unique_ptr_record(recv_rd)))) ||
                         ook == OO_Arrow)) {
                        if (md->getIdentifier() && md->getName() == "release") {
                            const auto ep = st.expr_pointees.find(mcall);
                            if (ep != st.expr_pointees.end()) {
                                append_smart_ptr_stored_deref_keys(
                                    ep->second, ContainerStep::make_wildcard(/*indirect=*/false),
                                    out.keys, &out.may_be_unknown);
                                return;
                            }
                        }
                        resolve_smart_ptr_stored_deref_keys(
                            obj, ContainerStep::make_wildcard(/*indirect=*/false),
                            /*use_subscript_base=*/false, st, out.keys, &out.may_be_unknown);
                        return;
                    }
                    if (is_std_inline_owning_wrapper_record(recv_rd) && ook == OO_Arrow) {
                        ContainerKeyList base_keys;
                        extract_container_keys(obj, st, base_keys);
                        if (base_keys.empty() || expr_container_may_be_unknown(obj, st)) {
                            out.may_be_unknown = true;
                        }
                        append_container_step(base_keys,
                                              ContainerStep::make_wildcard(/*indirect=*/false),
                                              out.keys);
                        return;
                    }
                }
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (ocall->getOperator() == OO_Arrow && ocall->getNumArgs() == 1) {
                const Expr* recv = ocall->getArg(0);
                const CXXRecordDecl* recv_rd = unwrapped_receiver_record(recv, false);
                const QualType ret_ty =
                    ocall->getType().getNonReferenceType().getCanonicalType();
                const auto* pt = ret_ty->getAs<PointerType>();
                if (pt && is_container_record_type(pt->getPointeeType().getCanonicalType())) {
                    if (is_std_inline_owning_wrapper_record(recv_rd)) {
                        ContainerKeyList base_keys;
                        extract_container_keys(recv, st, base_keys);
                        if (base_keys.empty() || expr_container_may_be_unknown(recv, st)) {
                            out.may_be_unknown = true;
                        }
                        append_container_step(base_keys,
                                              ContainerStep::make_wildcard(/*indirect=*/false),
                                              out.keys);
                        return;
                    }
                    if (is_std_owning_smart_ptr_record(recv_rd)) {
                        resolve_smart_ptr_stored_deref_keys(
                            recv, ContainerStep::make_wildcard(/*indirect=*/false),
                            /*use_subscript_base=*/false, st, out.keys, &out.may_be_unknown);
                        return;
                    }
                }
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const auto expit = st.exchange_ptr_aliases.find(call);
            if (expit != st.exchange_ptr_aliases.end()) {
                out.join_from(expit->second);
                return;
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                const AliasVarTargets ptr_targets = resolve_alias_var_ptr_targets(iter_arg, st);
                if (!ptr_targets.targets.empty()) {
                    if (!ptr_targets.is_must_alias) out.may_be_unknown = true;
                    for (const AliasTarget& at : ptr_targets.targets) {
                        if (at.tuple_index) {
                            out.may_be_unknown = true;
                            continue;
                        }
                        const auto pit = st.ptr_aliases.find(at.var);
                        if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                            out.join_from(pit->second);
                        } else {
                            out.may_be_unknown = true;
                        }
                    }
                    return;
                }
                out.may_be_unknown = true;
                return;
            }
            if (call->getNumArgs() == 1) {
                if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call)) {
                    extract_container_ptr_keys(call->getArg(0), st, out);
                    return;
                }
                if (const FunctionDecl* callee = call->getDirectCallee()) {
                    const bool is_addressof =
                        (callee->isInStdNamespace() && callee->getIdentifier() &&
                         callee->getName() == "addressof") ||
                        callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                    if (is_addressof) {
                        extract_addr_of_record_keys(call->getArg(0), st, out);
                        return;
                    }
                }
                if (is_std_variant_get_if_call(call) || is_std_any_cast_ptr_call(call)) {
                    const QualType ret_ty =
                        call->getType().getNonReferenceType().getCanonicalType();
                    if (const auto* pt = ret_ty->getAs<PointerType>()) {
                        if (is_container_record_type(pt->getPointeeType().getCanonicalType())) {
                            TrackedKeySet arg_ptr;
                            extract_container_ptr_keys(call->getArg(0), st, arg_ptr);
                            if (arg_ptr.keys.empty() || arg_ptr.may_be_unknown) {
                                out.may_be_unknown = true;
                            }
                            append_container_step(arg_ptr.keys,
                                                  ContainerStep::make_wildcard(/*indirect=*/false),
                                                  out.keys);
                            return;
                        }
                    }
                    out.may_be_unknown = true;
                    return;
                }
                if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                    TupleElementAliasRefList arefs;
                    extract_tuple_elem_alias_refs(call->getArg(0), st, arefs);
                    bool matched = false;
                    for (const TupleElementAliasRef& entry : arefs) {
                        if (entry.index != *idx) continue;
                        matched = true;
                        if (entry.targets.may_be_unknown) out.may_be_unknown = true;
                        for (const AliasTarget& at : entry.targets.targets) {
                            if (at.tuple_index) {
                                out.may_be_unknown = true;
                                continue;
                            }
                            const auto pit = st.ptr_aliases.find(at.var);
                            if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                                out.join_from(pit->second);
                            } else if (isa<ParmVarDecl>(at.var)) {
                                const QualType aty =
                                    at.var->getType().getNonReferenceType().getCanonicalType();
                                if (const auto* pt = aty->getAs<PointerType>()) {
                                    const QualType pointee = pt->getPointeeType().getCanonicalType();
                                    if (is_container_record_type(pointee)) {
                                        add_unique_container_key(out.keys,
                                                                 ContainerKey{at.var, {}});
                                        continue;
                                    }
                                }
                                out.may_be_unknown = true;
                            } else {
                                out.may_be_unknown = true;
                            }
                        }
                    }
                    if (matched) return;
                }
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                TupleElementAliasRefList arefs;
                extract_tuple_elem_alias_refs_from_base(me->getBase(), me->isArrow(), st, arefs);
                bool matched = false;
                for (const TupleElementAliasRef& entry : arefs) {
                    if (entry.index != *fidx) continue;
                    matched = true;
                    if (entry.targets.may_be_unknown) out.may_be_unknown = true;
                    for (const AliasTarget& at : entry.targets.targets) {
                        if (at.tuple_index) {
                            out.may_be_unknown = true;
                            continue;
                        }
                        const auto pit = st.ptr_aliases.find(at.var);
                        if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                            out.join_from(pit->second);
                        } else {
                            out.may_be_unknown = true;
                        }
                    }
                }
                if (matched) return;
            }
            out.may_be_unknown = true;
            return;
        }

        if (isa<CXXThisExpr>(e)) {
            add_unique_container_key(out.keys, ContainerKey{nullptr, {}});
            return;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* vd = canonical_value_decl(dre->getDecl());
            if (!vd) {
                out.may_be_unknown = true;
                return;
            }
            const auto it = st.ptr_aliases.find(vd);
            if (it != st.ptr_aliases.end() && !it->second.keys.empty()) {
                out.join_from(it->second);
                return;
            }
            const auto arit = st.alias_refs.find(vd);
            if (arit != st.alias_refs.end() && !arit->second.targets.empty()) {
                if (arit->second.may_be_unknown) out.may_be_unknown = true;
                for (const AliasTarget& at : arit->second.targets) {
                    if (at.tuple_index) {
                        out.may_be_unknown = true;
                        continue;
                    }
                    const auto pit = st.ptr_aliases.find(at.var);
                    if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                        out.join_from(pit->second);
                    } else if (isa<ParmVarDecl>(at.var)) {
                        const QualType aty =
                            at.var->getType().getNonReferenceType().getCanonicalType();
                        if (const auto* pt = aty->getAs<PointerType>()) {
                            const QualType pointee = pt->getPointeeType().getCanonicalType();
                            if (is_container_record_type(pointee)) {
                                add_unique_container_key(out.keys, ContainerKey{at.var, {}});
                                continue;
                            }
                        }
                        out.may_be_unknown = true;
                    } else {
                        out.may_be_unknown = true;
                    }
                }
                return;
            }
            if (isa<ParmVarDecl>(vd)) {
                const QualType vty = vd->getType().getNonReferenceType().getCanonicalType();
                if (const auto* pt = vty->getAs<PointerType>()) {
                    const QualType pointee = pt->getPointeeType().getCanonicalType();
                    if (pointee->isRecordType() && !is_non_owning_view_type(pointee) &&
                        !is_non_owning_element_proxy_type(pointee) &&
                        !is_iterator_like_type(pointee)) {
                        add_unique_container_key(out.keys, ContainerKey{vd, {}});
                        return;
                    }
                }
            }
            out.may_be_unknown = true;
            return;
        }

        out.may_be_unknown = true;
    }

    // Resolve container origin(s) for a receiver expression of an alias-producing
    // operation (such as `recv.begin()`, `recv[idx]`, `std::begin(recv)`).
    // For container record receivers (e.g. `v[0]`, `row`, `p->`), prefers the inner
    // container storage key (`{v, [0]}`) over any outer element-alias origin (`{v}`).
    void extract_container_receiver_origins(const Expr* recv,
                                            const CfgState& st,
                                            ContainerKeyList& out) const {
        if (!recv) return;
        const Expr* stripped = strip_place_casts(recv);
        const QualType recv_ty =
            stripped ? stripped->getType().getNonReferenceType().getCanonicalType() : QualType();

        if (!recv_ty.isNull() && recv_ty->isPointerType() && !recv_ty->isFunctionPointerType()) {
            const AliasVarTargets ptr_targets = resolve_alias_var_ptr_targets(recv, st);
            if (!ptr_targets.targets.empty()) {
                for (const AliasTarget& target : ptr_targets.targets) {
                    if (const AliasInfo* info = lookup_alias_target(target, st)) {
                        for (const ContainerKey& ck : info->origins) {
                            add_unique_container_key(out, ck);
                        }
                    }
                }
                return;
            }
            const QualType pointee = recv_ty->getPointeeType().getCanonicalType();
            if (is_container_record_type(pointee)) {
                const size_t before = out.size();
                extract_container_keys(recv, st, out);
                if (out.size() > before) return;
            }
        }

        if (is_container_record_type(recv_ty)) {
            const size_t before = out.size();
            extract_container_keys(recv, st, out);
            if (out.size() > before) return;
        }

        const size_t before = out.size();
        extract_alias_origins(recv, st, out, false);
        if (out.size() == before && !is_non_owning_view_type(recv_ty) &&
            !is_non_owning_element_proxy_type(recv_ty) && !is_iterator_like_type(recv_ty) &&
            !is_std_reference_wrapper_type(recv_ty)) {
            extract_container_keys(recv, st, out);
        }
    }

    struct TupleVarTargets {
        llvm::SmallVector<const ValueDecl*, 2> vars;
        bool is_must_alias = false;
        bool may_be_unknown = false;
    };

    struct TupleElemAccess {
        TupleVarTargets targets;
        unsigned index = 0;
        const Expr* base_expr = nullptr;
        bool is_arrow = false;
        bool elem_is_ref = false;
        QualType elem_type;
    };

    static const AliasInfo* lookup_alias_target(const AliasTarget& target, const CfgState& st) {
        if (!target.var) return nullptr;
        if (!target.tuple_index) {
            const auto it = st.aliases.find(target.var);
            return it != st.aliases.end() ? &it->second : nullptr;
        }
        const auto tit = st.tuple_elem_aliases.find(target.var);
        if (tit == st.tuple_elem_aliases.end()) return nullptr;
        for (const TupleElementAlias& elem : tit->second) {
            if (elem.index == *target.tuple_index) return &elem.info;
        }
        return nullptr;
    }

    static bool is_trackable_tuple_elem_alias(const TupleElemAccess& access, const CfgState& st) {
        if (access.targets.vars.empty() || access.elem_is_ref) return false;
        const QualType qt = access.elem_type;
        if (!qt.isNull()) {
            const QualType canon = qt.getNonReferenceType().getCanonicalType();
            if (is_non_owning_view_type(qt) || is_non_owning_element_proxy_type(qt) ||
                is_iterator_like_type(qt) ||
                (canon->isPointerType() && !canon->isFunctionPointerType())) {
                return true;
            }
        }
        for (const ValueDecl* tvd : access.targets.vars) {
            if (lookup_alias_target(AliasTarget{tvd, access.index}, st)) return true;
        }
        return false;
    }

    static std::optional<unsigned> extract_member_tuple_index(const MemberExpr* me) {
        if (!me) return std::nullopt;
        const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
        if (!fd || !fd->getIdentifier()) return std::nullopt;
        const llvm::StringRef fname = fd->getName();
        if (fname == "first") return 0u;
        if (fname == "second") return 1u;
        if (const auto* parent = dyn_cast<CXXRecordDecl>(fd->getParent())) {
            if (is_std_ranges_result_record(parent)) {
                return fd->getFieldIndex();
            }
        }
        return std::nullopt;
    }

    static std::optional<unsigned> extract_std_get_index(const CallExpr* call) {
        if (!call || call->getNumArgs() != 1) return std::nullopt;
        const FunctionDecl* callee = call->getDirectCallee();
        if (!callee || !(callee->isInStdNamespace() || is_in_std_ranges_namespace(callee)) ||
            !callee->getIdentifier() || callee->getName() != "get") {
            return std::nullopt;
        }
        const TemplateArgumentList* targs = callee->getTemplateSpecializationArgs();
        if (!targs || targs->size() < 1) return std::nullopt;
        const TemplateArgument& arg0 = targs->get(0);
        if (arg0.getKind() == TemplateArgument::Integral) {
            const llvm::APSInt val = arg0.getAsIntegral();
            if (val.isNonNegative() && val.getActiveBits() <= 32) {
                return static_cast<unsigned>(val.getZExtValue());
            }
            return std::nullopt;
        }
        if (arg0.getKind() == TemplateArgument::Type) {
            const QualType target_ty = arg0.getAsType().getCanonicalType();
            const Expr* tuple_arg = strip_place_casts(call->getArg(0));
            if (!tuple_arg) return std::nullopt;
            const QualType tuple_ty =
                tuple_arg->getType().getNonReferenceType().getCanonicalType();
            const auto* cts =
                dyn_cast_or_null<ClassTemplateSpecializationDecl>(tuple_ty->getAsCXXRecordDecl());
            if (!cts || !cts->isInStdNamespace() || !cts->getIdentifier()) return std::nullopt;
            const llvm::StringRef tname = cts->getName();
            if (tname != "pair" && tname != "tuple" && tname != "tuple_pair") return std::nullopt;
            const TemplateArgumentList& ctargs = cts->getTemplateArgs();
            std::optional<unsigned> match;
            auto check_elem = [&](unsigned idx, const TemplateArgument& ta) -> bool {
                if (ta.getKind() == TemplateArgument::Type &&
                    ta.getAsType().getCanonicalType() == target_ty) {
                    if (match.has_value()) return false;
                    match = idx;
                }
                return true;
            };
            if (ctargs.size() == 1 && ctargs[0].getKind() == TemplateArgument::Pack) {
                unsigned idx = 0;
                for (const TemplateArgument& ta : ctargs[0].pack_elements()) {
                    if (!check_elem(idx++, ta)) return std::nullopt;
                }
            } else {
                for (unsigned i = 0; i < ctargs.size(); ++i) {
                    if (!check_elem(i, ctargs[i])) return std::nullopt;
                }
            }
            return match;
        }
        return std::nullopt;
    }

    static bool is_tuple_or_pair_type(QualType qt) {
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt.getNonReferenceType().getCanonicalType()->getAsCXXRecordDecl();
        if (!rd || !rd->getIdentifier()) return false;
        if (rd->isInStdNamespace()) {
            const llvm::StringRef name = rd->getName();
            if (name == "pair" || name == "tuple" || name == "tuple_pair") return true;
        }
        return is_std_ranges_result_record(rd) || is_std_ranges_subrange_type(qt);
    }

    static bool is_std_array_type(QualType qt) {
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt.getNonReferenceType().getCanonicalType()->getAsCXXRecordDecl();
        return rd && rd->isInStdNamespace() && rd->getIdentifier() && rd->getName() == "array";
    }

    static std::optional<unsigned> extract_std_array_size(QualType qt) {
        if (qt.isNull()) return std::nullopt;
        const auto* cts = dyn_cast_or_null<ClassTemplateSpecializationDecl>(
            qt.getNonReferenceType().getCanonicalType()->getAsCXXRecordDecl());
        if (!cts || !cts->isInStdNamespace() || !cts->getIdentifier() ||
            cts->getName() != "array") {
            return std::nullopt;
        }
        const TemplateArgumentList& ctargs = cts->getTemplateArgs();
        if (ctargs.size() >= 2 && ctargs[1].getKind() == TemplateArgument::Integral) {
            const llvm::APSInt val = ctargs[1].getAsIntegral();
            if (val.isNonNegative() && val.getActiveBits() <= 32) {
                return static_cast<unsigned>(val.getZExtValue());
            }
        }
        return std::nullopt;
    }

    static bool is_materialized_temporary_expr(const Expr* e) {
        while (e) {
            if (isa<MaterializeTemporaryExpr>(e)) return true;
            if (const auto* c = dyn_cast<ExprWithCleanups>(e)) {
                e = c->getSubExpr();
            } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
                e = p->getSubExpr();
            } else if (const auto* b = dyn_cast<CXXBindTemporaryExpr>(e)) {
                e = b->getSubExpr();
            } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
                if (ice->getCastKind() == CK_NoOp) {
                    e = ice->getSubExpr();
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        return false;
    }

    // Returns total non-static data member count in `rd` and its base classes if
    // `rd` has a collision-free flat field index layout (no union, no virtual bases,
    // no opaque std:: base layout, and at most one base class chain contains fields).
    // Empty bases contribute 0 fields and do not cause collisions.
    static std::optional<unsigned> record_flat_field_count(const CXXRecordDecl* rd,
                                                           unsigned depth = 0) {
        if (!rd || !rd->hasDefinition() || depth > 8 || rd->isUnion()) return std::nullopt;
        if (rd->isInStdNamespace() && rd->getIdentifier()) {
            const llvm::StringRef name = rd->getName();
            if (name == "pair" || name == "tuple_pair") return 2u;
            return std::nullopt;
        }
        unsigned base_fields = 0;
        bool saw_nonempty_base = false;
        for (const CXXBaseSpecifier& base : rd->bases()) {
            if (base.isVirtual()) return std::nullopt;
            const CXXRecordDecl* base_rd =
                base.getType().getCanonicalType()->getAsCXXRecordDecl();
            const std::optional<unsigned> cnt = record_flat_field_count(base_rd, depth + 1);
            if (!cnt) return std::nullopt;
            if (*cnt > 0) {
                if (saw_nonempty_base) return std::nullopt;
                saw_nonempty_base = true;
                base_fields = *cnt;
            }
        }
        unsigned own_fields = 0;
        for (const FieldDecl* fd : rd->fields()) {
            (void)fd;
            ++own_fields;
        }
        return base_fields + own_fields;
    }

    static std::optional<unsigned> record_base_field_offset(const CXXRecordDecl* rd) {
        if (!rd || !rd->hasDefinition() || rd->isUnion() || rd->isInStdNamespace()) {
            return std::nullopt;
        }
        unsigned base_fields = 0;
        bool saw_nonempty_base = false;
        for (const CXXBaseSpecifier& base : rd->bases()) {
            if (base.isVirtual()) return std::nullopt;
            const CXXRecordDecl* base_rd =
                base.getType().getCanonicalType()->getAsCXXRecordDecl();
            const std::optional<unsigned> cnt = record_flat_field_count(base_rd, 1);
            if (!cnt) return std::nullopt;
            if (*cnt > 0) {
                if (saw_nonempty_base) return std::nullopt;
                saw_nonempty_base = true;
                base_fields = *cnt;
            }
        }
        return base_fields;
    }

    static std::optional<unsigned> member_expr_capture_index(const MemberExpr* me) {
        if (!me) return std::nullopt;
        const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
        if (!fd) return std::nullopt;
        const std::optional<unsigned> fidx = field_capture_index(fd);
        if (!fidx) return std::nullopt;
        // If accessing a base-class field through a derived object that has multiple
        // non-empty or virtual bases, base field indices can collide across sibling bases.
        const Expr* raw_base = strip_transparent(me->getBase());
        if (const auto* ice = dyn_cast_or_null<ImplicitCastExpr>(raw_base);
            ice && (ice->getCastKind() == CK_DerivedToBase ||
                    ice->getCastKind() == CK_UncheckedDerivedToBase)) {
            const QualType derived_ty =
                me->isArrow() ? extract_deref_element_type(ice->getSubExpr()->getType())
                              : ice->getSubExpr()->getType().getNonReferenceType()
                                    .getCanonicalType();
            if (const CXXRecordDecl* derived_rd =
                    derived_ty.isNull() ? nullptr : derived_ty->getAsCXXRecordDecl()) {
                if (!derived_rd->isInStdNamespace() &&
                    !record_base_field_offset(derived_rd).has_value()) {
                    return std::nullopt;
                }
            }
        }
        return fidx;
    }

    static std::optional<unsigned> field_capture_index(const FieldDecl* fd) {
        if (!fd) return std::nullopt;
        if (const auto* parent = dyn_cast_or_null<CXXRecordDecl>(fd->getParent())) {
            if (parent->isInStdNamespace() && parent->getIdentifier()) {
                const llvm::StringRef pname = parent->getName();
                if (pname == "pair" || pname == "tuple_pair") {
                    if (fd->getIdentifier()) {
                        if (fd->getName() == "first") return 0u;
                        if (fd->getName() == "second") return 1u;
                    }
                    return std::nullopt;
                }
                if (pname == "array") return std::nullopt;
            }
            if (const std::optional<unsigned> base_offset = record_base_field_offset(parent)) {
                return *base_offset + fd->getFieldIndex();
            }
        }
        return std::nullopt;
    }

    static bool is_empty_non_lambda_record(const CXXRecordDecl* rd, unsigned depth = 0) {
        if (!rd || !rd->hasDefinition() || rd->isLambda() || rd->isPolymorphic() || depth > 8) {
            return false;
        }
        if (!rd->field_empty()) return false;
        for (const CXXBaseSpecifier& base : rd->bases()) {
            const CXXRecordDecl* base_rd =
                base.getType().getCanonicalType()->getAsCXXRecordDecl();
            if (!is_empty_non_lambda_record(base_rd, depth + 1)) return false;
        }
        return true;
    }

    static bool record_has_call_operator_direct(const CXXRecordDecl* rd) {
        if (!rd || !rd->hasDefinition()) return false;
        for (const CXXMethodDecl* md : rd->methods()) {
            if (md && md->getOverloadedOperator() == OO_Call) return true;
        }
        for (const Decl* d : rd->decls()) {
            if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(d)) {
                if (const FunctionDecl* templ = ftd->getTemplatedDecl()) {
                    if (templ->getOverloadedOperator() == OO_Call) return true;
                }
            }
        }
        return false;
    }

    static bool record_has_call_operator(const CXXRecordDecl* rd) {
        if (!rd || !rd->hasDefinition()) return false;
        if (record_has_call_operator_direct(rd)) return true;
        bool found = false;
        rd->forallBases([&](const CXXRecordDecl* base) {
            if (record_has_call_operator_direct(base)) {
                found = true;
                return false;
            }
            return true;
        });
        return found;
    }

    static bool can_hold_callback_capture_impl(
        QualType qt,
        llvm::SmallPtrSetImpl<const CXXRecordDecl*>& visited,
        unsigned depth) {
        if (qt.isNull() || depth > 8) return false;
        const QualType canon = qt.getNonReferenceType().getCanonicalType();
        if (canon->isBuiltinType() || canon->isEnumeralType() ||
            canon->isFunctionPointerType() || canon->isMemberPointerType() ||
            canon->isPointerType() || canon->isNullPtrType()) {
            return false;
        }
        if (const auto* at = dyn_cast<ArrayType>(canon.getTypePtr())) {
            return can_hold_callback_capture_impl(at->getElementType(), visited, depth + 1);
        }
        const CXXRecordDecl* rd = canon->getAsCXXRecordDecl();
        if (!rd) return false;
        if (rd->isLambda()) return true;
        if (is_std_function_record(rd)) return true;
        if (rd->isInStdNamespace() && rd->getIdentifier()) {
            const llvm::StringRef name = rd->getName();
            if (name == "any") return true;
            if (name == "basic_string" || name == "basic_string_view" ||
                name == "allocator" || name == "char_traits" ||
                name == "default_delete" || name == "less" || name == "greater" ||
                name == "equal_to" || name == "hash") {
                return false;
            }
            if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
                if (!visited.insert(rd).second) return false;
                const TemplateArgumentList& targs = cts->getTemplateArgs();
                for (unsigned i = 0; i < targs.size(); ++i) {
                    const TemplateArgument& ta = targs[i];
                    if (ta.getKind() == TemplateArgument::Type) {
                        const QualType arg_ty = ta.getAsType();
                        if (name == "shared_ptr" && i == 0 &&
                            arg_ty.getCanonicalType()->isVoidType()) {
                            return true;
                        }
                        if (can_hold_callback_capture_impl(arg_ty, visited, depth + 1)) {
                            return true;
                        }
                    } else if (ta.getKind() == TemplateArgument::Pack) {
                        for (const TemplateArgument& pta : ta.pack_elements()) {
                            if (pta.getKind() == TemplateArgument::Type &&
                                can_hold_callback_capture_impl(pta.getAsType(), visited,
                                                               depth + 1)) {
                                return true;
                            }
                        }
                    }
                }
                return false;
            }
        }
        if (!rd->hasDefinition()) return true;
        if (rd->isPolymorphic()) return true;
        if (is_empty_non_lambda_record(rd)) return false;
        if (record_has_call_operator(rd)) return true;
        if (!visited.insert(rd).second) return false;
        for (const CXXBaseSpecifier& base : rd->bases()) {
            if (can_hold_callback_capture_impl(base.getType(), visited, depth + 1)) {
                return true;
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            if (fd && can_hold_callback_capture_impl(fd->getType(), visited, depth + 1)) {
                return true;
            }
        }
        return false;
    }

    static bool can_hold_callback_capture(QualType qt) {
        llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited;
        return can_hold_callback_capture_impl(qt, visited, 0);
    }

    static bool is_potential_erased_storage_type(QualType qt) {
        if (qt.isNull()) return false;
        const QualType canon = qt.getNonReferenceType().getCanonicalType();
        if (const auto* pt = canon->getAs<PointerType>()) {
            const QualType pointee = pt->getPointeeType().getCanonicalType();
            return pointee->isVoidType();
        }
        return false;
    }

    std::optional<unsigned> extract_const_unsigned_index(const Expr* idx_expr) const {
        const ContainerStep step = extract_subscript_step(idx_expr, false);
        if (step.kind == ContainerStep::Kind::ConstIndex && step.index >= 0 &&
            static_cast<uint64_t>(step.index) <= std::numeric_limits<unsigned>::max()) {
            return static_cast<unsigned>(step.index);
        }
        return std::nullopt;
    }

    static QualType extract_tuple_type_element_type(QualType tuple_ty, unsigned idx) {
        if (tuple_ty.isNull()) return QualType();
        tuple_ty = tuple_ty.getNonReferenceType().getCanonicalType();
        const CXXRecordDecl* rd = tuple_ty->getAsCXXRecordDecl();
        if (!rd) return QualType();
        if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
            if (cts->isInStdNamespace() && cts->getIdentifier()) {
                const llvm::StringRef tname = cts->getName();
                if (tname == "pair" || tname == "tuple" || tname == "tuple_pair") {
                    const TemplateArgumentList& ctargs = cts->getTemplateArgs();
                    if (ctargs.size() == 1 && ctargs[0].getKind() == TemplateArgument::Pack) {
                        if (idx < ctargs[0].pack_size()) {
                            const TemplateArgument& ta = ctargs[0].pack_begin()[idx];
                            if (ta.getKind() == TemplateArgument::Type) return ta.getAsType();
                        }
                        return QualType();
                    }
                    if (idx < ctargs.size()) {
                        const TemplateArgument& ta = ctargs[idx];
                        if (ta.getKind() == TemplateArgument::Type) return ta.getAsType();
                    }
                    return QualType();
                }
            }
        }
        if (const std::optional<unsigned> base_offset = record_base_field_offset(rd)) {
            if (idx < *base_offset) {
                for (const CXXBaseSpecifier& base : rd->bases()) {
                    const CXXRecordDecl* base_rd =
                        base.getType().getCanonicalType()->getAsCXXRecordDecl();
                    const std::optional<unsigned> cnt = record_flat_field_count(base_rd, 1);
                    if (cnt && *cnt > 0) {
                        return extract_tuple_type_element_type(base.getType(), idx);
                    }
                }
                return QualType();
            }
            unsigned fidx = *base_offset;
            for (const FieldDecl* fd : rd->fields()) {
                if (fidx == idx) {
                    return fd ? fd->getType() : QualType();
                }
                ++fidx;
            }
            return QualType();
        }
        unsigned fidx = 0;
        for (const FieldDecl* fd : rd->fields()) {
            if (fidx == idx) {
                return fd ? fd->getType() : QualType();
            }
            ++fidx;
        }
        return QualType();
    }

    static bool tuple_type_element_is_reference(QualType tuple_ty, unsigned idx) {
        const QualType ety = extract_tuple_type_element_type(tuple_ty, idx);
        return !ety.isNull() && ety->isReferenceType();
    }

    static bool std_get_element_is_reference(const Expr* tuple_arg, unsigned idx) {
        tuple_arg = strip_place_casts(tuple_arg);
        if (!tuple_arg) return false;
        return tuple_type_element_is_reference(tuple_arg->getType(), idx);
    }

    TupleVarTargets resolve_tuple_var_ptr_targets(const Expr* ptr_expr, const CfgState& st) const {
        TupleVarTargets res;
        ptr_expr = strip_place_casts(ptr_expr);
        if (!ptr_expr) return res;
        const QualType ty = ptr_expr->getType().getNonReferenceType().getCanonicalType();
        if (!ty->isPointerType() || ty->isFunctionPointerType()) return res;

        TrackedKeySet ptr_info;
        extract_container_ptr_keys(ptr_expr, st, ptr_info);
        for (const ContainerKey& ck : ptr_info.keys) {
            if (ck.is_plain_var() && is_local_storage_container_key(ck)) {
                if (const auto* target = dyn_cast<VarDecl>(ck.base)) {
                    add_unique_value(res.vars, canonical_value_decl(target));
                }
            }
        }
        if (!res.vars.empty()) {
            res.may_be_unknown =
                ptr_info.may_be_unknown || (ptr_info.keys.size() > res.vars.size());
            res.is_must_alias = (!res.may_be_unknown && res.vars.size() == 1);
        }
        return res;
    }

    TupleVarTargets resolve_tuple_var_targets(const Expr* e,
                                              const CfgState& st,
                                              bool is_arrow = false) const {
        if (is_arrow) {
            return resolve_tuple_var_ptr_targets(e, st);
        }
        TupleVarTargets res;
        e = strip_place_casts(e);
        while (const auto* call = dyn_cast_or_null<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                e = strip_place_casts(call->getArg(0));
                continue;
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                return resolve_tuple_var_ptr_targets(iter_arg, st);
            }
            break;
        }
        if (!e) return res;

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* cvd = canonical_value_decl(dre->getDecl());
            if (!cvd) return res;
            if (const auto* vd = dyn_cast<VarDecl>(cvd)) {
                if (vd->hasLocalStorage() && !vd->getType()->isReferenceType() &&
                    !vd->getType()->isPointerType()) {
                    res.vars.push_back(cvd);
                    res.is_must_alias = true;
                    return res;
                }
                if (vd->getType()->isReferenceType() && !st.aliases.count(cvd)) {
                    const auto rit = st.container_refs.find(cvd);
                    if (rit != st.container_refs.end() && !rit->second.keys.empty()) {
                        for (const ContainerKey& ck : rit->second.keys) {
                            if (ck.is_plain_var() && is_local_storage_container_key(ck)) {
                                if (const auto* target = dyn_cast<VarDecl>(ck.base)) {
                                    add_unique_value(res.vars, canonical_value_decl(target));
                                }
                            }
                        }
                        if (!res.vars.empty()) {
                            res.may_be_unknown =
                                rit->second.may_be_unknown ||
                                (rit->second.keys.size() > res.vars.size());
                            res.is_must_alias = (!res.may_be_unknown && res.vars.size() == 1);
                        }
                    }
                }
            }
            return res;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            const TupleVarTargets t = resolve_tuple_var_targets(cond->getTrueExpr(), st, false);
            const TupleVarTargets f = resolve_tuple_var_targets(cond->getFalseExpr(), st, false);
            for (const ValueDecl* v : t.vars) add_unique_value(res.vars, v);
            for (const ValueDecl* v : f.vars) add_unique_value(res.vars, v);
            res.may_be_unknown =
                t.may_be_unknown || f.may_be_unknown || t.vars.empty() || f.vars.empty();
            res.is_must_alias = (t.is_must_alias && f.is_must_alias && res.vars.size() == 1);
            return res;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                return resolve_tuple_var_targets(bo->getRHS(), st, false);
            }
            if (bo->getOpcode() == BO_Assign) {
                return resolve_tuple_var_targets(bo->getLHS(), st, false);
            }
            return res;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                return resolve_tuple_var_targets(ocall->getArg(0), st, false);
            }
            return res;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                return resolve_tuple_var_ptr_targets(uo->getSubExpr(), st);
            }
            return res;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (!unwrap_array_decay(ase->getBase())) {
                return resolve_tuple_var_ptr_targets(ase->getBase(), st);
            }
            return res;
        }

        return res;
    }

    std::optional<TupleElemAccess> extract_tuple_elem_access(const Expr* e,
                                                             const CfgState& st) const {
        e = strip_place_casts(e);
        while (const auto* call = dyn_cast_or_null<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                e = strip_place_casts(call->getArg(0));
                continue;
            }
            break;
        }
        if (!e) return std::nullopt;

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            const std::optional<unsigned> fidx = extract_member_tuple_index(me);
            if (!fidx) return std::nullopt;
            TupleVarTargets targets = resolve_tuple_var_targets(me->getBase(), st, me->isArrow());
            if (targets.vars.empty()) return std::nullopt;
            const auto* fd = cast<FieldDecl>(me->getMemberDecl());
            TupleElemAccess access;
            access.targets = std::move(targets);
            access.index = *fidx;
            access.base_expr = me->getBase();
            access.is_arrow = me->isArrow();
            access.elem_is_ref = fd->getType()->isReferenceType();
            access.elem_type = fd->getType().getNonReferenceType();
            return access;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const std::optional<unsigned> idx = extract_std_get_index(call);
            if (!idx) return std::nullopt;
            TupleVarTargets targets = resolve_tuple_var_targets(call->getArg(0), st, false);
            if (targets.vars.empty()) return std::nullopt;
            TupleElemAccess access;
            access.targets = std::move(targets);
            access.index = *idx;
            access.base_expr = call->getArg(0);
            access.is_arrow = false;
            access.elem_is_ref = std_get_element_is_reference(call->getArg(0), *idx);
            access.elem_type = call->getType().getNonReferenceType();
            return access;
        }

        return std::nullopt;
    }

    void extract_tuple_elem_aliases_from_base(const Expr* base,
                                              bool is_arrow,
                                              const CfgState& st,
                                              TupleElementAliasList& out) const {
        if (!base) return;
        if (is_arrow) {
            const TupleVarTargets targets = resolve_tuple_var_ptr_targets(base, st);
            for (const ValueDecl* vd : targets.vars) {
                const auto tit = st.tuple_elem_aliases.find(vd);
                if (tit != st.tuple_elem_aliases.end()) {
                    for (const TupleElementAlias& entry : tit->second) {
                        add_tuple_elem_alias(out, entry.index, entry.info);
                    }
                }
                const auto trit = st.tuple_elem_alias_refs.find(vd);
                if (trit != st.tuple_elem_alias_refs.end()) {
                    for (const TupleElementAliasRef& entry : trit->second) {
                        for (const AliasTarget& at : entry.targets.targets) {
                            if (const AliasInfo* info = lookup_alias_target(at, st)) {
                                add_tuple_elem_alias(out, entry.index, *info);
                            }
                        }
                    }
                }
            }
            return;
        }
        extract_tuple_elem_aliases(base, st, out);
    }

    void extract_tuple_elem_alias_refs_from_base(const Expr* base,
                                                 bool is_arrow,
                                                 const CfgState& st,
                                                 TupleElementAliasRefList& out) const {
        if (!base) return;
        if (is_arrow) {
            const TupleVarTargets targets = resolve_tuple_var_ptr_targets(base, st);
            for (const ValueDecl* vd : targets.vars) {
                const auto trit = st.tuple_elem_alias_refs.find(vd);
                if (trit != st.tuple_elem_alias_refs.end()) {
                    for (const TupleElementAliasRef& entry : trit->second) {
                        AliasVarTargetSet ts = entry.targets;
                        if (targets.may_be_unknown) ts.may_be_unknown = true;
                        add_tuple_elem_alias_ref(out, entry.index, ts);
                    }
                }
            }
            return;
        }
        extract_tuple_elem_alias_refs(base, st, out);
    }

    void extract_tuple_elem_container_refs_from_base(const Expr* base,
                                                     bool is_arrow,
                                                     const CfgState& st,
                                                     TupleElementContainerRefList& out) const {
        if (!base) return;
        if (is_arrow) {
            const TupleVarTargets targets = resolve_tuple_var_ptr_targets(base, st);
            for (const ValueDecl* vd : targets.vars) {
                const auto tcit = st.tuple_elem_container_refs.find(vd);
                if (tcit != st.tuple_elem_container_refs.end()) {
                    for (const TupleElementContainerRef& entry : tcit->second) {
                        TrackedKeySet ks = entry.keys;
                        if (targets.may_be_unknown) ks.may_be_unknown = true;
                        add_tuple_elem_container_ref(out, entry.index, ks);
                    }
                }
            }
            return;
        }
        extract_tuple_elem_container_refs(base, st, out);
    }

    // Extract container origin(s) for an expression producing an iterator, pointer,
    // reference, or non-owning view.
    // `lvalue_address` is true when binding a reference to, taking the address of, or
    // decaying an inline array of the expression's storage itself (so value-subobject
    // `MemberExpr` accesses propagate the enclosing element's container origin), and
    // false when reading/copying a pointer/view/iterator value out of an object.
    void extract_alias_origins(const Expr* e,
                               const CfgState& st,
                               ContainerKeyList& out,
                               bool allow_direct_container_var = false,
                               bool lvalue_address = false) const {
        e = strip_transparent(e);
        if (!e) return;

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            switch (cast->getCastKind()) {
                case CK_LValueToRValue:
                    extract_alias_origins(cast->getSubExpr(), st, out, allow_direct_container_var,
                                          /*lvalue_address=*/false);
                    return;
                case CK_ArrayToPointerDecay:
                    extract_alias_origins(cast->getSubExpr(), st, out, allow_direct_container_var,
                                          /*lvalue_address=*/true);
                    return;
                case CK_NoOp:
                case CK_DerivedToBase:
                case CK_UncheckedDerivedToBase:
                case CK_BaseToDerived:
                case CK_BitCast:
                case CK_AddressSpaceConversion:
                case CK_UserDefinedConversion:
                case CK_ConstructorConversion:
                case CK_FunctionToPointerDecay:
                    extract_alias_origins(cast->getSubExpr(), st, out, allow_direct_container_var,
                                          lvalue_address);
                    return;
                default:
                    return;
            }
        }

        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            extract_alias_origins(fcast->getSubExpr(), st, out, allow_direct_container_var,
                                  lvalue_address);
            return;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            extract_alias_origins(cond->getTrueExpr(), st, out, allow_direct_container_var,
                                  lvalue_address);
            extract_alias_origins(cond->getFalseExpr(), st, out, allow_direct_container_var,
                                  lvalue_address);
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            switch (uo->getOpcode()) {
                case UO_Deref: {
                    if (allow_direct_container_var && is_container_record_type(uo->getType())) {
                        const size_t before = out.size();
                        extract_container_keys(uo, st, out);
                        if (out.size() > before) return;
                    }
                    const AliasVarTargets ptr_targets =
                        resolve_alias_var_ptr_targets(uo->getSubExpr(), st);
                    if (!ptr_targets.targets.empty()) {
                        for (const AliasTarget& target : ptr_targets.targets) {
                            if (const AliasInfo* info = lookup_alias_target(target, st)) {
                                for (const ContainerKey& ck : info->origins) {
                                    add_unique_container_key(out, ck);
                                }
                            }
                        }
                        return;
                    }
                    const size_t before = out.size();
                    extract_alias_origins(uo->getSubExpr(), st, out, false, false);
                    if (out.size() == before && allow_direct_container_var) {
                        if (is_container_record_type(uo->getType())) {
                            extract_container_keys(uo, st, out);
                        }
                    }
                    return;
                }
                case UO_AddrOf:
                    if (!resolve_alias_var_targets(uo->getSubExpr(), st).targets.empty()) {
                        return;
                    }
                    extract_alias_origins(uo->getSubExpr(), st, out, false,
                                          /*lvalue_address=*/true);
                    return;
                case UO_PreInc:
                case UO_PostInc:
                case UO_PreDec:
                case UO_PostDec:
                    extract_alias_origins(uo->getSubExpr(), st, out, false, false);
                    return;
                default:
                    return;
            }
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_alias_origins(bo->getRHS(), st, out, allow_direct_container_var,
                                      lvalue_address);
            } else if (bo->getOpcode() == BO_Assign) {
                const Expr* lhs = bo->getLHS();
                const QualType lhs_ty =
                    lhs ? lhs->getType().getNonReferenceType().getCanonicalType() : QualType();
                if (lvalue_address || is_container_record_type(lhs_ty) ||
                    resolve_alias_var_targets(lhs, st).is_must_alias) {
                    extract_alias_origins(lhs, st, out, allow_direct_container_var,
                                          lvalue_address);
                } else {
                    extract_alias_origins(
                        bo->getRHS(), st, out,
                        allow_direct_container_var || is_non_owning_view_type(lhs_ty),
                        /*lvalue_address=*/false);
                }
            } else if (bo->getOpcode() == BO_AddAssign || bo->getOpcode() == BO_SubAssign) {
                extract_alias_origins(bo->getLHS(), st, out, false, false);
            } else if (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) {
                extract_alias_origins(bo->getLHS(), st, out, false, false);
                extract_alias_origins(bo->getRHS(), st, out, false, false);
            }
            return;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (allow_direct_container_var && is_container_record_type(ase->getType())) {
                const size_t before = out.size();
                extract_container_keys(ase, st, out);
                if (out.size() > before) return;
            }
            const AliasVarTargets ptr_targets =
                resolve_alias_var_ptr_targets(ase->getBase(), st);
            if (!ptr_targets.targets.empty()) {
                for (const AliasTarget& target : ptr_targets.targets) {
                    if (const AliasInfo* info = lookup_alias_target(target, st)) {
                        for (const ContainerKey& ck : info->origins) {
                            add_unique_container_key(out, ck);
                        }
                    }
                }
                return;
            }
            extract_alias_origins(ase->getBase(), st, out, false, false);
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                if (allow_direct_container_var && is_container_record_type(call->getType())) {
                    const size_t before = out.size();
                    extract_container_keys(call, st, out);
                    if (out.size() > before) return;
                }
                const AliasVarTargets ptr_targets = resolve_alias_var_ptr_targets(iter_arg, st);
                if (!ptr_targets.targets.empty()) {
                    for (const AliasTarget& target : ptr_targets.targets) {
                        if (const AliasInfo* info = lookup_alias_target(target, st)) {
                            for (const ContainerKey& ck : info->origins) {
                                add_unique_container_key(out, ck);
                            }
                        }
                    }
                    return;
                }
                if (!lvalue_address && call->isGLValue()) {
                    const QualType elem_ty =
                        call->getType().getNonReferenceType().getCanonicalType();
                    if (elem_ty->isPointerType() || is_non_owning_view_type(elem_ty)) {
                        return;
                    }
                }
                const size_t before = out.size();
                extract_alias_origins(iter_arg, st, out, false, false);
                if (out.size() == before && allow_direct_container_var &&
                    is_container_record_type(call->getType())) {
                    extract_container_keys(call, st, out);
                }
                return;
            }
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            if (allow_direct_container_var && is_container_record_type(mcall->getType())) {
                const size_t before = out.size();
                extract_container_keys(mcall, st, out);
                if (out.size() > before) return;
            }
            const CXXMethodDecl* md = mcall->getMethodDecl();
            if (md && is_iterator_adapter_base_method(md)) {
                if (const Expr* obj = mcall->getImplicitObjectArgument()) {
                    const auto* me =
                        dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                    if (me && me->isArrow()) {
                        const AliasVarTargets ptr_targets = resolve_alias_var_ptr_targets(obj, st);
                        if (!ptr_targets.targets.empty()) {
                            for (const AliasTarget& target : ptr_targets.targets) {
                                if (const AliasInfo* info = lookup_alias_target(target, st)) {
                                    for (const ContainerKey& ck : info->origins) {
                                        add_unique_container_key(out, ck);
                                    }
                                }
                            }
                            return;
                        }
                    }
                    extract_alias_origins(obj, st, out, false, false);
                }
                return;
            }
            if (md) {
                const Expr* obj = mcall->getImplicitObjectArgument();
                const auto* me =
                    dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                const bool is_arrow = me && me->isArrow();
                const CXXRecordDecl* recv_rd = unwrapped_receiver_record(obj, is_arrow);
                const QualType ret_ty = md->getReturnType();
                const OverloadedOperatorKind ook = md->getOverloadedOperator();

                const bool is_inline_wrapper_accessor =
                    obj && is_std_inline_owning_wrapper_record(recv_rd) &&
                    mcall->getNumArgs() == 0 &&
                    ((md->getIdentifier() &&
                      (md->getName() == "value" || md->getName() == "error") &&
                      ret_ty->isReferenceType()) ||
                     ook == OO_Star || ook == OO_Arrow);
                const bool is_smart_ptr_release =
                    obj && is_std_unique_ptr_record(recv_rd) && mcall->getNumArgs() == 0 &&
                    md->getIdentifier() && md->getName() == "release" && !ret_ty.isNull() &&
                    ret_ty.getNonReferenceType().getCanonicalType()->isPointerType() &&
                    !ret_ty.getNonReferenceType().getCanonicalType()->isFunctionPointerType();
                const bool is_smart_ptr_accessor =
                    is_smart_ptr_release ||
                    (obj && is_std_owning_smart_ptr_record(recv_rd) &&
                     ((mcall->getNumArgs() == 0 &&
                       ((md->getIdentifier() && md->getName() == "get" && !ret_ty.isNull() &&
                         ret_ty.getNonReferenceType().getCanonicalType()->isPointerType() &&
                         !ret_ty.getNonReferenceType()
                              .getCanonicalType()
                              ->isFunctionPointerType()) ||
                        ook == OO_Star || ook == OO_Arrow)) ||
                      (ook == OO_Subscript && mcall->getNumArgs() >= 1)));

                if (is_smart_ptr_accessor) {
                    if (!lvalue_address && ret_ty->isReferenceType()) {
                        const QualType elem_ty =
                            ret_ty.getNonReferenceType().getCanonicalType();
                        if (elem_ty->isPointerType() || is_non_owning_view_type(elem_ty)) {
                            return;
                        }
                    }
                    if (is_smart_ptr_release) {
                        const auto ep = st.expr_pointees.find(mcall);
                        if (ep != st.expr_pointees.end()) {
                            for (const ContainerKey& p : ep->second.keys) {
                                add_unique_container_key(out, p);
                            }
                            return;
                        }
                    }
                    resolve_smart_ptr_stored_alias_origins(obj, st, out);
                    return;
                }
                if (is_inline_wrapper_accessor || is_container_alias_method(md)) {
                    if (!lvalue_address && ret_ty->isReferenceType()) {
                        const QualType elem_ty =
                            ret_ty.getNonReferenceType().getCanonicalType();
                        if (elem_ty->isPointerType() || is_non_owning_view_type(elem_ty)) {
                            return;
                        }
                    }
                    if (obj) {
                        extract_container_receiver_origins(obj, st, out);
                    }
                }
            }
            return;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            const OverloadedOperatorKind ook = ocall->getOperator();
            if (is_lvalue_returning_assignment_op(ocall)) {
                const Expr* lhs = ocall->getArg(0);
                const QualType lhs_ty =
                    lhs ? lhs->getType().getNonReferenceType().getCanonicalType() : QualType();
                if (ook != OO_Equal || lvalue_address || is_container_record_type(lhs_ty) ||
                    is_non_owning_element_proxy_type(lhs_ty) ||
                    resolve_alias_var_targets(lhs, st).is_must_alias) {
                    extract_alias_origins(lhs, st, out, allow_direct_container_var,
                                          lvalue_address);
                } else {
                    extract_alias_origins(
                        ocall->getArg(1), st, out,
                        allow_direct_container_var || is_non_owning_view_type(lhs_ty),
                        /*lvalue_address=*/false);
                }
                return;
            }
            if (ook == OO_Subscript && ocall->getNumArgs() >= 1) {
                if (allow_direct_container_var && is_container_record_type(ocall->getType())) {
                    const size_t before = out.size();
                    extract_container_keys(ocall, st, out);
                    if (out.size() > before) return;
                }
                const QualType elem_ty = ocall->getType().getNonReferenceType().getCanonicalType();
                if (!lvalue_address &&
                    (elem_ty->isPointerType() || is_non_owning_view_type(elem_ty))) {
                    return;
                }
                const Expr* recv = ocall->getArg(0);
                if (is_std_owning_smart_ptr_record(unwrapped_receiver_record(recv, false))) {
                    resolve_smart_ptr_stored_alias_origins(recv, st, out);
                    return;
                }
                extract_container_receiver_origins(recv, st, out);
                return;
            }
            if (ook == OO_Arrow && ocall->getNumArgs() >= 1) {
                const Expr* recv = ocall->getArg(0);
                if (recv) {
                    if (is_iterator_like_type(recv->getType()) ||
                        expr_produces_iterator(recv, st)) {
                        extract_alias_origins(recv, st, out, false, false);
                    } else {
                        const CXXRecordDecl* recv_rd = unwrapped_receiver_record(recv, false);
                        if (is_std_inline_owning_wrapper_record(recv_rd)) {
                            extract_container_receiver_origins(recv, st, out);
                        } else if (is_std_owning_smart_ptr_record(recv_rd)) {
                            resolve_smart_ptr_stored_alias_origins(recv, st, out);
                        }
                    }
                }
                return;
            }
            if ((ook == OO_Star || ook == OO_Plus || ook == OO_Minus || ook == OO_PlusPlus ||
                 ook == OO_MinusMinus) &&
                ocall->getNumArgs() >= 1) {
                if (ook == OO_Star && allow_direct_container_var &&
                    is_container_record_type(ocall->getType())) {
                    const size_t before = out.size();
                    extract_container_keys(ocall, st, out);
                    if (out.size() > before) return;
                }
                if (ook == OO_Star && !lvalue_address && ocall->isGLValue()) {
                    const QualType elem_ty =
                        ocall->getType().getNonReferenceType().getCanonicalType();
                    if (elem_ty->isPointerType() || is_non_owning_view_type(elem_ty)) {
                        return;
                    }
                }
                if (ook == OO_Star) {
                    const Expr* recv = ocall->getArg(0);
                    const CXXRecordDecl* recv_rd = unwrapped_receiver_record(recv, false);
                    if (is_std_inline_owning_wrapper_record(recv_rd)) {
                        extract_container_receiver_origins(recv, st, out);
                        return;
                    }
                    if (is_std_owning_smart_ptr_record(recv_rd)) {
                        resolve_smart_ptr_stored_alias_origins(recv, st, out);
                        return;
                    }
                }
                extract_alias_origins(ocall->getArg(0), st, out, false, false);
                return;
            }
            if (ook == OO_Call) {
                // Fall through to CallExpr handling for std::ranges CPO calls.
            } else {
                return;
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const auto exit = st.exchange_aliases.find(call);
            if (exit != st.exchange_aliases.end()) {
                for (const ContainerKey& ck : exit->second.info.origins) {
                    add_unique_container_key(out, ck);
                }
                return;
            }
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (call->getNumArgs() == 1) {
                    const bool is_addressof =
                        (callee->isInStdNamespace() && callee->getIdentifier() &&
                         callee->getName() == "addressof") ||
                        callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                    if (is_addressof) {
                        if (!resolve_alias_var_targets(call->getArg(0), st).targets.empty()) {
                            return;
                        }
                        extract_alias_origins(call->getArg(0), st, out, false,
                                              /*lvalue_address=*/true);
                        return;
                    }
                    if (is_std_identity_ref_call(call)) {
                        extract_alias_origins(call->getArg(0), st, out,
                                              allow_direct_container_var, lvalue_address);
                        return;
                    }
                    if (is_std_pointer_identity_call(call) || is_std_to_address_call(call)) {
                        extract_alias_origins(call->getArg(0), st, out, false, false);
                        return;
                    }
                }
                if (is_std_variant_get_call(call) || is_std_any_cast_ref_call(call)) {
                    if (allow_direct_container_var && is_container_record_type(call->getType())) {
                        const size_t before = out.size();
                        extract_container_keys(call, st, out);
                        if (out.size() > before) return;
                    }
                    if (!lvalue_address && callee->getReturnType()->isReferenceType()) {
                        const QualType elem_ty =
                            callee->getReturnType().getNonReferenceType().getCanonicalType();
                        if (elem_ty->isPointerType() || is_non_owning_view_type(elem_ty)) {
                            return;
                        }
                    }
                    extract_container_receiver_origins(call->getArg(0), st, out);
                    return;
                }
                if (is_std_variant_get_if_call(call) || is_std_any_cast_ptr_call(call)) {
                    extract_container_receiver_origins(call->getArg(0), st, out);
                    return;
                }
                if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                    TupleElementAliasList pair_elems;
                    extract_tuple_elem_aliases(call->getArg(0), st, pair_elems);
                    if (!pair_elems.empty()) {
                        for (const TupleElementAlias& entry : pair_elems) {
                            if (entry.index == *idx) {
                                for (const ContainerKey& ck : entry.info.origins) {
                                    add_unique_container_key(out, ck);
                                }
                            }
                        }
                        return;
                    }
                    if (lvalue_address && callee->getReturnType()->isReferenceType() &&
                        !std_get_element_is_reference(call->getArg(0), *idx)) {
                        extract_alias_origins(call->getArg(0), st, out, false,
                                              /*lvalue_address=*/true);
                    }
                    return;
                }
            }
            if (const std::optional<StdAlgorithmCall> alg = decode_std_algorithm_call(call)) {
                const llvm::StringRef name = alg->name;
                if ((name == "next" || name == "prev") && alg->num_args >= 1) {
                    extract_alias_origins(call->getArg(alg->first_arg), st, out,
                                          allow_direct_container_var, false);
                    return;
                }
                if (const std::optional<unsigned> adapter_arg =
                        std_iterator_adapter_source_arg(call, *alg)) {
                    const size_t before = out.size();
                    extract_alias_origins(call->getArg(*adapter_arg), st, out, false, false);
                    if (out.size() == before && name == "inserter" && alg->num_args >= 2) {
                        extract_container_receiver_origins(call->getArg(alg->first_arg), st, out);
                    }
                    return;
                }
                const bool is_std_iter =
                    (name == "begin" || name == "cbegin" || name == "end" || name == "cend" ||
                     name == "rbegin" || name == "crbegin" || name == "rend" || name == "crend") &&
                    alg->num_args == 1 && is_possible_iterator_type(call->getType());
                const bool is_std_data =
                    (name == "data" || name == "cdata") && alg->num_args == 1 &&
                    !call->getType().isNull() &&
                    call->getType().getCanonicalType()->isPointerType() &&
                    !call->getType().getCanonicalType()->isFunctionPointerType();
                if (is_std_iter || is_std_data) {
                    extract_container_receiver_origins(call->getArg(alg->first_arg), st, out);
                    return;
                }
                if (const std::optional<unsigned> src_idx =
                        std_algorithm_single_iter_source_arg(call, *alg)) {
                    extract_range_or_iter_origins(call->getArg(*src_idx), st, alg->is_ranges, out);
                    return;
                }
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            if (ctor->getNumArgs() >= 1) {
                const bool building_view = is_non_owning_view_type(ctor->getType());
                const unsigned arg_idx = ctor_alias_source_arg_index(ctor);
                const size_t before = out.size();
                extract_alias_origins(ctor->getArg(arg_idx), st, out, building_view, false);
                if (out.size() == before && is_std_insert_iterator_ctor(ctor)) {
                    extract_container_receiver_origins(ctor->getArg(0), st, out);
                }
            }
            return;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* vd = canonical_value_decl(dre->getDecl());
            if (!vd) return;
            if (allow_direct_container_var && is_container_record_type(vd->getType())) {
                const size_t before = out.size();
                extract_container_keys(dre, st, out);
                if (out.size() > before) return;
            }
            const auto it = st.aliases.find(vd);
            if (it != st.aliases.end()) {
                for (const ContainerKey& ck : it->second.origins) {
                    add_unique_container_key(out, ck);
                }
                return;
            }
            const auto arit = st.alias_refs.find(vd);
            if (arit != st.alias_refs.end()) {
                for (const AliasTarget& target : arit->second.targets) {
                    if (const AliasInfo* info = lookup_alias_target(target, st)) {
                        for (const ContainerKey& ck : info->origins) {
                            add_unique_container_key(out, ck);
                        }
                    }
                }
                return;
            }
            return;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (allow_direct_container_var && is_container_record_type(me->getType())) {
                const size_t before = out.size();
                extract_container_keys(me, st, out);
                if (out.size() > before) return;
            }
            if (const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl())) {
                if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                    TupleElementAliasList pair_elems;
                    extract_tuple_elem_aliases_from_base(me->getBase(), me->isArrow(), st,
                                                         pair_elems);
                    if (!pair_elems.empty()) {
                        for (const TupleElementAlias& entry : pair_elems) {
                            if (entry.index == *fidx) {
                                for (const ContainerKey& ck : entry.info.origins) {
                                    add_unique_container_key(out, ck);
                                }
                            }
                        }
                        return;
                    }
                }
                // Propagate the enclosing container element's origin through value-subobject
                // member access (both `.` and `->`), while refusing to cross reference fields
                // or value reads of pointer/view/iterator fields.
                if (lvalue_address && !fd->getType()->isReferenceType()) {
                    extract_alias_origins(me->getBase(), st, out, false, !me->isArrow());
                }
            }
        }
    }

    void extract_range_or_iter_origins(const Expr* arg,
                                       const CfgState& st,
                                       bool is_ranges,
                                       ContainerKeyList& out) const {
        if (!arg) return;
        if (is_ranges) {
            const Expr* stripped = strip_place_casts(arg);
            const QualType ty =
                stripped ? stripped->getType().getNonReferenceType().getCanonicalType()
                         : QualType();
            if (!ty.isNull()) {
                if (is_container_record_type(ty)) {
                    extract_container_receiver_origins(arg, st, out);
                    return;
                }
                if (ty->isArrayType()) {
                    extract_alias_origins(arg, st, out, false, /*lvalue_address=*/true);
                    return;
                }
            }
        }
        extract_alias_origins(arg, st, out, false, false);
    }

    // Extract per-element alias origins from an expression producing a pair/tuple
    // (e.g. `m.try_emplace(...)`, `m.equal_range(...)`, `std::make_pair(...)`,
    // `std::tie(...)`, `std::ranges::*` result structs/subranges, aggregate init,
    // or another local pair variable).
    void extract_tuple_elem_aliases(const Expr* e,
                                    const CfgState& st,
                                    TupleElementAliasList& out) const {
        e = strip_transparent(e);
        if (!e) return;

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const auto extit = st.exchange_tuple_elem_aliases.find(call);
            if (extit != st.exchange_tuple_elem_aliases.end()) {
                for (const TupleElementAlias& entry : extit->second) {
                    add_tuple_elem_alias(out, entry.index, entry.info);
                }
                return;
            }
        }

        if (is_std_ranges_subrange_type(e->getType())) {
            ContainerKeyList origins;
            extract_alias_origins(e, st, origins, false);
            if (!origins.empty()) {
                AliasInfo info;
                info.origins = std::move(origins);
                info.invalidated = expr_has_invalidated_alias(e, st);
                info.is_iterator = true;
                add_tuple_elem_alias(out, 0u, info);
                add_tuple_elem_alias(out, 1u, info);
            }
            return;
        }

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            switch (cast->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_DerivedToBase:
                case CK_UncheckedDerivedToBase:
                case CK_BaseToDerived:
                case CK_UserDefinedConversion:
                case CK_ConstructorConversion:
                    extract_tuple_elem_aliases(cast->getSubExpr(), st, out);
                    return;
                default:
                    return;
            }
        }

        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            extract_tuple_elem_aliases(fcast->getSubExpr(), st, out);
            return;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            extract_tuple_elem_aliases(cond->getTrueExpr(), st, out);
            extract_tuple_elem_aliases(cond->getFalseExpr(), st, out);
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_tuple_elem_aliases(bo->getRHS(), st, out);
            } else if (bo->getOpcode() == BO_Assign) {
                if (resolve_tuple_var_targets(bo->getLHS(), st, false).is_must_alias) {
                    extract_tuple_elem_aliases(bo->getLHS(), st, out);
                } else {
                    extract_tuple_elem_aliases(bo->getRHS(), st, out);
                }
            }
            return;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall) && ocall->getOperator() == OO_Equal) {
                if (resolve_tuple_var_targets(ocall->getArg(0), st, false).is_must_alias) {
                    extract_tuple_elem_aliases(ocall->getArg(0), st, out);
                } else {
                    extract_tuple_elem_aliases(ocall->getArg(1), st, out);
                }
                return;
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                extract_tuple_elem_aliases_from_base(iter_arg, /*is_arrow=*/true, st, out);
                return;
            }
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj && md->getIdentifier()) {
                const llvm::StringRef name = md->getName();
                const bool first_is_iter =
                    name == "insert" || name == "emplace" || name == "try_emplace" ||
                    name == "insert_or_assign" || name == "equal_range";
                const bool second_is_iter = (name == "equal_range");
                if (first_is_iter) {
                    ContainerKeyList origins;
                    extract_container_receiver_origins(obj, st, origins);
                    if (!origins.empty()) {
                        AliasInfo info;
                        info.origins = std::move(origins);
                        info.invalidated = false;
                        info.is_iterator = true;
                        add_tuple_elem_alias(out, 0u, info);
                        if (second_is_iter) {
                            add_tuple_elem_alias(out, 1u, info);
                        }
                    }
                }
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                extract_tuple_elem_aliases(call->getArg(0), st, out);
                return;
            }
            if (const std::optional<StdAlgorithmCall> alg = decode_std_algorithm_call(call)) {
                auto add_iter_elem = [&](unsigned elem_idx, unsigned raw_arg_idx) {
                    if (raw_arg_idx >= call->getNumArgs()) return;
                    ContainerKeyList origins;
                    extract_range_or_iter_origins(call->getArg(raw_arg_idx), st, alg->is_ranges,
                                                  origins);
                    if (!origins.empty()) {
                        AliasInfo info;
                        info.origins = std::move(origins);
                        info.invalidated = false;
                        info.is_iterator = true;
                        add_tuple_elem_alias(out, elem_idx, info);
                    }
                };

                const llvm::StringRef name = alg->name;
                if ((name == "equal_range" || name == "minmax_element") && alg->num_args >= 1) {
                    add_iter_elem(0u, alg->first_arg);
                    add_iter_elem(1u, alg->first_arg);
                    return;
                }
                if (alg->is_ranges && is_std_ranges_subrange_type(call->getType()) &&
                    is_std_first_range_iter_algo_name(name, true) && alg->num_args >= 1) {
                    add_iter_elem(0u, alg->first_arg);
                    add_iter_elem(1u, alg->first_arg);
                    return;
                }
                if (name == "mismatch" || (alg->is_ranges && name == "swap_ranges")) {
                    if (alg->is_ranges && alg->num_args >= 2 &&
                        is_ranges_range_arg(call->getArg(alg->first_arg))) {
                        add_iter_elem(0u, alg->first_arg);
                        add_iter_elem(1u, alg->first_arg + 1);
                        return;
                    }
                    if (alg->num_args >= 3) {
                        add_iter_elem(0u, alg->first_arg);
                        add_iter_elem(1u, alg->first_arg + 2);
                        return;
                    }
                }
                if (!alg->is_ranges && name == "partition_copy" && alg->num_args >= 5) {
                    add_iter_elem(0u, alg->first_arg + 2);
                    add_iter_elem(1u, alg->first_arg + 3);
                    return;
                }
                if (!alg->is_ranges && name == "uninitialized_move_n" &&
                    is_tuple_or_pair_type(call->getType()) && alg->num_args >= 3) {
                    add_iter_elem(0u, alg->first_arg);
                    add_iter_elem(1u, alg->first_arg + 2);
                    return;
                }
                if (alg->is_ranges && is_std_ranges_result_type(call->getType())) {
                    if ((name == "for_each" || name == "for_each_n" ||
                         name == "next_permutation" || name == "prev_permutation") &&
                        alg->num_args >= 1) {
                        add_iter_elem(0u, alg->first_arg);
                        return;
                    }
                    if (is_std_in_out_copy_algo_name(name) || name == "move") {
                        add_iter_elem(0u, alg->first_arg);
                        if (!is_std_iter_n_copy_algo_name(name) && alg->num_args >= 2 &&
                            is_ranges_range_arg(call->getArg(alg->first_arg))) {
                            add_iter_elem(1u, alg->first_arg + 1);
                        } else if (alg->num_args >= 3) {
                            add_iter_elem(1u, alg->first_arg + 2);
                        }
                        return;
                    }
                    if (name == "rotate_copy") {
                        add_iter_elem(0u, alg->first_arg);
                        if (alg->num_args >= 3 &&
                            is_ranges_range_arg(call->getArg(alg->first_arg))) {
                            add_iter_elem(1u, alg->first_arg + 2);
                        } else if (alg->num_args >= 4) {
                            add_iter_elem(1u, alg->first_arg + 3);
                        }
                        return;
                    }
                    if (name == "partition_copy") {
                        if (alg->num_args >= 4 &&
                            is_ranges_range_arg(call->getArg(alg->first_arg))) {
                            add_iter_elem(0u, alg->first_arg);
                            add_iter_elem(1u, alg->first_arg + 1);
                            add_iter_elem(2u, alg->first_arg + 2);
                            return;
                        }
                        if (alg->num_args >= 5) {
                            add_iter_elem(0u, alg->first_arg);
                            add_iter_elem(1u, alg->first_arg + 2);
                            add_iter_elem(2u, alg->first_arg + 3);
                            return;
                        }
                        return;
                    }
                    if (name == "transform") {
                        const CXXRecordDecl* res_rd = call->getType()
                                                          .getNonReferenceType()
                                                          .getCanonicalType()
                                                          ->getAsCXXRecordDecl();
                        const bool is_binary = res_rd && res_rd->getIdentifier() &&
                                               res_rd->getName() == "in_in_out_result";
                        if (is_binary) {
                            if (alg->num_args >= 4 &&
                                is_ranges_range_arg(call->getArg(alg->first_arg))) {
                                add_iter_elem(0u, alg->first_arg);
                                add_iter_elem(1u, alg->first_arg + 1);
                                add_iter_elem(2u, alg->first_arg + 2);
                                return;
                            }
                            if (alg->num_args >= 6) {
                                add_iter_elem(0u, alg->first_arg);
                                add_iter_elem(1u, alg->first_arg + 2);
                                add_iter_elem(2u, alg->first_arg + 4);
                                return;
                            }
                        } else {
                            if (alg->num_args >= 3 &&
                                is_ranges_range_arg(call->getArg(alg->first_arg))) {
                                add_iter_elem(0u, alg->first_arg);
                                add_iter_elem(1u, alg->first_arg + 1);
                                return;
                            }
                            if (alg->num_args >= 4) {
                                add_iter_elem(0u, alg->first_arg);
                                add_iter_elem(1u, alg->first_arg + 2);
                                return;
                            }
                        }
                        return;
                    }
                    // C++20 `std::ranges::set_difference` returns `in_out_result<I1, O>`
                    // ({in, out}), NOT `in_in_out_result`.
                    if (name == "set_difference") {
                        if (alg->num_args >= 3 &&
                            is_ranges_range_arg(call->getArg(alg->first_arg))) {
                            add_iter_elem(0u, alg->first_arg);
                            add_iter_elem(1u, alg->first_arg + 2);
                            return;
                        }
                        if (alg->num_args >= 5) {
                            add_iter_elem(0u, alg->first_arg);
                            add_iter_elem(1u, alg->first_arg + 4);
                            return;
                        }
                        return;
                    }
                    if (is_std_two_range_out_algo_name(name)) {
                        if (alg->num_args >= 3 &&
                            is_ranges_range_arg(call->getArg(alg->first_arg))) {
                            add_iter_elem(0u, alg->first_arg);
                            add_iter_elem(1u, alg->first_arg + 1);
                            add_iter_elem(2u, alg->first_arg + 2);
                            return;
                        }
                        if (alg->num_args >= 5) {
                            add_iter_elem(0u, alg->first_arg);
                            add_iter_elem(1u, alg->first_arg + 2);
                            add_iter_elem(2u, alg->first_arg + 4);
                            return;
                        }
                    }
                }
            }
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier()) {
                    const llvm::StringRef name = callee->getName();
                    if (name == "make_pair" || name == "make_tuple" || name == "tie" ||
                        name == "forward_as_tuple") {
                        const bool elem_is_ref = (name == "tie" || name == "forward_as_tuple");
                        for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                            const Expr* arg = call->getArg(i);
                            if (!arg) continue;
                            if (elem_is_ref && arg->isGLValue()) {
                                AliasVarTargetSet ref_targets;
                                extract_alias_var_targets(arg, st, ref_targets);
                                if (!ref_targets.targets.empty()) {
                                    for (const AliasTarget& at : ref_targets.targets) {
                                        if (const AliasInfo* info = lookup_alias_target(at, st)) {
                                            add_tuple_elem_alias(out, i, *info);
                                        }
                                    }
                                    if (!ref_targets.may_be_unknown) continue;
                                }
                            }
                            const QualType arg_ty = arg->getType();
                            if (elem_is_ref || can_hold_container_alias(arg_ty) ||
                                expr_returns_iterator(arg)) {
                                ContainerKeyList origins;
                                extract_alias_origins(
                                    arg, st, origins,
                                    !elem_is_ref && is_non_owning_view_type(arg_ty),
                                    elem_is_ref && arg->isGLValue());
                                if (!origins.empty()) {
                                    AliasInfo info;
                                    info.origins = std::move(origins);
                                    info.invalidated = expr_has_invalidated_alias(arg, st);
                                    info.is_iterator =
                                        (!elem_is_ref || !arg->isGLValue()) &&
                                        (is_iterator_like_type(arg_ty) ||
                                         expr_produces_iterator(arg, st));
                                    add_tuple_elem_alias(out, i, info);
                                }
                            }
                        }
                        return;
                    }
                }
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* parent = cd ? cd->getParent() : nullptr;
            if (ctor->getNumArgs() == 1) {
                const QualType elem0_ty = extract_tuple_type_element_type(ctor->getType(), 0);
                if ((cd && cd->isCopyOrMoveConstructor()) ||
                    (is_tuple_or_pair_type(ctor->getArg(0)->getType()) &&
                     !is_tuple_or_pair_type(elem0_ty))) {
                    extract_tuple_elem_aliases(ctor->getArg(0), st, out);
                    return;
                }
            }
            if (parent && parent->isInStdNamespace() && parent->getIdentifier() &&
                (parent->getName() == "pair" || parent->getName() == "tuple")) {
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const Expr* arg = ctor->getArg(i);
                    if (!arg) continue;
                    QualType elem_ty = extract_tuple_type_element_type(ctor->getType(), i);
                    if (elem_ty.isNull()) elem_ty = arg->getType();
                    const bool elem_is_ref = elem_ty->isReferenceType();
                    if (elem_is_ref && arg->isGLValue()) {
                        AliasVarTargetSet ref_targets;
                        extract_alias_var_targets(arg, st, ref_targets);
                        if (!ref_targets.targets.empty()) {
                            for (const AliasTarget& at : ref_targets.targets) {
                                if (const AliasInfo* info = lookup_alias_target(at, st)) {
                                    add_tuple_elem_alias(out, i, *info);
                                }
                            }
                            if (!ref_targets.may_be_unknown) continue;
                        }
                    }
                    if (can_hold_container_alias(elem_ty) || expr_returns_iterator(arg)) {
                        ContainerKeyList origins;
                        extract_alias_origins(arg, st, origins,
                                              !elem_is_ref && is_non_owning_view_type(elem_ty),
                                              elem_is_ref && arg->isGLValue());
                        if (!origins.empty()) {
                            AliasInfo info;
                            info.origins = std::move(origins);
                            info.invalidated = expr_has_invalidated_alias(arg, st);
                            info.is_iterator =
                                (!elem_is_ref || !arg->isGLValue()) &&
                                (is_iterator_like_type(elem_ty) ||
                                 expr_produces_iterator(arg, st));
                            add_tuple_elem_alias(out, i, info);
                        }
                    }
                }
            }
            return;
        }

        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            const CXXRecordDecl* rd =
                ile->getType().getNonReferenceType().getCanonicalType()->getAsCXXRecordDecl();
            llvm::SmallVector<const FieldDecl*, 4> fields;
            if (rd) {
                for (const FieldDecl* f : rd->fields()) {
                    fields.push_back(f);
                }
            }
            for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                const Expr* elem = ile->getInit(i);
                if (!elem) continue;
                const QualType elem_ty =
                    (i < fields.size() && fields[i]) ? fields[i]->getType() : elem->getType();
                const bool elem_is_ref = elem_ty->isReferenceType();
                if (elem_is_ref && elem->isGLValue()) {
                    AliasVarTargetSet ref_targets;
                    extract_alias_var_targets(elem, st, ref_targets);
                    if (!ref_targets.targets.empty()) {
                        for (const AliasTarget& at : ref_targets.targets) {
                            if (const AliasInfo* info = lookup_alias_target(at, st)) {
                                add_tuple_elem_alias(out, i, *info);
                            }
                        }
                        if (!ref_targets.may_be_unknown) continue;
                    }
                }
                if (can_hold_container_alias(elem_ty) || expr_returns_iterator(elem)) {
                    ContainerKeyList origins;
                    extract_alias_origins(elem, st, origins,
                                          !elem_is_ref && is_non_owning_view_type(elem_ty),
                                          elem_is_ref && elem->isGLValue());
                    if (!origins.empty()) {
                        AliasInfo info;
                        info.origins = std::move(origins);
                        info.invalidated = expr_has_invalidated_alias(elem, st);
                        info.is_iterator =
                            (!elem_is_ref || !elem->isGLValue()) &&
                            (is_iterator_like_type(elem_ty) ||
                             expr_produces_iterator(elem, st));
                        add_tuple_elem_alias(out, i, info);
                    }
                }
            }
            return;
        }

        if (isa<DeclRefExpr>(e) || isa<UnaryOperator>(e) || isa<ArraySubscriptExpr>(e)) {
            const TupleVarTargets targets = resolve_tuple_var_targets(e, st, false);
            for (const ValueDecl* vd : targets.vars) {
                const auto tit = st.tuple_elem_aliases.find(vd);
                if (tit != st.tuple_elem_aliases.end()) {
                    for (const TupleElementAlias& entry : tit->second) {
                        add_tuple_elem_alias(out, entry.index, entry.info);
                    }
                }
                const auto trit = st.tuple_elem_alias_refs.find(vd);
                if (trit != st.tuple_elem_alias_refs.end()) {
                    for (const TupleElementAliasRef& entry : trit->second) {
                        for (const AliasTarget& at : entry.targets.targets) {
                            if (const AliasInfo* info = lookup_alias_target(at, st)) {
                                add_tuple_elem_alias(out, entry.index, *info);
                            }
                        }
                    }
                }
            }
            return;
        }
    }

    void extract_container_ref_keys(const Expr* rhs,
                                    const CfgState& st,
                                    TrackedKeySet& ref_keys) const {
        if (!rhs) return;
        const Expr* unwrapped = strip_place_casts(rhs);
        while (unwrapped) {
            if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(unwrapped)) {
                if (is_lvalue_returning_assignment_op(ocall)) {
                    unwrapped = strip_place_casts(ocall->getArg(0));
                    continue;
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(unwrapped)) {
                if (is_std_identity_ref_call(call)) {
                    unwrapped = strip_place_casts(call->getArg(0));
                    continue;
                }
            } else if (const Expr* cast_sub = unwrap_glvalue_ref_cast(unwrapped)) {
                unwrapped = strip_place_casts(cast_sub);
                continue;
            } else if (const auto* bo = dyn_cast<BinaryOperator>(unwrapped)) {
                if (bo->getOpcode() == BO_Comma) {
                    unwrapped = strip_place_casts(bo->getRHS());
                    continue;
                }
                if (bo->getOpcode() == BO_Assign) {
                    unwrapped = strip_place_casts(bo->getLHS());
                    continue;
                }
            }
            break;
        }
        if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(unwrapped)) {
            if (const ValueDecl* target_vd = canonical_value_decl(dre->getDecl())) {
                const auto rit = st.container_refs.find(target_vd);
                if (rit != st.container_refs.end() && !rit->second.keys.empty()) {
                    ref_keys.join_from(rit->second);
                    return;
                }
            }
            extract_container_keys(unwrapped, st, ref_keys.keys);
        } else if (const auto* call = dyn_cast_or_null<CallExpr>(unwrapped);
                   call && extract_iter_move_arg(call)) {
            const Expr* iter_arg = extract_iter_move_arg(call);
            extract_container_ptr_keys(iter_arg, st, ref_keys);
            if (ref_keys.keys.empty()) {
                extract_container_keys(call, st, ref_keys.keys);
                if (expr_container_may_be_unknown(call, st)) {
                    ref_keys.may_be_unknown = true;
                }
            }
        } else if (const auto* uo = dyn_cast_or_null<UnaryOperator>(unwrapped)) {
            if (uo->getOpcode() == UO_Deref) {
                extract_container_ptr_keys(uo->getSubExpr(), st, ref_keys);
                if (ref_keys.keys.empty()) {
                    extract_container_keys(uo, st, ref_keys.keys);
                }
            }
        } else if (const auto* ase = dyn_cast_or_null<ArraySubscriptExpr>(unwrapped)) {
            if (!unwrap_array_decay(ase->getBase())) {
                extract_container_ptr_keys(ase->getBase(), st, ref_keys);
            } else {
                extract_container_keys(ase, st, ref_keys.keys);
            }
        } else if (const auto* cond = dyn_cast_or_null<ConditionalOperator>(unwrapped)) {
            ContainerKeyList t_keys;
            ContainerKeyList f_keys;
            extract_container_keys(cond->getTrueExpr(), st, t_keys);
            extract_container_keys(cond->getFalseExpr(), st, f_keys);
            for (const ContainerKey& ck : t_keys) {
                add_unique_container_key(ref_keys.keys, ck);
            }
            for (const ContainerKey& ck : f_keys) {
                add_unique_container_key(ref_keys.keys, ck);
            }
            if (t_keys.empty() || f_keys.empty() ||
                expr_container_may_be_unknown(cond->getTrueExpr(), st) ||
                expr_container_may_be_unknown(cond->getFalseExpr(), st)) {
                ref_keys.may_be_unknown = true;
            }
        } else if (unwrapped) {
            extract_container_keys(unwrapped, st, ref_keys.keys);
            if (expr_container_may_be_unknown(unwrapped, st)) {
                ref_keys.may_be_unknown = true;
            }
        }
    }

    void extract_tuple_elem_alias_refs(const Expr* e,
                                       const CfgState& st,
                                       TupleElementAliasRefList& out) const {
        e = strip_transparent(e);
        if (!e) return;

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            switch (cast->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_DerivedToBase:
                case CK_UncheckedDerivedToBase:
                case CK_BaseToDerived:
                case CK_UserDefinedConversion:
                case CK_ConstructorConversion:
                    extract_tuple_elem_alias_refs(cast->getSubExpr(), st, out);
                    return;
                default:
                    return;
            }
        }

        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            extract_tuple_elem_alias_refs(fcast->getSubExpr(), st, out);
            return;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                extract_tuple_elem_alias_refs(*cval ? cond->getTrueExpr() : cond->getFalseExpr(),
                                              st, out);
                return;
            }
            TupleElementAliasRefList t_refs;
            TupleElementAliasRefList f_refs;
            extract_tuple_elem_alias_refs(cond->getTrueExpr(), st, t_refs);
            extract_tuple_elem_alias_refs(cond->getFalseExpr(), st, f_refs);
            auto has_idx = [](const TupleElementAliasRefList& list, unsigned idx) {
                for (const TupleElementAliasRef& entry : list) {
                    if (entry.index == idx) return true;
                }
                return false;
            };
            for (TupleElementAliasRef& entry : t_refs) {
                if (!has_idx(f_refs, entry.index)) entry.targets.may_be_unknown = true;
                add_tuple_elem_alias_ref(out, entry.index, entry.targets);
            }
            for (TupleElementAliasRef& entry : f_refs) {
                if (!has_idx(t_refs, entry.index)) entry.targets.may_be_unknown = true;
                add_tuple_elem_alias_ref(out, entry.index, entry.targets);
            }
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_tuple_elem_alias_refs(bo->getRHS(), st, out);
            } else if (bo->getOpcode() == BO_Assign) {
                extract_tuple_elem_alias_refs(bo->getLHS(), st, out);
            }
            return;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall) && ocall->getOperator() == OO_Equal) {
                extract_tuple_elem_alias_refs(ocall->getArg(0), st, out);
                return;
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                extract_tuple_elem_alias_refs(call->getArg(0), st, out);
                return;
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                extract_tuple_elem_alias_refs_from_base(iter_arg, /*is_arrow=*/true, st, out);
                return;
            }
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier()) {
                    const llvm::StringRef name = callee->getName();
                    if (name == "tie" || name == "forward_as_tuple") {
                        for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                            const Expr* arg = call->getArg(i);
                            if (!arg || !arg->isGLValue()) continue;
                            AliasVarTargetSet targets;
                            extract_alias_var_targets(arg, st, targets);
                            if (!targets.targets.empty()) {
                                add_tuple_elem_alias_ref(out, i, targets);
                            }
                        }
                        return;
                    }
                }
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* parent = cd ? cd->getParent() : nullptr;
            if (ctor->getNumArgs() == 1) {
                const QualType elem0_ty = extract_tuple_type_element_type(ctor->getType(), 0);
                if ((cd && cd->isCopyOrMoveConstructor()) ||
                    (is_tuple_or_pair_type(ctor->getArg(0)->getType()) &&
                     !is_tuple_or_pair_type(elem0_ty))) {
                    TupleElementAliasRefList inner;
                    extract_tuple_elem_alias_refs(ctor->getArg(0), st, inner);
                    for (const TupleElementAliasRef& entry : inner) {
                        if (tuple_type_element_is_reference(ctor->getType(), entry.index)) {
                            add_tuple_elem_alias_ref(out, entry.index, entry.targets);
                        }
                    }
                    return;
                }
            }
            if (parent && parent->isInStdNamespace() && parent->getIdentifier() &&
                (parent->getName() == "pair" || parent->getName() == "tuple")) {
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const Expr* arg = ctor->getArg(i);
                    if (!arg || !arg->isGLValue()) continue;
                    if (!tuple_type_element_is_reference(ctor->getType(), i)) continue;
                    AliasVarTargetSet targets;
                    extract_alias_var_targets(arg, st, targets);
                    if (!targets.targets.empty()) {
                        add_tuple_elem_alias_ref(out, i, targets);
                    }
                }
            }
            return;
        }

        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                const Expr* elem = ile->getInit(i);
                if (!elem || !elem->isGLValue()) continue;
                if (!tuple_type_element_is_reference(ile->getType(), i)) continue;
                AliasVarTargetSet targets;
                extract_alias_var_targets(elem, st, targets);
                if (!targets.targets.empty()) {
                    add_tuple_elem_alias_ref(out, i, targets);
                }
            }
            return;
        }

        if (isa<DeclRefExpr>(e) || isa<UnaryOperator>(e) || isa<ArraySubscriptExpr>(e)) {
            const TupleVarTargets targets = resolve_tuple_var_targets(e, st, false);
            for (const ValueDecl* vd : targets.vars) {
                const auto trit = st.tuple_elem_alias_refs.find(vd);
                if (trit != st.tuple_elem_alias_refs.end()) {
                    for (const TupleElementAliasRef& entry : trit->second) {
                        AliasVarTargetSet ts = entry.targets;
                        if (targets.may_be_unknown) ts.may_be_unknown = true;
                        add_tuple_elem_alias_ref(out, entry.index, ts);
                    }
                }
            }
            return;
        }
    }

    void extract_tuple_elem_container_refs(const Expr* e,
                                           const CfgState& st,
                                           TupleElementContainerRefList& out) const {
        e = strip_transparent(e);
        if (!e) return;

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            switch (cast->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_DerivedToBase:
                case CK_UncheckedDerivedToBase:
                case CK_BaseToDerived:
                case CK_UserDefinedConversion:
                case CK_ConstructorConversion:
                    extract_tuple_elem_container_refs(cast->getSubExpr(), st, out);
                    return;
                default:
                    return;
            }
        }

        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            extract_tuple_elem_container_refs(fcast->getSubExpr(), st, out);
            return;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                extract_tuple_elem_container_refs(*cval ? cond->getTrueExpr() : cond->getFalseExpr(),
                                                  st, out);
                return;
            }
            TupleElementContainerRefList t_refs;
            TupleElementContainerRefList f_refs;
            extract_tuple_elem_container_refs(cond->getTrueExpr(), st, t_refs);
            extract_tuple_elem_container_refs(cond->getFalseExpr(), st, f_refs);
            auto has_idx = [](const TupleElementContainerRefList& list, unsigned idx) {
                for (const TupleElementContainerRef& entry : list) {
                    if (entry.index == idx) return true;
                }
                return false;
            };
            for (TupleElementContainerRef& entry : t_refs) {
                if (!has_idx(f_refs, entry.index)) entry.keys.may_be_unknown = true;
                add_tuple_elem_container_ref(out, entry.index, entry.keys);
            }
            for (TupleElementContainerRef& entry : f_refs) {
                if (!has_idx(t_refs, entry.index)) entry.keys.may_be_unknown = true;
                add_tuple_elem_container_ref(out, entry.index, entry.keys);
            }
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_tuple_elem_container_refs(bo->getRHS(), st, out);
            } else if (bo->getOpcode() == BO_Assign) {
                extract_tuple_elem_container_refs(bo->getLHS(), st, out);
            }
            return;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall) && ocall->getOperator() == OO_Equal) {
                extract_tuple_elem_container_refs(ocall->getArg(0), st, out);
                return;
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                extract_tuple_elem_container_refs(call->getArg(0), st, out);
                return;
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                extract_tuple_elem_container_refs_from_base(iter_arg, /*is_arrow=*/true, st, out);
                return;
            }
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier()) {
                    const llvm::StringRef name = callee->getName();
                    if (name == "tie" || name == "forward_as_tuple") {
                        for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                            const Expr* arg = call->getArg(i);
                            if (!arg || !arg->isGLValue()) continue;
                            const QualType arg_ty = arg->getType();
                            if (!is_container_record_type(arg_ty) &&
                                !arg_ty.getNonReferenceType().getCanonicalType()->isArrayType()) {
                                continue;
                            }
                            TrackedKeySet keys;
                            extract_container_ref_keys(arg, st, keys);
                            if (!keys.keys.empty()) {
                                add_tuple_elem_container_ref(out, i, keys);
                            }
                        }
                        return;
                    }
                }
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* parent = cd ? cd->getParent() : nullptr;
            if (ctor->getNumArgs() == 1) {
                const QualType elem0_ty = extract_tuple_type_element_type(ctor->getType(), 0);
                if ((cd && cd->isCopyOrMoveConstructor()) ||
                    (is_tuple_or_pair_type(ctor->getArg(0)->getType()) &&
                     !is_tuple_or_pair_type(elem0_ty))) {
                    TupleElementContainerRefList inner;
                    extract_tuple_elem_container_refs(ctor->getArg(0), st, inner);
                    for (const TupleElementContainerRef& entry : inner) {
                        if (tuple_type_element_is_reference(ctor->getType(), entry.index)) {
                            add_tuple_elem_container_ref(out, entry.index, entry.keys);
                        }
                    }
                    return;
                }
            }
            if (parent && parent->isInStdNamespace() && parent->getIdentifier() &&
                (parent->getName() == "pair" || parent->getName() == "tuple")) {
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const Expr* arg = ctor->getArg(i);
                    if (!arg || !arg->isGLValue()) continue;
                    const QualType elem_ty = extract_tuple_type_element_type(ctor->getType(), i);
                    if (elem_ty.isNull() || !elem_ty->isReferenceType()) continue;
                    if (!is_container_record_type(elem_ty) &&
                        !elem_ty.getNonReferenceType().getCanonicalType()->isArrayType()) {
                        continue;
                    }
                    TrackedKeySet keys;
                    extract_container_ref_keys(arg, st, keys);
                    if (!keys.keys.empty()) {
                        add_tuple_elem_container_ref(out, i, keys);
                    }
                }
            }
            return;
        }

        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                const Expr* elem = ile->getInit(i);
                if (!elem || !elem->isGLValue()) continue;
                const QualType elem_ty = extract_tuple_type_element_type(ile->getType(), i);
                if (elem_ty.isNull() || !elem_ty->isReferenceType()) continue;
                if (!is_container_record_type(elem_ty) &&
                    !elem_ty.getNonReferenceType().getCanonicalType()->isArrayType()) {
                    continue;
                }
                TrackedKeySet keys;
                extract_container_ref_keys(elem, st, keys);
                if (!keys.keys.empty()) {
                    add_tuple_elem_container_ref(out, i, keys);
                }
            }
            return;
        }

        if (isa<DeclRefExpr>(e) || isa<UnaryOperator>(e) || isa<ArraySubscriptExpr>(e)) {
            const TupleVarTargets targets = resolve_tuple_var_targets(e, st, false);
            for (const ValueDecl* vd : targets.vars) {
                const auto tcit = st.tuple_elem_container_refs.find(vd);
                if (tcit != st.tuple_elem_container_refs.end()) {
                    for (const TupleElementContainerRef& entry : tcit->second) {
                        TrackedKeySet ks = entry.keys;
                        if (targets.may_be_unknown) ks.may_be_unknown = true;
                        add_tuple_elem_container_ref(out, entry.index, ks);
                    }
                }
            }
            return;
        }
    }

    bool expr_produces_iterator(const Expr* e, const CfgState& st) const {
        e = strip_transparent(e);
        if (!e) return false;
        const QualType ty = e->getType();
        if (ty.isNull() || ty->isReferenceType()) return false;
        if (is_iterator_like_type(ty) || is_std_ranges_subrange_type(ty)) return true;
        if (expr_returns_iterator(e)) return true;
        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            return expr_produces_iterator(cast->getSubExpr(), st);
        }
        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            return expr_produces_iterator(fcast->getSubExpr(), st);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            return expr_produces_iterator(cond->getTrueExpr(), st) ||
                   expr_produces_iterator(cond->getFalseExpr(), st);
        }
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                TupleElementAliasList pair_elems;
                extract_tuple_elem_aliases_from_base(me->getBase(), me->isArrow(), st, pair_elems);
                for (const TupleElementAlias& entry : pair_elems) {
                    if (entry.index == *fidx && entry.info.is_iterator) return true;
                }
            }
            return false;
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                const auto it = st.aliases.find(vd);
                if (it != st.aliases.end() && it->second.is_iterator) return true;
                const auto arit = st.alias_refs.find(vd);
                if (arit != st.alias_refs.end()) {
                    for (const AliasTarget& target : arit->second.targets) {
                        if (const AliasInfo* info = lookup_alias_target(target, st)) {
                            if (info->is_iterator) return true;
                        }
                    }
                }
            }
            return false;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            const auto op = uo->getOpcode();
            if (op == UO_PreInc || op == UO_PostInc || op == UO_PreDec || op == UO_PostDec) {
                return expr_produces_iterator(uo->getSubExpr(), st);
            }
            if (op == UO_Deref) {
                const AliasVarTargets ptr_targets =
                    resolve_alias_var_ptr_targets(uo->getSubExpr(), st);
                for (const AliasTarget& target : ptr_targets.targets) {
                    if (const AliasInfo* info = lookup_alias_target(target, st)) {
                        if (info->is_iterator) return true;
                    }
                }
            }
            return false;
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            const AliasVarTargets ptr_targets =
                resolve_alias_var_ptr_targets(ase->getBase(), st);
            for (const AliasTarget& target : ptr_targets.targets) {
                if (const AliasInfo* info = lookup_alias_target(target, st)) {
                    if (info->is_iterator) return true;
                }
            }
            return false;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                return expr_produces_iterator(bo->getRHS(), st);
            }
            if (bo->getOpcode() == BO_Assign) {
                if (resolve_alias_var_targets(bo->getLHS(), st).is_must_alias) {
                    return expr_produces_iterator(bo->getLHS(), st);
                }
                return expr_produces_iterator(bo->getRHS(), st);
            }
            if (bo->getOpcode() == BO_AddAssign || bo->getOpcode() == BO_SubAssign) {
                return expr_produces_iterator(bo->getLHS(), st);
            }
            if (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) {
                return expr_produces_iterator(bo->getLHS(), st) ||
                       expr_produces_iterator(bo->getRHS(), st);
            }
            return false;
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            const OverloadedOperatorKind ook = ocall->getOperator();
            if (is_lvalue_returning_assignment_op(ocall)) {
                if (ook == OO_Equal &&
                    !resolve_alias_var_targets(ocall->getArg(0), st).is_must_alias) {
                    return expr_produces_iterator(ocall->getArg(1), st);
                }
                return expr_produces_iterator(ocall->getArg(0), st);
            }
            if ((ook == OO_Plus || ook == OO_Minus || ook == OO_PlusPlus ||
                 ook == OO_MinusMinus) &&
                ocall->getNumArgs() >= 1) {
                return expr_produces_iterator(ocall->getArg(0), st);
            }
            if (ook != OO_Call) return false;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const auto exit = st.exchange_aliases.find(call);
            if (exit != st.exchange_aliases.end()) {
                return exit->second.info.is_iterator;
            }
            if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                TupleElementAliasList pair_elems;
                extract_tuple_elem_aliases(call->getArg(0), st, pair_elems);
                for (const TupleElementAlias& entry : pair_elems) {
                    if (entry.index == *idx && entry.info.is_iterator) return true;
                }
                return false;
            }
            if (is_std_identity_ref_call(call)) {
                return expr_produces_iterator(call->getArg(0), st);
            }
            if (const std::optional<StdAlgorithmCall> alg = decode_std_algorithm_call(call)) {
                if ((alg->name == "next" || alg->name == "prev") && alg->num_args >= 1) {
                    return expr_produces_iterator(call->getArg(alg->first_arg), st);
                }
                if (const std::optional<unsigned> adapter_arg =
                        std_iterator_adapter_source_arg(call, *alg)) {
                    if (alg->name == "make_const_sentinel") {
                        return expr_produces_iterator(call->getArg(*adapter_arg), st);
                    }
                    return true;
                }
            }
            return false;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            if (ctor->getNumArgs() >= 1) {
                return expr_produces_iterator(ctor->getArg(ctor_alias_source_arg_index(ctor)), st);
            }
            return false;
        }
        return false;
    }

    // Returns true if `e` refers to an already-invalidated alias variable, tuple element,
    // or `std::exchange` result (used when capturing `std::exchange(obj, new_val)`'s
    // pre-exchange state).
    bool expr_has_invalidated_alias(const Expr* e, const CfgState& st) const {
        e = strip_transparent(e);
        if (!e) return false;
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
                    return expr_has_invalidated_alias(cast->getSubExpr(), st);
                default:
                    return false;
            }
        }
        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            return expr_has_invalidated_alias(fcast->getSubExpr(), st);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            return expr_has_invalidated_alias(cond->getTrueExpr(), st) ||
                   expr_has_invalidated_alias(cond->getFalseExpr(), st);
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                const auto ait = st.aliases.find(vd);
                if (ait != st.aliases.end() && ait->second.invalidated) return true;
                const auto arit = st.alias_refs.find(vd);
                if (arit != st.alias_refs.end()) {
                    for (const AliasTarget& target : arit->second.targets) {
                        if (const AliasInfo* info = lookup_alias_target(target, st)) {
                            if (info->invalidated) return true;
                        }
                    }
                }
            }
            return false;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            switch (uo->getOpcode()) {
                case UO_Deref: {
                    const AliasVarTargets ptr_targets =
                        resolve_alias_var_ptr_targets(uo->getSubExpr(), st);
                    for (const AliasTarget& target : ptr_targets.targets) {
                        if (const AliasInfo* info = lookup_alias_target(target, st)) {
                            if (info->invalidated) return true;
                        }
                    }
                    return false;
                }
                case UO_PreInc:
                case UO_PostInc:
                case UO_PreDec:
                case UO_PostDec:
                    return expr_has_invalidated_alias(uo->getSubExpr(), st);
                default:
                    return false;
            }
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            const AliasVarTargets ptr_targets =
                resolve_alias_var_ptr_targets(ase->getBase(), st);
            for (const AliasTarget& target : ptr_targets.targets) {
                if (const AliasInfo* info = lookup_alias_target(target, st)) {
                    if (info->invalidated) return true;
                }
            }
            return false;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                return expr_has_invalidated_alias(bo->getRHS(), st);
            }
            if (bo->getOpcode() == BO_Assign) {
                if (resolve_alias_var_targets(bo->getLHS(), st).is_must_alias) {
                    return expr_has_invalidated_alias(bo->getLHS(), st);
                }
                return expr_has_invalidated_alias(bo->getRHS(), st);
            }
            if (bo->getOpcode() == BO_AddAssign || bo->getOpcode() == BO_SubAssign) {
                return expr_has_invalidated_alias(bo->getLHS(), st);
            }
            if (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) {
                return expr_has_invalidated_alias(bo->getLHS(), st) ||
                       expr_has_invalidated_alias(bo->getRHS(), st);
            }
            return false;
        }
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                TupleElementAliasList pair_elems;
                extract_tuple_elem_aliases_from_base(me->getBase(), me->isArrow(), st, pair_elems);
                for (const TupleElementAlias& entry : pair_elems) {
                    if (entry.index == *fidx && entry.info.invalidated) return true;
                }
            }
            return false;
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            const OverloadedOperatorKind ook = ocall->getOperator();
            if (is_lvalue_returning_assignment_op(ocall)) {
                if (ook == OO_Equal &&
                    !is_non_owning_element_proxy_type(
                        ocall->getArg(0)->getType().getNonReferenceType().getCanonicalType()) &&
                    !resolve_alias_var_targets(ocall->getArg(0), st).is_must_alias) {
                    return expr_has_invalidated_alias(ocall->getArg(1), st);
                }
                return expr_has_invalidated_alias(ocall->getArg(0), st);
            }
            if ((ook == OO_Plus || ook == OO_Minus || ook == OO_PlusPlus ||
                 ook == OO_MinusMinus) &&
                ocall->getNumArgs() >= 1) {
                return expr_has_invalidated_alias(ocall->getArg(0), st);
            }
            if (ook != OO_Call) return false;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                const AliasVarTargets ptr_targets = resolve_alias_var_ptr_targets(iter_arg, st);
                for (const AliasTarget& target : ptr_targets.targets) {
                    if (const AliasInfo* info = lookup_alias_target(target, st)) {
                        if (info->invalidated) return true;
                    }
                }
                return false;
            }
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            if (md && is_iterator_adapter_base_method(md)) {
                if (const Expr* obj = mcall->getImplicitObjectArgument()) {
                    const auto* me =
                        dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                    if (me && me->isArrow()) {
                        const AliasVarTargets ptr_targets = resolve_alias_var_ptr_targets(obj, st);
                        for (const AliasTarget& target : ptr_targets.targets) {
                            if (const AliasInfo* info = lookup_alias_target(target, st)) {
                                if (info->invalidated) return true;
                            }
                        }
                        return false;
                    }
                    return expr_has_invalidated_alias(obj, st);
                }
            }
            return false;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const auto exit = st.exchange_aliases.find(call);
            if (exit != st.exchange_aliases.end()) {
                return exit->second.info.invalidated;
            }
            if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call) ||
                is_std_to_address_call(call)) {
                return expr_has_invalidated_alias(call->getArg(0), st);
            }
            if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                TupleElementAliasList pair_elems;
                extract_tuple_elem_aliases(call->getArg(0), st, pair_elems);
                for (const TupleElementAlias& entry : pair_elems) {
                    if (entry.index == *idx && entry.info.invalidated) return true;
                }
                return false;
            }
            if (const std::optional<StdAlgorithmCall> alg = decode_std_algorithm_call(call)) {
                const llvm::StringRef name = alg->name;
                if ((name == "next" || name == "prev") && alg->num_args >= 1) {
                    return expr_has_invalidated_alias(call->getArg(alg->first_arg), st);
                }
                if (const std::optional<unsigned> adapter_arg =
                        std_iterator_adapter_source_arg(call, *alg)) {
                    return expr_has_invalidated_alias(call->getArg(*adapter_arg), st);
                }
                if (alg->num_args == 1 &&
                    (name == "begin" || name == "cbegin" || name == "end" || name == "cend" ||
                     name == "rbegin" || name == "crbegin" || name == "rend" || name == "crend" ||
                     name == "data" || name == "cdata")) {
                    return expr_has_invalidated_alias(call->getArg(alg->first_arg), st);
                }
            }
            return false;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            if (ctor->getNumArgs() >= 1) {
                return expr_has_invalidated_alias(ctor->getArg(ctor_alias_source_arg_index(ctor)),
                                                  st);
            }
            return false;
        }
        return false;
    }

    // Returns true if `base` is (or wraps) a `std::exchange` call whose saved tuple-element
    // alias at `index` is invalidated.
    bool expr_has_invalidated_exchange_tuple_elem(const Expr* base,
                                                  unsigned index,
                                                  const CfgState& st) const {
        base = strip_transparent(base);
        if (!base) return false;
        if (const auto* cast = dyn_cast<CastExpr>(base)) {
            switch (cast->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_DerivedToBase:
                case CK_UncheckedDerivedToBase:
                case CK_BaseToDerived:
                case CK_UserDefinedConversion:
                case CK_ConstructorConversion:
                    return expr_has_invalidated_exchange_tuple_elem(cast->getSubExpr(), index, st);
                default:
                    return false;
            }
        }
        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(base)) {
            return expr_has_invalidated_exchange_tuple_elem(fcast->getSubExpr(), index, st);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(base)) {
            return expr_has_invalidated_exchange_tuple_elem(cond->getTrueExpr(), index, st) ||
                   expr_has_invalidated_exchange_tuple_elem(cond->getFalseExpr(), index, st);
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(base)) {
            if (bo->getOpcode() == BO_Comma) {
                return expr_has_invalidated_exchange_tuple_elem(bo->getRHS(), index, st);
            }
            return false;
        }
        if (const auto* call = dyn_cast<CallExpr>(base)) {
            if (is_std_identity_ref_call(call)) {
                return expr_has_invalidated_exchange_tuple_elem(call->getArg(0), index, st);
            }
            const auto extit = st.exchange_tuple_elem_aliases.find(call);
            if (extit != st.exchange_tuple_elem_aliases.end()) {
                for (const TupleElementAlias& entry : extit->second) {
                    if (entry.index == index && entry.info.invalidated) return true;
                }
            }
            return false;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(base)) {
            if (ctor->getNumArgs() == 1) {
                return expr_has_invalidated_exchange_tuple_elem(ctor->getArg(0), index, st);
            }
            return false;
        }
        return false;
    }

    // Returns true if `e` derives its alias value from a `std::exchange` result that was
    // already invalidated. When `unwarned_only` is true, ignores `exchange_aliases` entries
    // whose `arg 0` already emitted an InvalidatedAlias diagnostic and does not recurse into
    // tuple-element accesses (`MemberExpr`/`std::get`) which are checked independently.
    bool expr_has_invalidated_exchange_alias(const Expr* e,
                                             const CfgState& st,
                                             bool unwarned_only = false) const {
        e = strip_transparent(e);
        if (!e) return false;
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
                    return expr_has_invalidated_exchange_alias(cast->getSubExpr(), st,
                                                               unwarned_only);
                default:
                    return false;
            }
        }
        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            return expr_has_invalidated_exchange_alias(fcast->getSubExpr(), st, unwarned_only);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            return expr_has_invalidated_exchange_alias(cond->getTrueExpr(), st, unwarned_only) ||
                   expr_has_invalidated_exchange_alias(cond->getFalseExpr(), st, unwarned_only);
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            const auto op = uo->getOpcode();
            if (op == UO_PreInc || op == UO_PostInc || op == UO_PreDec || op == UO_PostDec) {
                return expr_has_invalidated_exchange_alias(uo->getSubExpr(), st, unwarned_only);
            }
            return false;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma || bo->getOpcode() == BO_Assign) {
                return expr_has_invalidated_exchange_alias(bo->getRHS(), st, unwarned_only);
            }
            if (bo->getOpcode() == BO_AddAssign || bo->getOpcode() == BO_SubAssign) {
                return expr_has_invalidated_exchange_alias(bo->getLHS(), st, unwarned_only);
            }
            if (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) {
                return expr_has_invalidated_exchange_alias(bo->getLHS(), st, unwarned_only) ||
                       expr_has_invalidated_exchange_alias(bo->getRHS(), st, unwarned_only);
            }
            return false;
        }
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (!unwarned_only && !me->isArrow()) {
                if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                    return expr_has_invalidated_exchange_tuple_elem(me->getBase(), *fidx, st);
                }
            }
            return false;
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            const OverloadedOperatorKind ook = ocall->getOperator();
            if (is_lvalue_returning_assignment_op(ocall)) {
                return expr_has_invalidated_exchange_alias(
                    ook == OO_Equal ? ocall->getArg(1) : ocall->getArg(0), st, unwarned_only);
            }
            if ((ook == OO_Plus || ook == OO_Minus || ook == OO_PlusPlus ||
                 ook == OO_MinusMinus) &&
                ocall->getNumArgs() >= 1) {
                return expr_has_invalidated_exchange_alias(ocall->getArg(0), st, unwarned_only);
            }
            if (ook != OO_Call) return false;
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            if (!unwarned_only) {
                const CXXMethodDecl* md = mcall->getMethodDecl();
                if (md && is_iterator_adapter_base_method(md)) {
                    if (const Expr* obj = mcall->getImplicitObjectArgument()) {
                        const auto* me =
                            dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                        if (!me || !me->isArrow()) {
                            return expr_has_invalidated_exchange_alias(obj, st, unwarned_only);
                        }
                    }
                }
            }
            return false;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const auto exit = st.exchange_aliases.find(call);
            if (exit != st.exchange_aliases.end()) {
                return exit->second.info.invalidated &&
                       (!unwarned_only || !exit->second.arg0_already_warned);
            }
            if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call) ||
                is_std_to_address_call(call)) {
                return expr_has_invalidated_exchange_alias(call->getArg(0), st, unwarned_only);
            }
            if (!unwarned_only) {
                if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                    return expr_has_invalidated_exchange_tuple_elem(call->getArg(0), *idx, st);
                }
            }
            if (const std::optional<StdAlgorithmCall> alg = decode_std_algorithm_call(call)) {
                const llvm::StringRef name = alg->name;
                if ((name == "next" || name == "prev") && alg->num_args >= 1) {
                    return expr_has_invalidated_exchange_alias(call->getArg(alg->first_arg), st,
                                                               unwarned_only);
                }
                if (const std::optional<unsigned> adapter_arg =
                        std_iterator_adapter_source_arg(call, *alg)) {
                    return expr_has_invalidated_exchange_alias(call->getArg(*adapter_arg), st,
                                                               unwarned_only);
                }
                if (alg->num_args == 1 &&
                    (name == "begin" || name == "cbegin" || name == "end" || name == "cend" ||
                     name == "rbegin" || name == "crbegin" || name == "rend" || name == "crend" ||
                     name == "data" || name == "cdata")) {
                    return expr_has_invalidated_exchange_alias(call->getArg(alg->first_arg), st,
                                                               unwarned_only);
                }
            }
            return false;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            if (ctor->getNumArgs() >= 1) {
                return expr_has_invalidated_exchange_alias(
                    ctor->getArg(ctor_alias_source_arg_index(ctor)), st, unwarned_only);
            }
            return false;
        }
        return false;
    }

    bool expr_returns_iterator(const Expr* e) const {
        e = strip_transparent(e);
        if (!e) return false;
        const bool ret_is_iter = is_possible_iterator_type(e->getType());
        const bool ret_is_subrange = is_std_ranges_subrange_type(e->getType());
        if (!ret_is_iter && !ret_is_subrange) return false;
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma || bo->getOpcode() == BO_Assign) {
                return expr_returns_iterator(bo->getRHS());
            }
            if (bo->getOpcode() == BO_AddAssign || bo->getOpcode() == BO_SubAssign) {
                return expr_returns_iterator(bo->getLHS());
            }
            return false;
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                return expr_returns_iterator(
                    ocall->getOperator() == OO_Equal ? ocall->getArg(1) : ocall->getArg(0));
            }
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            return ret_is_iter &&
                   (is_iterator_returning_method(md) || is_iterator_adapter_base_method(md));
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const std::optional<StdAlgorithmCall> alg = decode_std_algorithm_call(call)) {
                const llvm::StringRef n = alg->name;
                if (ret_is_iter && alg->num_args == 1 &&
                    (n == "begin" || n == "cbegin" || n == "end" || n == "cend" ||
                     n == "rbegin" || n == "crbegin" || n == "rend" || n == "crend")) {
                    return true;
                }
                if (ret_is_iter && n != "make_const_sentinel" &&
                    std_iterator_adapter_source_arg(call, *alg).has_value()) {
                    return true;
                }
                if (std_algorithm_single_iter_source_arg(call, *alg).has_value()) {
                    return true;
                }
            }
        }
        return false;
    }

    bool expr_refers_to_local_storage(const Expr* e,
                                      const CfgState& st,
                                      unsigned depth = 0,
                                      bool allow_state = true) const {
        if (!e || depth > 8) return false;
        e = strip_place_casts(e);
        if (!e) return false;

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const auto* vd = dyn_cast_or_null<VarDecl>(dre->getDecl());
            if (!vd || !vd->hasLocalStorage()) return false;
            if (!vd->getType()->isReferenceType()) return true;
            if (isa<ParmVarDecl>(vd)) return false;
            if (allow_state) {
                const ValueDecl* cvd = canonical_value_decl(vd);
                const auto rit = st.container_refs.find(cvd);
                if (rit != st.container_refs.end() && !rit->second.keys.empty()) {
                    return origin_list_has_local_storage(rit->second.keys);
                }
                const auto ait = st.aliases.find(cvd);
                if (ait != st.aliases.end() && !ait->second.origins.empty()) {
                    return origin_list_has_local_storage(ait->second.origins);
                }
            }
            if (vd->getInit()) {
                return expr_refers_to_local_storage(vd->getInit(), st, depth + 1,
                                                    /*allow_state=*/false);
            }
            return false;
        }
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl())) {
                if (fd->getType()->isReferenceType()) return false;
            }
            if (me->isArrow()) {
                return allow_state && expr_borrows_local_storage(me->getBase(), st, depth + 1);
            }
            return expr_refers_to_local_storage(me->getBase(), st, depth + 1, allow_state);
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                return allow_state && expr_borrows_local_storage(uo->getSubExpr(), st, depth + 1);
            }
            return false;
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (const Expr* arr_base = unwrap_array_decay(ase->getBase())) {
                return expr_refers_to_local_storage(arr_base, st, depth + 1, allow_state);
            }
            return allow_state && expr_borrows_local_storage(ase->getBase(), st, depth + 1);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            return expr_refers_to_local_storage(cond->getTrueExpr(), st, depth + 1, allow_state) ||
                   expr_refers_to_local_storage(cond->getFalseExpr(), st, depth + 1, allow_state);
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                return expr_refers_to_local_storage(bo->getRHS(), st, depth + 1, allow_state);
            }
            if (bo->getOpcode() == BO_Assign || bo->getOpcode() == BO_AddAssign ||
                bo->getOpcode() == BO_SubAssign) {
                return expr_refers_to_local_storage(bo->getLHS(), st, depth + 1, allow_state);
            }
            return false;
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                return expr_refers_to_local_storage(ocall->getArg(0), st, depth + 1, allow_state);
            }
            return false;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                return expr_refers_to_local_storage(call->getArg(0), st, depth + 1, allow_state);
            }
            return false;
        }
        return false;
    }

    static bool origin_list_has_local_storage(const ContainerKeyList& origins) {
        for (const ContainerKey& ck : origins) {
            if (is_local_storage_container_key(ck)) {
                return true;
            }
        }
        return false;
    }

    static bool is_trackable_callback_decl(const ValueDecl* d) {
        if (!d || d->isImplicit()) return false;
        const ValueDecl* cvd = canonical_value_decl(d);
        if (const auto* bd = dyn_cast<BindingDecl>(cvd)) {
            const auto* dd = dyn_cast_or_null<DecompositionDecl>(bd->getDecomposedDecl());
            if (!dd || !dd->hasLocalStorage()) return false;
            if (is_reference_to_existing_object(dd)) return false;
            const QualType qt = bd->getType();
            if (qt.isNull() || qt->isReferenceType()) return false;
            return true;
        }
        const auto* vd = dyn_cast<VarDecl>(cvd);
        if (!vd || !vd->hasLocalStorage() || isa<DecompositionDecl>(vd)) return false;
        const QualType qt = vd->getType();
        if (qt.isNull() || qt->isReferenceType()) return false;
        return true;
    }

    static bool is_escaping_container_key(const ContainerKey& ck) {
        return !is_local_storage_container_key(ck);
    }

    static std::optional<CallbackSlotTarget> container_key_to_callback_slot(
        const ContainerKey& ck) {
        if (!ck.base || !is_local_storage_container_key(ck) ||
            !is_trackable_callback_decl(ck.base)) {
            return std::nullopt;
        }
        CallbackSlotTarget target;
        target.base = canonical_value_decl(ck.base);
        for (const ContainerStep& step : ck.steps) {
            if (step.kind == ContainerStep::Kind::ConstIndex) {
                if (step.is_indirect || step.index < 0 ||
                    static_cast<uint64_t>(step.index) > std::numeric_limits<unsigned>::max()) {
                    return std::nullopt;
                }
                target.path.push_back(static_cast<unsigned>(step.index));
            } else if (step.kind == ContainerStep::Kind::Field) {
                const std::optional<unsigned> fidx = field_capture_index(step.field);
                if (!fidx) return std::nullopt;
                target.path.push_back(*fidx);
            } else {
                return std::nullopt;
            }
        }
        return target;
    }

    static std::optional<CallbackSlotTarget> alias_target_to_callback_slot(
        const AliasTarget& at) {
        if (!at.var || !is_trackable_callback_decl(at.var)) return std::nullopt;
        CallbackSlotTarget target;
        target.base = canonical_value_decl(at.var);
        if (at.tuple_index) target.path.push_back(*at.tuple_index);
        return target;
    }

    CaptureStateTree lookup_decl_capture_tree(const ValueDecl* d, const CfgState& st) const {
        CaptureStateTree tree;
        if (!d) return tree;
        const ValueDecl* cvd = canonical_value_decl(d);
        tree.has_root_ref_lambda = st.ref_lambdas.count(cvd) != 0;
        tree.has_root_local_borrow = st.local_borrows.count(cvd) != 0;
        if (const auto it = st.elem_captures.find(cvd); it != st.elem_captures.end()) {
            tree.join_from(it->second);
        }
        return tree;
    }

    CaptureStateTree slice_capture_tree(const CaptureStateTree& tree,
                                        const CaptureElemPath& prefix,
                                        QualType elem_ty) const {
        CaptureStateTree out = tree.slice(prefix);
        if (!prefix.empty() && !out.has_root_ref_lambda &&
            can_hold_callback_capture(elem_ty)) {
            if (tree.has_root_ref_lambda) {
                out.has_root_ref_lambda = true;
            } else {
                for (const CaptureElemPath& p : tree.elem_ref_lambdas) {
                    if (p.size() < prefix.size() && capture_path_has_prefix(prefix, p)) {
                        out.has_root_ref_lambda = true;
                        break;
                    }
                }
            }
        }
        return out;
    }

    CaptureStateTree lookup_slot_capture_tree(const CallbackSlotTarget& slot,
                                              const CfgState& st,
                                              QualType slot_ty = QualType()) const {
        if (!slot.base) return {};
        const CaptureStateTree base_tree = lookup_decl_capture_tree(slot.base, st);
        if (!slot_ty.isNull()) {
            return slice_capture_tree(base_tree, slot.path, slot_ty);
        }
        return base_tree.slice(slot.path);
    }

    void store_decl_capture_tree(const ValueDecl* d,
                                 const CaptureStateTree& tree,
                                 CfgState& st) const {
        if (!d) return;
        const ValueDecl* cvd = canonical_value_decl(d);
        if (tree.has_root_ref_lambda) st.ref_lambdas.insert(cvd);
        else st.ref_lambdas.erase(cvd);
        if (tree.has_root_local_borrow) st.local_borrows.insert(cvd);
        else st.local_borrows.erase(cvd);
        if (tree.has_elems()) {
            CaptureStateTree elems_only;
            elems_only.elem_ref_lambdas = tree.elem_ref_lambdas;
            elems_only.elem_local_borrows = tree.elem_local_borrows;
            st.elem_captures[cvd] = std::move(elems_only);
        } else {
            st.elem_captures.erase(cvd);
        }
    }

    void overwrite_slot_capture_tree(const CallbackSlotTarget& slot,
                                     const CaptureStateTree& incoming,
                                     CfgState& st) const {
        if (!slot.base) return;
        CaptureStateTree cur = lookup_decl_capture_tree(slot.base, st);
        cur.overwrite_prefix(slot.path, incoming);
        store_decl_capture_tree(slot.base, cur, st);
    }

    void weak_join_slot_capture_tree(const CallbackSlotTarget& slot,
                                     const CaptureStateTree& incoming,
                                     CfgState& st) const {
        if (!slot.base || incoming.empty()) return;
        CaptureStateTree cur = lookup_decl_capture_tree(slot.base, st);
        cur.add_shifted(slot.path, incoming);
        store_decl_capture_tree(slot.base, cur, st);
    }

    void extract_user_ctor_callback_refs_impl(
        const CXXConstructorDecl* cd,
        llvm::ArrayRef<const Expr*> caller_args,
        const CfgState& st,
        TupleElementCallbackRefList& out,
        llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& visited,
        unsigned depth) const {
        if (!cd || depth > 4) return;
        const CXXRecordDecl* parent = cd->getParent();
        if (!parent || parent->isInStdNamespace()) return;
        const auto* cd_def = dyn_cast_or_null<CXXConstructorDecl>(cd->getDefinition());
        if (!cd_def || cd_def->isDeleted() || !visited.insert(cd_def).second) return;

        llvm::DenseMap<const ValueDecl*, const Expr*> param_ref_args;
        const unsigned n_bind = std::min<unsigned>(caller_args.size(), cd_def->getNumParams());
        for (unsigned i = 0; i < n_bind; ++i) {
            const ParmVarDecl* param = cd_def->getParamDecl(i);
            const Expr* arg = caller_args[i];
            if (!param || !param->getType()->isReferenceType() || !arg) continue;
            if (!arg->isGLValue() || is_materialized_temporary_expr(arg)) continue;
            param_ref_args[canonical_value_decl(param)] = arg;
        }
        if (param_ref_args.empty()) {
            visited.erase(cd_def);
            return;
        }

        auto resolve_param_ref_arg = [&](const Expr* init_expr) -> const Expr* {
            init_expr = strip_place_casts(init_expr);
            while (const auto* call = dyn_cast_or_null<CallExpr>(init_expr)) {
                if (is_std_identity_ref_call(call)) {
                    init_expr = strip_place_casts(call->getArg(0));
                    continue;
                }
                break;
            }
            if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(init_expr)) {
                const auto it = param_ref_args.find(canonical_value_decl(dre->getDecl()));
                if (it != param_ref_args.end()) return it->second;
            }
            return nullptr;
        };

        const bool has_flat_layout = record_base_field_offset(parent).has_value();
        for (const CXXCtorInitializer* init : cd_def->inits()) {
            if (!init) continue;
            const Expr* init_expr = init->getInit();
            if (!init_expr) continue;
            if (init->isDelegatingInitializer() ||
                (init->isBaseInitializer() && has_flat_layout)) {
                if (const auto* sub_ctor =
                        dyn_cast_or_null<CXXConstructExpr>(strip_transparent(init_expr))) {
                    llvm::SmallVector<const Expr*, 4> sub_args;
                    sub_args.reserve(sub_ctor->getNumArgs());
                    for (unsigned i = 0; i < sub_ctor->getNumArgs(); ++i) {
                        sub_args.push_back(resolve_param_ref_arg(sub_ctor->getArg(i)));
                    }
                    extract_user_ctor_callback_refs_impl(sub_ctor->getConstructor(), sub_args, st,
                                                         out, visited, depth + 1);
                }
                continue;
            }
            if (init->isMemberInitializer()) {
                const FieldDecl* fd = init->getMember();
                if (!fd || !fd->getType()->isReferenceType()) continue;
                const std::optional<unsigned> fidx = field_capture_index(fd);
                if (!fidx) continue;
                if (const Expr* caller_arg = resolve_param_ref_arg(init_expr)) {
                    const CallbackSlotTargetSet targets = resolve_callback_targets(caller_arg, st);
                    if (!targets.targets.empty() || targets.may_escape) {
                        add_tuple_elem_callback_ref(out, *fidx, targets);
                    }
                }
            }
        }
        visited.erase(cd_def);
    }

    void extract_tuple_elem_callback_refs(const Expr* e,
                                          const CfgState& st,
                                          TupleElementCallbackRefList& out) const {
        e = strip_transparent(e);
        if (!e) return;

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            switch (cast->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_DerivedToBase:
                case CK_UncheckedDerivedToBase:
                case CK_BaseToDerived:
                case CK_UserDefinedConversion:
                case CK_ConstructorConversion:
                    extract_tuple_elem_callback_refs(cast->getSubExpr(), st, out);
                    return;
                default:
                    return;
            }
        }

        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            extract_tuple_elem_callback_refs(fcast->getSubExpr(), st, out);
            return;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                extract_tuple_elem_callback_refs(*cval ? cond->getTrueExpr() : cond->getFalseExpr(),
                                                 st, out);
                return;
            }
            TupleElementCallbackRefList t_refs;
            TupleElementCallbackRefList f_refs;
            extract_tuple_elem_callback_refs(cond->getTrueExpr(), st, t_refs);
            extract_tuple_elem_callback_refs(cond->getFalseExpr(), st, f_refs);
            auto has_idx = [](const TupleElementCallbackRefList& list, unsigned idx) {
                for (const TupleElementCallbackRef& entry : list) {
                    if (entry.index == idx) return true;
                }
                return false;
            };
            for (TupleElementCallbackRef& entry : t_refs) {
                if (!has_idx(f_refs, entry.index)) entry.targets.may_be_unknown = true;
                add_tuple_elem_callback_ref(out, entry.index, entry.targets);
            }
            for (TupleElementCallbackRef& entry : f_refs) {
                if (!has_idx(t_refs, entry.index)) entry.targets.may_be_unknown = true;
                add_tuple_elem_callback_ref(out, entry.index, entry.targets);
            }
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_tuple_elem_callback_refs(bo->getRHS(), st, out);
            } else if (bo->getOpcode() == BO_Assign) {
                extract_tuple_elem_callback_refs(bo->getLHS(), st, out);
            }
            return;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall) && ocall->getOperator() == OO_Equal) {
                extract_tuple_elem_callback_refs(ocall->getArg(0), st, out);
                return;
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                extract_tuple_elem_callback_refs(call->getArg(0), st, out);
                return;
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                extract_tuple_elem_callback_refs_from_base(iter_arg, /*is_arrow=*/true, st, out);
                return;
            }
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier()) {
                    const llvm::StringRef name = callee->getName();
                    if (name == "tie" || name == "forward_as_tuple") {
                        for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                            const Expr* arg = call->getArg(i);
                            if (!arg || !arg->isGLValue() || is_materialized_temporary_expr(arg)) {
                                continue;
                            }
                            const CallbackSlotTargetSet targets = resolve_callback_targets(arg, st);
                            if (!targets.targets.empty() || targets.may_escape) {
                                add_tuple_elem_callback_ref(out, i, targets);
                            }
                        }
                        return;
                    }
                }
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* parent = cd ? cd->getParent() : nullptr;
            if (ctor->getNumArgs() == 1) {
                const QualType elem0_ty = extract_tuple_type_element_type(ctor->getType(), 0);
                if ((cd && cd->isCopyOrMoveConstructor()) ||
                    (is_tuple_or_pair_type(ctor->getType()) &&
                     is_tuple_or_pair_type(ctor->getArg(0)->getType()) &&
                     !is_tuple_or_pair_type(elem0_ty))) {
                    TupleElementCallbackRefList inner;
                    extract_tuple_elem_callback_refs(ctor->getArg(0), st, inner);
                    for (const TupleElementCallbackRef& entry : inner) {
                        if (tuple_type_element_is_reference(ctor->getType(), entry.index)) {
                            add_tuple_elem_callback_ref(out, entry.index, entry.targets);
                        }
                    }
                    return;
                }
            }
            if (parent && parent->isInStdNamespace() && parent->getIdentifier() &&
                (parent->getName() == "pair" || parent->getName() == "tuple" ||
                 parent->getName() == "tuple_pair")) {
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const Expr* arg = ctor->getArg(i);
                    if (!arg || !arg->isGLValue() || is_materialized_temporary_expr(arg)) continue;
                    if (!tuple_type_element_is_reference(ctor->getType(), i)) continue;
                    const CallbackSlotTargetSet targets = resolve_callback_targets(arg, st);
                    if (!targets.targets.empty() || targets.may_escape) {
                        add_tuple_elem_callback_ref(out, i, targets);
                    }
                }
                return;
            }
            if (cd && parent && !parent->isInStdNamespace()) {
                llvm::SmallVector<const Expr*, 4> args;
                args.reserve(ctor->getNumArgs());
                for (const Expr* arg : ctor->arguments()) {
                    args.push_back(arg);
                }
                llvm::SmallPtrSet<const CXXConstructorDecl*, 4> visited;
                extract_user_ctor_callback_refs_impl(cd, args, st, out, visited, 0);
            }
            return;
        }

        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                const Expr* elem = ile->getInit(i);
                if (!elem || !elem->isGLValue() || is_materialized_temporary_expr(elem)) continue;
                if (!tuple_type_element_is_reference(ile->getType(), i)) continue;
                const CallbackSlotTargetSet targets = resolve_callback_targets(elem, st);
                if (!targets.targets.empty() || targets.may_escape) {
                    add_tuple_elem_callback_ref(out, i, targets);
                }
            }
            return;
        }

        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(e)) {
            const auto inits = plie->getInitExprs();
            for (unsigned i = 0; i < inits.size(); ++i) {
                const Expr* elem = inits[i];
                if (!elem || !elem->isGLValue() || is_materialized_temporary_expr(elem)) continue;
                if (!tuple_type_element_is_reference(plie->getType(), i)) continue;
                const CallbackSlotTargetSet targets = resolve_callback_targets(elem, st);
                if (!targets.targets.empty() || targets.may_escape) {
                    add_tuple_elem_callback_ref(out, i, targets);
                }
            }
            return;
        }

        if (isa<DeclRefExpr>(e) || isa<UnaryOperator>(e) || isa<ArraySubscriptExpr>(e)) {
            const CallbackSlotTargetSet base_targets = resolve_callback_targets(e, st);
            for (const CallbackSlotTarget& slot : base_targets.targets) {
                if (!slot.path.empty()) continue;
                const auto it = st.tuple_elem_callback_refs.find(slot.base);
                if (it == st.tuple_elem_callback_refs.end()) continue;
                for (const TupleElementCallbackRef& entry : it->second) {
                    CallbackSlotTargetSet ts = entry.targets;
                    if (base_targets.may_be_unknown) ts.may_be_unknown = true;
                    add_tuple_elem_callback_ref(out, entry.index, ts);
                }
            }
            return;
        }
    }

    void extract_tuple_elem_callback_refs_from_base(const Expr* base,
                                                    bool is_arrow,
                                                    const CfgState& st,
                                                    TupleElementCallbackRefList& out) const {
        if (is_arrow) {
            const CallbackSlotTargetSet base_targets = resolve_callback_ptr_targets(base, st);
            for (const CallbackSlotTarget& slot : base_targets.targets) {
                if (!slot.path.empty()) continue;
                const auto it = st.tuple_elem_callback_refs.find(slot.base);
                if (it == st.tuple_elem_callback_refs.end()) continue;
                for (const TupleElementCallbackRef& entry : it->second) {
                    CallbackSlotTargetSet ts = entry.targets;
                    if (base_targets.may_be_unknown) ts.may_be_unknown = true;
                    add_tuple_elem_callback_ref(out, entry.index, ts);
                }
            }
            return;
        }
        extract_tuple_elem_callback_refs(base, st, out);
    }

    CallbackSlotTargetSet resolve_callback_ptr_targets(const Expr* ptr_expr,
                                                       const CfgState& st) const {
        CallbackSlotTargetSet res;
        ptr_expr = strip_place_casts(ptr_expr);
        if (!ptr_expr) {
            res.may_be_unknown = true;
            res.may_escape = true;
            return res;
        }

        while (const auto* call = dyn_cast_or_null<CallExpr>(ptr_expr)) {
            if (call->getNumArgs() == 1 &&
                (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call) ||
                 is_std_to_address_call(call))) {
                ptr_expr = strip_place_casts(call->getArg(0));
                continue;
            }
            if (call->getNumArgs() == 1) {
                if (const FunctionDecl* callee = call->getDirectCallee()) {
                    const bool is_addressof =
                        (callee->isInStdNamespace() && callee->getIdentifier() &&
                         callee->getName() == "addressof") ||
                        callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                    if (is_addressof) {
                        return resolve_callback_targets(call->getArg(0), st);
                    }
                }
            }
            break;
        }
        if (!ptr_expr) {
            res.may_be_unknown = true;
            res.may_escape = true;
            return res;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(ptr_expr)) {
            if (uo->getOpcode() == UO_AddrOf) {
                return resolve_callback_targets(uo->getSubExpr(), st);
            }
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(ptr_expr)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                return resolve_callback_ptr_targets(
                    *cval ? cond->getTrueExpr() : cond->getFalseExpr(), st);
            }
            const CallbackSlotTargetSet t = resolve_callback_ptr_targets(cond->getTrueExpr(), st);
            const CallbackSlotTargetSet f = resolve_callback_ptr_targets(cond->getFalseExpr(), st);
            res.join_from(t);
            res.join_from(f);
            if (t.targets.empty() || f.targets.empty()) res.may_be_unknown = true;
            return res;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(ptr_expr)) {
            if (bo->getOpcode() == BO_Comma) {
                return resolve_callback_ptr_targets(bo->getRHS(), st);
            }
        }

        const QualType ty = ptr_expr->getType().getNonReferenceType().getCanonicalType();
        if (!ty->isPointerType() || ty->isFunctionPointerType()) {
            res.may_be_unknown = true;
            res.may_escape = true;
            return res;
        }

        // First check pointer-to-alias-variable tracking (e.g., `int** pp = &p;` where `p` is
        // a local pointer/view/iterator tracked in `local_borrows`).
        AliasVarTargetSet alias_ptr_info;
        extract_alias_var_ptr_targets(ptr_expr, st, alias_ptr_info);
        if (!alias_ptr_info.targets.empty()) {
            for (const AliasTarget& target : alias_ptr_info.targets) {
                if (const std::optional<CallbackSlotTarget> slot =
                        alias_target_to_callback_slot(target)) {
                    add_unique_callback_slot(res.targets, *slot);
                    continue;
                }
                res.may_be_unknown = true;
                if (!target.is_tuple_elem()) res.may_escape = true;
            }
            if (alias_ptr_info.may_be_unknown) {
                res.may_be_unknown = true;
                res.may_escape = true;
            }
            return res;
        }

        TrackedKeySet ptr_info;
        extract_container_ptr_keys(ptr_expr, st, ptr_info);
        if (ptr_info.keys.empty()) {
            res.may_be_unknown = true;
            res.may_escape = true;
            return res;
        }
        for (const ContainerKey& ck : ptr_info.keys) {
            if (is_escaping_container_key(ck)) {
                res.may_be_unknown = true;
                res.may_escape = true;
                continue;
            }
            if (const std::optional<CallbackSlotTarget> slot =
                    container_key_to_callback_slot(ck)) {
                add_unique_callback_slot(res.targets, *slot);
                continue;
            }
            res.may_be_unknown = true;
        }
        if (ptr_info.may_be_unknown) {
            res.may_be_unknown = true;
            res.may_escape = true;
        }
        return res;
    }

    CallbackSlotTargetSet resolve_callback_targets(const Expr* e, const CfgState& st) const {
        CallbackSlotTargetSet res;
        e = strip_place_casts(e);
        if (!e) {
            res.may_be_unknown = true;
            return res;
        }

        auto append_index_to_targets = [&](CallbackSlotTargetSet base, unsigned idx) {
            for (CallbackSlotTarget& slot : base.targets) {
                slot.path.push_back(idx);
            }
            if (base.targets.empty()) base.may_be_unknown = true;
            return base;
        };

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                return resolve_callback_targets(ocall->getArg(0), st);
            }
            if (ocall->getOperator() == OO_Subscript && ocall->getNumArgs() >= 2 &&
                is_std_array_type(ocall->getArg(0)->getType())) {
                const CallbackSlotTargetSet base = resolve_callback_targets(ocall->getArg(0), st);
                if (const std::optional<unsigned> cidx =
                        extract_const_unsigned_index(ocall->getArg(1))) {
                    return append_index_to_targets(base, *cidx);
                }
                res.may_be_unknown = true;
                res.may_escape = base.may_escape || is_escaping_assignment_target(ocall->getArg(0));
                return res;
            }
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj && is_std_array_type(obj->getType())) {
                std::optional<unsigned> elem_idx;
                if (md->getOverloadedOperator() == OO_Subscript && mcall->getNumArgs() >= 1) {
                    elem_idx = extract_const_unsigned_index(mcall->getArg(0));
                } else if (md->getIdentifier()) {
                    const llvm::StringRef name = md->getName();
                    if (name == "at" && mcall->getNumArgs() >= 1) {
                        elem_idx = extract_const_unsigned_index(mcall->getArg(0));
                    } else if (name == "front" && mcall->getNumArgs() == 0) {
                        elem_idx = 0u;
                    } else if (name == "back" && mcall->getNumArgs() == 0) {
                        if (const std::optional<unsigned> sz =
                                extract_std_array_size(obj->getType());
                            sz && *sz > 0) {
                            elem_idx = *sz - 1u;
                        }
                    }
                }
                const bool is_arrow =
                    isa<MemberExpr>(mcall->getCallee()->IgnoreParens()) &&
                    cast<MemberExpr>(mcall->getCallee()->IgnoreParens())->isArrow();
                const CallbackSlotTargetSet base =
                    is_arrow ? resolve_callback_ptr_targets(obj, st)
                             : resolve_callback_targets(obj, st);
                if (elem_idx) {
                    return append_index_to_targets(base, *elem_idx);
                }
                res.may_be_unknown = true;
                res.may_escape = base.may_escape || is_escaping_assignment_target(obj);
                return res;
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                return resolve_callback_targets(call->getArg(0), st);
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                return resolve_callback_ptr_targets(iter_arg, st);
            }
            if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                if (std_get_element_is_reference(call->getArg(0), *idx)) {
                    TupleElementCallbackRefList elem_refs;
                    extract_tuple_elem_callback_refs(call->getArg(0), st, elem_refs);
                    for (const TupleElementCallbackRef& entry : elem_refs) {
                        if (entry.index == *idx) return entry.targets;
                    }
                    res.may_be_unknown = true;
                    res.may_escape = true;
                    return res;
                }
                return append_index_to_targets(resolve_callback_targets(call->getArg(0), st), *idx);
            }
            res.may_be_unknown = true;
            res.may_escape = is_escaping_assignment_target(e);
            return res;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl())) {
                if (const std::optional<unsigned> fidx = member_expr_capture_index(me)) {
                    if (fd->getType()->isReferenceType()) {
                        TupleElementCallbackRefList elem_refs;
                        extract_tuple_elem_callback_refs_from_base(me->getBase(), me->isArrow(), st,
                                                                   elem_refs);
                        for (const TupleElementCallbackRef& entry : elem_refs) {
                            if (entry.index == *fidx) return entry.targets;
                        }
                        res.may_be_unknown = true;
                        res.may_escape = true;
                        return res;
                    }
                    CallbackSlotTargetSet base =
                        me->isArrow() ? resolve_callback_ptr_targets(me->getBase(), st)
                                      : resolve_callback_targets(me->getBase(), st);
                    base = append_index_to_targets(std::move(base), *fidx);
                    if (base.targets.empty() && !base.may_escape) {
                        base.may_escape = is_escaping_assignment_target(me);
                    }
                    return base;
                }
            }
            res.may_be_unknown = true;
            res.may_escape = is_escaping_assignment_target(me);
            if (!res.may_escape) {
                ContainerKeyList cks;
                extract_container_keys(me, st, cks);
                for (const ContainerKey& ck : cks) {
                    if (is_escaping_container_key(ck)) {
                        res.may_escape = true;
                        break;
                    }
                }
            }
            return res;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* cvd = canonical_value_decl(dre->getDecl());
            if (!cvd) {
                res.may_be_unknown = true;
                return res;
            }
            if (is_trackable_callback_decl(cvd)) {
                res.targets.push_back(CallbackSlotTarget{cvd, {}});
                return res;
            }
            if (const auto crit = st.callback_refs.find(cvd); crit != st.callback_refs.end()) {
                return crit->second;
            }
            if (const auto* vd = dyn_cast<VarDecl>(cvd)) {
                if (vd->hasGlobalStorage()) {
                    res.may_be_unknown = true;
                    res.may_escape = true;
                    return res;
                }
                if (isa<ParmVarDecl>(vd) && vd->getType()->isReferenceType()) {
                    res.may_be_unknown = true;
                    res.may_escape = true;
                    return res;
                }
            }
            const bool is_ref_decl =
                (isa<VarDecl>(cvd) && cvd->getType()->isReferenceType()) || isa<BindingDecl>(cvd);
            if (is_ref_decl) {
                const auto ait = st.alias_refs.find(cvd);
                if (ait != st.alias_refs.end() && !ait->second.targets.empty()) {
                    for (const AliasTarget& t : ait->second.targets) {
                        if (const std::optional<CallbackSlotTarget> slot =
                                alias_target_to_callback_slot(t)) {
                            add_unique_callback_slot(res.targets, *slot);
                            continue;
                        }
                        res.may_be_unknown = true;
                        if (!t.is_tuple_elem()) res.may_escape = true;
                    }
                    if (ait->second.may_be_unknown) {
                        res.may_be_unknown = true;
                        res.may_escape = true;
                    }
                    return res;
                }
                const auto rit = st.container_refs.find(cvd);
                if (rit != st.container_refs.end() && !rit->second.keys.empty()) {
                    for (const ContainerKey& ck : rit->second.keys) {
                        if (is_escaping_container_key(ck)) {
                            res.may_be_unknown = true;
                            res.may_escape = true;
                            continue;
                        }
                        if (const std::optional<CallbackSlotTarget> slot =
                                container_key_to_callback_slot(ck)) {
                            add_unique_callback_slot(res.targets, *slot);
                            continue;
                        }
                        res.may_be_unknown = true;
                    }
                    if (rit->second.may_be_unknown) {
                        res.may_be_unknown = true;
                        res.may_escape = true;
                    }
                    return res;
                }
                // Unknown local reference / reference binding (e.g. `auto& r = get_global_cb();`).
                res.may_be_unknown = true;
                res.may_escape = !lookup_decl_capture_tree(cvd, st).any_ref_lambda();
                return res;
            }
            res.may_be_unknown = true;
            res.may_escape = is_escaping_assignment_target(e);
            return res;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                return resolve_callback_targets(
                    *cval ? cond->getTrueExpr() : cond->getFalseExpr(), st);
            }
            const CallbackSlotTargetSet t = resolve_callback_targets(cond->getTrueExpr(), st);
            const CallbackSlotTargetSet f = resolve_callback_targets(cond->getFalseExpr(), st);
            res.join_from(t);
            res.join_from(f);
            if (t.targets.empty() || f.targets.empty()) res.may_be_unknown = true;
            return res;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                return resolve_callback_targets(bo->getRHS(), st);
            }
            if (bo->getOpcode() == BO_Assign) {
                return resolve_callback_targets(bo->getLHS(), st);
            }
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                return resolve_callback_ptr_targets(uo->getSubExpr(), st);
            }
            res.may_be_unknown = true;
            return res;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (const Expr* arr_base = unwrap_array_decay(ase->getBase())) {
                const CallbackSlotTargetSet base = resolve_callback_targets(arr_base, st);
                if (const std::optional<unsigned> cidx =
                        extract_const_unsigned_index(ase->getIdx())) {
                    return append_index_to_targets(base, *cidx);
                }
                res.may_be_unknown = true;
                res.may_escape = base.may_escape || is_escaping_assignment_target(arr_base);
                return res;
            }
            return resolve_callback_ptr_targets(ase->getBase(), st);
        }

        res.may_be_unknown = true;
        res.may_escape = is_escaping_assignment_target(e);
        if (!res.may_escape) {
            ContainerKeyList cks;
            extract_container_keys(e, st, cks);
            for (const ContainerKey& ck : cks) {
                if (is_escaping_container_key(ck)) {
                    res.may_escape = true;
                    break;
                }
            }
        }
        return res;
    }

    static bool is_std_reference_wrapper_type(QualType qt) {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        return rd && rd->isInStdNamespace() && rd->getIdentifier() &&
               rd->getName() == "reference_wrapper";
    }

    static bool is_local_borrow_value_type(QualType qt) {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        if (qt.isNull()) return false;
        return (qt->isPointerType() && !qt->isFunctionPointerType()) ||
               is_non_owning_view_type(qt) || is_non_owning_element_proxy_type(qt) ||
               is_iterator_like_type(qt) || is_std_reference_wrapper_type(qt);
    }

    bool expr_borrows_local_storage(const Expr* e, const CfgState& st, unsigned depth = 0) const {
        if (!e || depth > 8) return false;
        e = strip_transparent(e);
        if (!e) return false;

        // Guard on the expression's own type BEFORE unwrapping casts so scalar or owned
        // conversions (e.g. `bool has_p = p;`, `static_cast<bool>(&x)`,
        // `reinterpret_cast<uintptr_t>(p)`, `std::string copy(sv)`) do not propagate
        // local-borrow taint.
        const QualType ty = e->getType().getNonReferenceType().getCanonicalType();
        if (!is_local_borrow_value_type(ty)) return false;

        if (isa<CXXThisExpr>(e)) return true;

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_AddrOf) {
                if (expr_refers_to_local_storage(uo->getSubExpr(), st, depth + 1)) return true;
            } else if (uo->getOpcode() == UO_Deref) {
                const CallbackSlotTargetSet targets =
                    resolve_callback_ptr_targets(uo->getSubExpr(), st);
                for (const CallbackSlotTarget& slot : targets.targets) {
                    if (lookup_slot_capture_tree(slot, st).has_root_local_borrow) return true;
                }
                return false;
            } else {
                return false;
            }
        }

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            if (cast->getCastKind() == CK_ArrayToPointerDecay) {
                if (expr_refers_to_local_storage(cast->getSubExpr(), st, depth + 1)) return true;
            } else {
                return expr_borrows_local_storage(cast->getSubExpr(), st, depth + 1);
            }
        }

        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            return expr_borrows_local_storage(fcast->getSubExpr(), st, depth + 1);
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            return expr_borrows_local_storage(cond->getTrueExpr(), st, depth + 1) ||
                   expr_borrows_local_storage(cond->getFalseExpr(), st, depth + 1);
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                return expr_borrows_local_storage(bo->getRHS(), st, depth + 1);
            }
            if (bo->getOpcode() == BO_Assign) {
                if (resolve_callback_targets(bo->getLHS(), st).is_must_alias()) {
                    return expr_borrows_local_storage(bo->getLHS(), st, depth + 1);
                }
                return expr_borrows_local_storage(bo->getRHS(), st, depth + 1);
            }
            if (bo->getOpcode() == BO_AddAssign || bo->getOpcode() == BO_SubAssign) {
                return expr_borrows_local_storage(bo->getLHS(), st, depth + 1);
            }
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                if (ocall->getOperator() == OO_Equal &&
                    !resolve_callback_targets(ocall->getArg(0), st).is_must_alias()) {
                    return expr_borrows_local_storage(ocall->getArg(1), st, depth + 1);
                }
                return expr_borrows_local_storage(ocall->getArg(0), st, depth + 1);
            }
            if (ocall->getOperator() == OO_Subscript && ocall->getNumArgs() >= 2 &&
                is_std_array_type(ocall->getArg(0)->getType())) {
                const CallbackSlotTargetSet targets = resolve_callback_targets(ocall, st);
                for (const CallbackSlotTarget& slot : targets.targets) {
                    if (lookup_slot_capture_tree(slot, st).has_root_local_borrow) return true;
                }
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (st.exchange_local_borrows.count(call)) return true;
            if (const auto ex_it = st.exchange_captures.find(call);
                ex_it != st.exchange_captures.end() && ex_it->second.has_root_local_borrow) {
                return true;
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                const CallbackSlotTargetSet targets =
                    resolve_callback_ptr_targets(iter_arg, st);
                for (const CallbackSlotTarget& slot : targets.targets) {
                    if (lookup_slot_capture_tree(slot, st).has_root_local_borrow) return true;
                }
                return false;
            }
            if (call->getNumArgs() == 1) {
                if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call) ||
                    is_std_to_address_call(call)) {
                    return expr_borrows_local_storage(call->getArg(0), st, depth + 1);
                }
                if (const FunctionDecl* callee = call->getDirectCallee()) {
                    const bool is_ref_or_addr =
                        (callee->isInStdNamespace() && callee->getIdentifier() &&
                         (callee->getName() == "addressof" || callee->getName() == "ref" ||
                          callee->getName() == "cref" || callee->getName() == "back_inserter" ||
                          callee->getName() == "front_inserter")) ||
                        callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                    if (is_ref_or_addr) {
                        if (expr_refers_to_local_storage(call->getArg(0), st, depth + 1)) {
                            return true;
                        }
                    }
                }
            }
            if (extract_std_get_index(call).has_value() || isa<CXXMemberCallExpr>(call)) {
                const CallbackSlotTargetSet targets = resolve_callback_targets(call, st);
                for (const CallbackSlotTarget& slot : targets.targets) {
                    if (lookup_slot_capture_tree(slot, st).has_root_local_borrow) return true;
                }
            }
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* vd = canonical_value_decl(dre->getDecl());
            if (vd && st.local_borrows.count(vd)) return true;
            const CallbackSlotTargetSet targets = resolve_callback_targets(dre, st);
            for (const CallbackSlotTarget& slot : targets.targets) {
                if (lookup_slot_capture_tree(slot, st).has_root_local_borrow) return true;
            }
        }

        if (isa<MemberExpr>(e) || isa<ArraySubscriptExpr>(e)) {
            const CallbackSlotTargetSet targets = resolve_callback_targets(e, st);
            for (const CallbackSlotTarget& slot : targets.targets) {
                if (lookup_slot_capture_tree(slot, st).has_root_local_borrow) return true;
            }
        }

        ContainerKeyList origins;
        extract_alias_origins(e, st, origins, is_non_owning_view_type(ty));
        if (origin_list_has_local_storage(origins)) return true;

        if (ty->isPointerType() && !ty->isFunctionPointerType()) {
            TrackedKeySet ptr_keys;
            extract_container_ptr_keys(e, st, ptr_keys);
            if (origin_list_has_local_storage(ptr_keys.keys)) return true;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
            const bool is_std_container_inserter =
                rd && rd->isInStdNamespace() && rd->getIdentifier() &&
                (rd->getName() == "back_insert_iterator" ||
                 rd->getName() == "front_insert_iterator");
            if ((!cd || !cd->isCopyOrMoveConstructor()) &&
                (is_std_reference_wrapper_type(ty) || is_std_container_inserter) &&
                ctor->getNumArgs() == 1 &&
                expr_refers_to_local_storage(ctor->getArg(0), st, depth + 1)) {
                return true;
            }
            for (const Expr* arg : ctor->arguments()) {
                if (expr_borrows_local_storage(arg, st, depth + 1)) return true;
            }
        }

        return false;
    }

    struct CtorEvalEnv {
        const llvm::DenseMap<const ValueDecl*, CaptureStateTree>* var_trees = nullptr;
        const CaptureStateTree* this_tree = nullptr;
    };

    static void collect_record_flat_fields(const CXXRecordDecl* rd,
                                           llvm::SmallVectorImpl<const FieldDecl*>& out,
                                           unsigned depth = 0) {
        if (!rd || !rd->hasDefinition() || depth > 8) return;
        for (const CXXBaseSpecifier& base : rd->bases()) {
            const CXXRecordDecl* base_rd =
                base.getType().getCanonicalType()->getAsCXXRecordDecl();
            collect_record_flat_fields(base_rd, out, depth + 1);
        }
        for (const FieldDecl* fd : rd->fields()) {
            if (fd) out.push_back(fd);
        }
    }

    static void taint_opaque_record_fields(const CXXRecordDecl* rd, CaptureStateTree& out) {
        if (!rd || !rd->hasDefinition() || rd->isInStdNamespace() ||
            !record_base_field_offset(rd).has_value()) {
            out.has_root_ref_lambda = true;
            return;
        }
        llvm::SmallVector<const FieldDecl*, 8> fields;
        collect_record_flat_fields(rd, fields);
        bool marked_any_field = false;
        bool has_erased_storage = false;
        for (const FieldDecl* fd : fields) {
            if (!fd) continue;
            const QualType fty = fd->getType();
            if (can_hold_callback_capture(fty)) {
                if (const std::optional<unsigned> fidx = field_capture_index(fd)) {
                    add_unique_capture_path(out.elem_ref_lambdas, CaptureElemPath{*fidx});
                    marked_any_field = true;
                } else {
                    has_erased_storage = true;
                }
            } else if (is_potential_erased_storage_type(fty)) {
                has_erased_storage = true;
            }
        }
        if (!marked_any_field || has_erased_storage) {
            out.has_root_ref_lambda = true;
        }
    }

    bool resolve_ctor_this_path(const Expr* e,
                                CaptureElemPath& path_out,
                                QualType& target_ty_out,
                                unsigned depth = 0) const {
        if (!e || depth > 8) return false;
        e = strip_place_casts(e);
        if (!e) return false;

        if (const auto* te = dyn_cast<CXXThisExpr>(e)) {
            path_out.clear();
            target_ty_out = extract_deref_element_type(te->getType());
            return true;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref &&
                isa_and_nonnull<CXXThisExpr>(strip_place_casts(uo->getSubExpr()))) {
                path_out.clear();
                target_ty_out = uo->getType();
                return true;
            }
            return false;
        }
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
            if (!fd) return false;
            const std::optional<unsigned> fidx = member_expr_capture_index(me);
            if (!fidx) return false;
            if (me->isArrow()) {
                const auto* te =
                    dyn_cast_or_null<CXXThisExpr>(strip_place_casts(me->getBase()));
                if (!te) return false;
                const QualType this_obj_ty = extract_deref_element_type(te->getType());
                const CXXRecordDecl* this_rd =
                    this_obj_ty.isNull() ? nullptr : this_obj_ty->getAsCXXRecordDecl();
                if (this_rd && !this_rd->isInStdNamespace() &&
                    !record_base_field_offset(this_rd).has_value()) {
                    return false;
                }
                path_out.clear();
                path_out.push_back(*fidx);
                target_ty_out = fd->getType();
                return true;
            }
            if (!resolve_ctor_this_path(me->getBase(), path_out, target_ty_out, depth + 1)) {
                return false;
            }
            path_out.push_back(*fidx);
            target_ty_out = fd->getType();
            return true;
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            const Expr* arr_base = unwrap_array_decay(ase->getBase());
            if (!arr_base) return false;
            const std::optional<unsigned> cidx = extract_const_unsigned_index(ase->getIdx());
            if (!cidx) return false;
            if (!resolve_ctor_this_path(arr_base, path_out, target_ty_out, depth + 1)) {
                return false;
            }
            path_out.push_back(*cidx);
            target_ty_out = ase->getType();
            return true;
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (ocall->getOperator() == OO_Subscript && ocall->getNumArgs() >= 2 &&
                is_std_array_type(ocall->getArg(0)->getType())) {
                const std::optional<unsigned> cidx =
                    extract_const_unsigned_index(ocall->getArg(1));
                if (!cidx) return false;
                if (!resolve_ctor_this_path(ocall->getArg(0), path_out, target_ty_out,
                                            depth + 1)) {
                    return false;
                }
                path_out.push_back(*cidx);
                target_ty_out = ocall->getType();
                return true;
            }
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj && is_std_array_type(obj->getType())) {
                std::optional<unsigned> elem_idx;
                if (md->getOverloadedOperator() == OO_Subscript && mcall->getNumArgs() >= 1) {
                    elem_idx = extract_const_unsigned_index(mcall->getArg(0));
                } else if (md->getIdentifier()) {
                    const llvm::StringRef name = md->getName();
                    if (name == "at" && mcall->getNumArgs() >= 1) {
                        elem_idx = extract_const_unsigned_index(mcall->getArg(0));
                    } else if (name == "front" && mcall->getNumArgs() == 0) {
                        elem_idx = 0u;
                    } else if (name == "back" && mcall->getNumArgs() == 0) {
                        if (const std::optional<unsigned> sz =
                                extract_std_array_size(obj->getType());
                            sz && *sz > 0) {
                            elem_idx = *sz - 1u;
                        }
                    }
                }
                if (elem_idx &&
                    resolve_ctor_this_path(obj, path_out, target_ty_out, depth + 1)) {
                    path_out.push_back(*elem_idx);
                    target_ty_out = mcall->getType();
                    return true;
                }
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                return resolve_ctor_this_path(call->getArg(0), path_out, target_ty_out, depth + 1);
            }
            if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                if (resolve_ctor_this_path(call->getArg(0), path_out, target_ty_out, depth + 1)) {
                    path_out.push_back(*idx);
                    target_ty_out = call->getType();
                    return true;
                }
            }
        }
        return false;
    }

    static bool expr_is_rooted_at_this(const Expr* e, unsigned depth = 0) {
        if (!e || depth > 8) return false;
        e = strip_place_casts(e);
        if (!e) return false;
        if (isa<CXXThisExpr>(e)) return true;
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            return expr_is_rooted_at_this(me->getBase(), depth + 1);
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            const Expr* base = unwrap_array_decay(ase->getBase());
            return expr_is_rooted_at_this(base ? base : ase->getBase(), depth + 1);
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref) {
                return expr_is_rooted_at_this(uo->getSubExpr(), depth + 1);
            }
            return false;
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            return expr_is_rooted_at_this(mcall->getImplicitObjectArgument(), depth + 1);
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (ocall->getNumArgs() >= 1) {
                return expr_is_rooted_at_this(ocall->getArg(0), depth + 1);
            }
            return false;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (call->getNumArgs() >= 1 &&
                (is_std_identity_ref_call(call) || extract_std_get_index(call).has_value())) {
                return expr_is_rooted_at_this(call->getArg(0), depth + 1);
            }
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (call->getNumArgs() == 1 &&
                    ((callee->isInStdNamespace() && callee->getIdentifier() &&
                      callee->getName() == "addressof") ||
                     callee->getBuiltinID() == Builtin::BI__builtin_addressof)) {
                    return expr_is_rooted_at_this(call->getArg(0), depth + 1);
                }
            }
        }
        return false;
    }

    CaptureStateTree eval_ctor_expr_capture_tree(
        const Expr* e,
        const CtorEvalEnv& env,
        const CfgState& st,
        llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& visited_ctors,
        unsigned depth) const {
        CaptureStateTree out;
        if (!e || depth > 12) return out;
        e = strip_transparent(e);
        if (!e) return out;

        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
            return eval_ctor_expr_capture_tree(die->getExpr(), env, st, visited_ctors, depth + 1);
        }

        if (const auto* aile = dyn_cast<ArrayInitLoopExpr>(e)) {
            if (const OpaqueValueExpr* common = aile->getCommonExpr()) {
                if (const Expr* src = common->getSourceExpr()) {
                    return eval_ctor_expr_capture_tree(src, env, st, visited_ctors, depth + 1);
                }
            }
            return out;
        }

        if (isa<CXXThisExpr>(e)) {
            return env.this_tree ? *env.this_tree : out;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (env.var_trees) {
                if (const ValueDecl* cvd = canonical_value_decl(dre->getDecl())) {
                    if (const auto it = env.var_trees->find(cvd); it != env.var_trees->end()) {
                        return it->second;
                    }
                }
            }
            return out;
        }

        if (const auto* le = dyn_cast<LambdaExpr>(e)) {
            for (const LambdaCapture& cap : le->captures()) {
                if (le->isInitCapture(&cap) && cap.capturesVariable()) {
                    if (const auto* var = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                        if (const Expr* init = var->getInit()) {
                            const CaptureStateTree t =
                                eval_ctor_expr_capture_tree(init, env, st, visited_ctors,
                                                            depth + 1);
                            if (t.any_ref_lambda() || t.any_local_borrow()) {
                                out.has_root_ref_lambda = true;
                                return out;
                            }
                        }
                    }
                } else if (cap.capturesVariable() && env.var_trees) {
                    if (const ValueDecl* cvd = canonical_value_decl(cap.getCapturedVar())) {
                        if (const auto it = env.var_trees->find(cvd); it != env.var_trees->end()) {
                            if (it->second.any_ref_lambda() || it->second.any_local_borrow()) {
                                out.has_root_ref_lambda = true;
                                return out;
                            }
                        }
                    }
                }
            }
            for (const Expr* init : le->capture_inits()) {
                if (!init) continue;
                const CaptureStateTree t =
                    eval_ctor_expr_capture_tree(init, env, st, visited_ctors, depth + 1);
                if (t.any_ref_lambda() || t.any_local_borrow()) {
                    out.has_root_ref_lambda = true;
                    return out;
                }
            }
            return out;
        }

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            if (cast->getCastKind() == CK_ArrayToPointerDecay) return out;
            return eval_ctor_expr_capture_tree(cast->getSubExpr(), env, st, visited_ctors,
                                               depth + 1);
        }

        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            return eval_ctor_expr_capture_tree(fcast->getSubExpr(), env, st, visited_ctors,
                                               depth + 1);
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                return eval_ctor_expr_capture_tree(
                    *cval ? cond->getTrueExpr() : cond->getFalseExpr(), env, st, visited_ctors,
                    depth + 1);
            }
            out.join_from(eval_ctor_expr_capture_tree(cond->getTrueExpr(), env, st, visited_ctors,
                                                      depth + 1));
            out.join_from(eval_ctor_expr_capture_tree(cond->getFalseExpr(), env, st, visited_ctors,
                                                      depth + 1));
            return out;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma || bo->getOpcode() == BO_Assign) {
                return eval_ctor_expr_capture_tree(bo->getRHS(), env, st, visited_ctors, depth + 1);
            }
            return out;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall) && ocall->getOperator() == OO_Equal) {
                return eval_ctor_expr_capture_tree(ocall->getArg(1), env, st, visited_ctors,
                                                   depth + 1);
            }
            if (ocall->getOperator() == OO_Subscript && ocall->getNumArgs() >= 2 &&
                is_std_array_type(ocall->getArg(0)->getType())) {
                const CaptureStateTree base_tree =
                    eval_ctor_expr_capture_tree(ocall->getArg(0), env, st, visited_ctors,
                                                depth + 1);
                if (const std::optional<unsigned> cidx =
                        extract_const_unsigned_index(ocall->getArg(1))) {
                    return slice_capture_tree(base_tree, CaptureElemPath{*cidx}, ocall->getType());
                }
                if (base_tree.any_ref_lambda() && can_hold_callback_capture(ocall->getType())) {
                    out.has_root_ref_lambda = true;
                }
                return out;
            }
            if (can_hold_callback_capture(ocall->getType())) {
                for (const Expr* arg : ocall->arguments()) {
                    if (eval_ctor_expr_capture_tree(arg, env, st, visited_ctors, depth + 1)
                            .any_ref_lambda()) {
                        out.has_root_ref_lambda = true;
                        break;
                    }
                }
            }
            return out;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj && is_std_array_type(obj->getType())) {
                std::optional<unsigned> elem_idx;
                bool is_elem_access = false;
                if (md->getOverloadedOperator() == OO_Subscript && mcall->getNumArgs() >= 1) {
                    is_elem_access = true;
                    elem_idx = extract_const_unsigned_index(mcall->getArg(0));
                } else if (md->getIdentifier()) {
                    const llvm::StringRef name = md->getName();
                    if (name == "at" && mcall->getNumArgs() >= 1) {
                        is_elem_access = true;
                        elem_idx = extract_const_unsigned_index(mcall->getArg(0));
                    } else if (name == "front" && mcall->getNumArgs() == 0) {
                        is_elem_access = true;
                        elem_idx = 0u;
                    } else if (name == "back" && mcall->getNumArgs() == 0) {
                        is_elem_access = true;
                        if (const std::optional<unsigned> sz =
                                extract_std_array_size(obj->getType());
                            sz && *sz > 0) {
                            elem_idx = *sz - 1u;
                        }
                    }
                }
                if (is_elem_access) {
                    const CaptureStateTree base_tree =
                        eval_ctor_expr_capture_tree(obj, env, st, visited_ctors, depth + 1);
                    if (elem_idx) {
                        return slice_capture_tree(base_tree, CaptureElemPath{*elem_idx},
                                                  mcall->getType());
                    }
                    if (base_tree.any_ref_lambda() &&
                        can_hold_callback_capture(mcall->getType())) {
                        out.has_root_ref_lambda = true;
                    }
                    return out;
                }
            }
            if (can_hold_callback_capture(mcall->getType())) {
                if (obj &&
                    eval_ctor_expr_capture_tree(obj, env, st, visited_ctors, depth + 1)
                        .any_ref_lambda()) {
                    out.has_root_ref_lambda = true;
                    return out;
                }
                for (const Expr* arg : mcall->arguments()) {
                    if (eval_ctor_expr_capture_tree(arg, env, st, visited_ctors, depth + 1)
                            .any_ref_lambda()) {
                        out.has_root_ref_lambda = true;
                        break;
                    }
                }
            }
            return out;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                return eval_ctor_expr_capture_tree(call->getArg(0), env, st, visited_ctors,
                                                   depth + 1);
            }
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier()) {
                    const llvm::StringRef name = callee->getName();
                    if (name == "exchange" && call->getNumArgs() >= 2) {
                        return eval_ctor_expr_capture_tree(call->getArg(0), env, st, visited_ctors,
                                                           depth + 1);
                    }
                    if (name == "make_pair" || name == "make_tuple" || name == "tie" ||
                        name == "forward_as_tuple") {
                        for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                            const CaptureStateTree elem = eval_ctor_expr_capture_tree(
                                call->getArg(i), env, st, visited_ctors, depth + 1);
                            if (!elem.empty()) out.add_shifted(CaptureElemPath{i}, elem);
                        }
                        return out;
                    }
                }
            }
            if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                const CaptureStateTree base_tree = eval_ctor_expr_capture_tree(
                    call->getArg(0), env, st, visited_ctors, depth + 1);
                return slice_capture_tree(base_tree, CaptureElemPath{*idx}, call->getType());
            }
            if (can_hold_callback_capture(call->getType())) {
                for (const Expr* arg : call->arguments()) {
                    if (eval_ctor_expr_capture_tree(arg, env, st, visited_ctors, depth + 1)
                            .any_ref_lambda()) {
                        out.has_root_ref_lambda = true;
                        break;
                    }
                }
            }
            return out;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* parent = cd ? cd->getParent() : nullptr;
            if (ctor->getNumArgs() == 1) {
                const QualType elem0_ty = extract_tuple_type_element_type(ctor->getType(), 0);
                if ((cd && cd->isCopyOrMoveConstructor()) ||
                    (is_tuple_or_pair_type(ctor->getType()) &&
                     is_tuple_or_pair_type(ctor->getArg(0)->getType()) &&
                     !is_tuple_or_pair_type(elem0_ty))) {
                    return eval_ctor_expr_capture_tree(ctor->getArg(0), env, st, visited_ctors,
                                                       depth + 1);
                }
            }
            if (parent && parent->isInStdNamespace() && parent->getIdentifier() &&
                (parent->getName() == "pair" || parent->getName() == "tuple" ||
                 parent->getName() == "tuple_pair")) {
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const CaptureStateTree elem = eval_ctor_expr_capture_tree(
                        ctor->getArg(i), env, st, visited_ctors, depth + 1);
                    if (!elem.empty()) out.add_shifted(CaptureElemPath{i}, elem);
                }
                return out;
            }
            return extract_user_ctor_capture_tree(ctor, &env, st, visited_ctors, depth + 1);
        }

        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            const QualType ty = ile->getType().getNonReferenceType().getCanonicalType();
            if (is_std_array_type(ty) && ile->getNumInits() == 1) {
                if (const auto* inner_ile =
                        dyn_cast_or_null<InitListExpr>(strip_transparent(ile->getInit(0)))) {
                    for (unsigned i = 0; i < inner_ile->getNumInits(); ++i) {
                        const CaptureStateTree elem = eval_ctor_expr_capture_tree(
                            inner_ile->getInit(i), env, st, visited_ctors, depth + 1);
                        if (!elem.empty()) out.add_shifted(CaptureElemPath{i}, elem);
                    }
                    return out;
                }
            }
            if (ty->isArrayType()) {
                for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                    const CaptureStateTree elem = eval_ctor_expr_capture_tree(
                        ile->getInit(i), env, st, visited_ctors, depth + 1);
                    if (!elem.empty()) out.add_shifted(CaptureElemPath{i}, elem);
                }
                return out;
            }
            const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
            if (rd && !is_std_array_type(ty)) {
                if (const std::optional<unsigned> base_offset = record_base_field_offset(rd)) {
                    const unsigned num_bases = rd->getNumBases();
                    for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                        const CaptureStateTree elem = eval_ctor_expr_capture_tree(
                            ile->getInit(i), env, st, visited_ctors, depth + 1);
                        if (elem.empty()) continue;
                        if (i < num_bases) {
                            out.join_from(elem);
                        } else {
                            out.add_shifted(CaptureElemPath{*base_offset + (i - num_bases)}, elem);
                        }
                    }
                    return out;
                }
            }
            for (const Expr* init : ile->inits()) {
                if (eval_ctor_expr_capture_tree(init, env, st, visited_ctors, depth + 1)
                        .any_ref_lambda()) {
                    out.has_root_ref_lambda = true;
                    break;
                }
            }
            return out;
        }

        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(e)) {
            const QualType ty = plie->getType().getNonReferenceType().getCanonicalType();
            const auto inits = plie->getInitExprs();
            if (ty->isArrayType()) {
                for (unsigned i = 0; i < inits.size(); ++i) {
                    const CaptureStateTree elem = eval_ctor_expr_capture_tree(
                        inits[i], env, st, visited_ctors, depth + 1);
                    if (!elem.empty()) out.add_shifted(CaptureElemPath{i}, elem);
                }
                return out;
            }
            const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
            if (rd && !is_std_array_type(ty)) {
                if (const std::optional<unsigned> base_offset = record_base_field_offset(rd)) {
                    const unsigned num_bases = rd->getNumBases();
                    for (unsigned i = 0; i < inits.size(); ++i) {
                        const CaptureStateTree elem = eval_ctor_expr_capture_tree(
                            inits[i], env, st, visited_ctors, depth + 1);
                        if (elem.empty()) continue;
                        if (i < num_bases) {
                            out.join_from(elem);
                        } else {
                            out.add_shifted(CaptureElemPath{*base_offset + (i - num_bases)}, elem);
                        }
                    }
                    return out;
                }
            }
            for (const Expr* init : inits) {
                if (eval_ctor_expr_capture_tree(init, env, st, visited_ctors, depth + 1)
                        .any_ref_lambda()) {
                    out.has_root_ref_lambda = true;
                    break;
                }
            }
            return out;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl())) {
                CaptureStateTree base_tree;
                if (me->isArrow()) {
                    if (isa_and_nonnull<CXXThisExpr>(strip_place_casts(me->getBase()))) {
                        if (env.this_tree) base_tree = *env.this_tree;
                    }
                } else {
                    base_tree = eval_ctor_expr_capture_tree(me->getBase(), env, st, visited_ctors,
                                                            depth + 1);
                }
                if (const std::optional<unsigned> fidx = member_expr_capture_index(me)) {
                    return slice_capture_tree(base_tree, CaptureElemPath{*fidx}, fd->getType());
                }
                if (base_tree.has_root_ref_lambda && can_hold_callback_capture(fd->getType())) {
                    out.has_root_ref_lambda = true;
                }
            }
            return out;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            const Expr* arr_base = unwrap_array_decay(ase->getBase());
            const CaptureStateTree base_tree = eval_ctor_expr_capture_tree(
                arr_base ? arr_base : ase->getBase(), env, st, visited_ctors, depth + 1);
            if (const std::optional<unsigned> cidx = extract_const_unsigned_index(ase->getIdx())) {
                return slice_capture_tree(base_tree, CaptureElemPath{*cidx}, ase->getType());
            }
            if (base_tree.any_ref_lambda() && can_hold_callback_capture(ase->getType())) {
                out.has_root_ref_lambda = true;
            }
            return out;
        }

        return out;
    }

    // Evaluates a statement in a visible constructor body, updating `this_tree` and `var_trees`.
    // Returns true if the statement may exit/jump out of normal sequential flow (return/throw/goto).
    bool eval_ctor_body_stmt(
        const Stmt* s,
        llvm::DenseMap<const ValueDecl*, CaptureStateTree>& var_trees,
        CaptureStateTree& this_tree,
        bool unconditional,
        const CfgState& st,
        llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& visited_ctors,
        unsigned depth) const {
        if (!s || depth > 12) return false;

        if (isa<ReturnStmt>(s) || isa<CXXThrowExpr>(s) || isa<GotoStmt>(s)) {
            return true;
        }

        if (const auto* cs = dyn_cast<CompoundStmt>(s)) {
            bool cur_uncond = unconditional;
            bool any_exit = false;
            for (const Stmt* child : cs->body()) {
                if (eval_ctor_body_stmt(child, var_trees, this_tree, cur_uncond, st,
                                        visited_ctors, depth + 1)) {
                    cur_uncond = false;
                    any_exit = true;
                }
            }
            return any_exit;
        }

        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
            for (const Decl* d : ds->decls()) {
                const auto* vd = dyn_cast_or_null<VarDecl>(d);
                if (!vd) continue;
                const ValueDecl* cvd = canonical_value_decl(vd);
                CtorEvalEnv env{&var_trees, &this_tree};
                CaptureStateTree init_tree =
                    vd->getInit()
                        ? eval_ctor_expr_capture_tree(vd->getInit(), env, st, visited_ctors,
                                                      depth + 1)
                        : CaptureStateTree{};
                if (unconditional) {
                    if (init_tree.empty()) var_trees.erase(cvd);
                    else var_trees[cvd] = std::move(init_tree);
                } else if (!init_tree.empty()) {
                    var_trees[cvd].join_from(init_tree);
                }
            }
            return false;
        }

        if (const auto* ifs = dyn_cast<IfStmt>(s)) {
            bool may_exit = false;
            if (ifs->getInit()) {
                may_exit |= eval_ctor_body_stmt(ifs->getInit(), var_trees, this_tree,
                                                unconditional, st, visited_ctors, depth + 1);
            }
            if (ifs->getConditionVariableDeclStmt()) {
                may_exit |= eval_ctor_body_stmt(ifs->getConditionVariableDeclStmt(), var_trees,
                                                this_tree, unconditional && !may_exit, st,
                                                visited_ctors, depth + 1);
            }
            if (ifs->getThen()) {
                may_exit |= eval_ctor_body_stmt(ifs->getThen(), var_trees, this_tree, false, st,
                                                visited_ctors, depth + 1);
            }
            if (ifs->getElse()) {
                may_exit |= eval_ctor_body_stmt(ifs->getElse(), var_trees, this_tree, false, st,
                                                visited_ctors, depth + 1);
            }
            return may_exit;
        }

        if (const auto* sw = dyn_cast<SwitchStmt>(s)) {
            return eval_ctor_body_stmt(sw->getBody(), var_trees, this_tree, false, st,
                                       visited_ctors, depth + 1);
        }
        if (const auto* ws = dyn_cast<WhileStmt>(s)) {
            return eval_ctor_body_stmt(ws->getBody(), var_trees, this_tree, false, st,
                                       visited_ctors, depth + 1);
        }
        if (const auto* dw = dyn_cast<DoStmt>(s)) {
            return eval_ctor_body_stmt(dw->getBody(), var_trees, this_tree, false, st,
                                       visited_ctors, depth + 1);
        }
        if (const auto* fs = dyn_cast<ForStmt>(s)) {
            bool may_exit = false;
            if (fs->getInit()) {
                may_exit |= eval_ctor_body_stmt(fs->getInit(), var_trees, this_tree,
                                                unconditional, st, visited_ctors, depth + 1);
            }
            may_exit |= eval_ctor_body_stmt(fs->getBody(), var_trees, this_tree, false, st,
                                            visited_ctors, depth + 1);
            return may_exit;
        }
        if (const auto* frs = dyn_cast<CXXForRangeStmt>(s)) {
            return eval_ctor_body_stmt(frs->getBody(), var_trees, this_tree, false, st,
                                       visited_ctors, depth + 1);
        }
        if (const auto* ts = dyn_cast<CXXTryStmt>(s)) {
            bool may_exit = eval_ctor_body_stmt(ts->getTryBlock(), var_trees, this_tree, false, st,
                                                visited_ctors, depth + 1);
            for (unsigned i = 0; i < ts->getNumHandlers(); ++i) {
                may_exit |= eval_ctor_body_stmt(ts->getHandler(i)->getHandlerBlock(), var_trees,
                                                this_tree, false, st, visited_ctors, depth + 1);
            }
            return may_exit;
        }
        if (const auto* as = dyn_cast<AttributedStmt>(s)) {
            return eval_ctor_body_stmt(as->getSubStmt(), var_trees, this_tree, unconditional, st,
                                       visited_ctors, depth + 1);
        }
        if (const auto* ls = dyn_cast<LabelStmt>(s)) {
            return eval_ctor_body_stmt(ls->getSubStmt(), var_trees, this_tree, false, st,
                                       visited_ctors, depth + 1);
        }
        if (const auto* cs = dyn_cast<SwitchCase>(s)) {
            return eval_ctor_body_stmt(cs->getSubStmt(), var_trees, this_tree, false, st,
                                       visited_ctors, depth + 1);
        }

        const auto* e = dyn_cast<Expr>(s);
        if (!e) return false;
        e = strip_transparent(e);
        if (!e) return false;

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                bool may_exit = eval_ctor_body_stmt(bo->getLHS(), var_trees, this_tree,
                                                    unconditional, st, visited_ctors, depth + 1);
                may_exit |= eval_ctor_body_stmt(bo->getRHS(), var_trees, this_tree,
                                                unconditional && !may_exit, st, visited_ctors,
                                                depth + 1);
                return may_exit;
            }
            if (bo->getOpcode() == BO_Assign) {
                CtorEvalEnv env{&var_trees, &this_tree};
                CaptureStateTree rhs_tree = eval_ctor_expr_capture_tree(
                    bo->getRHS(), env, st, visited_ctors, depth + 1);
                CaptureElemPath lhs_path;
                QualType lhs_ty;
                if (resolve_ctor_this_path(bo->getLHS(), lhs_path, lhs_ty)) {
                    if (!can_hold_callback_capture(lhs_ty)) {
                        rhs_tree.has_root_ref_lambda = false;
                        rhs_tree.elem_ref_lambdas.clear();
                    }
                    if (unconditional) this_tree.overwrite_prefix(lhs_path, rhs_tree);
                    else this_tree.add_shifted(lhs_path, rhs_tree);
                } else if (expr_is_rooted_at_this(bo->getLHS())) {
                    if (rhs_tree.any_ref_lambda()) this_tree.has_root_ref_lambda = true;
                } else if (const auto* lhs_dre =
                               dyn_cast_or_null<DeclRefExpr>(strip_place_casts(bo->getLHS()))) {
                    if (const ValueDecl* cvd = canonical_value_decl(lhs_dre->getDecl())) {
                        if (unconditional) {
                            if (rhs_tree.empty()) var_trees.erase(cvd);
                            else var_trees[cvd] = std::move(rhs_tree);
                        } else if (!rhs_tree.empty()) {
                            var_trees[cvd].join_from(rhs_tree);
                        }
                    }
                }
                return false;
            }
            return false;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (ocall->getOperator() == OO_Equal && ocall->getNumArgs() == 2) {
                CtorEvalEnv env{&var_trees, &this_tree};
                CaptureStateTree rhs_tree = eval_ctor_expr_capture_tree(
                    ocall->getArg(1), env, st, visited_ctors, depth + 1);
                CaptureElemPath lhs_path;
                QualType lhs_ty;
                if (resolve_ctor_this_path(ocall->getArg(0), lhs_path, lhs_ty)) {
                    if (!can_hold_callback_capture(lhs_ty)) {
                        rhs_tree.has_root_ref_lambda = false;
                        rhs_tree.elem_ref_lambdas.clear();
                    }
                    if (unconditional) this_tree.overwrite_prefix(lhs_path, rhs_tree);
                    else this_tree.add_shifted(lhs_path, rhs_tree);
                } else if (expr_is_rooted_at_this(ocall->getArg(0))) {
                    if (rhs_tree.any_ref_lambda()) this_tree.has_root_ref_lambda = true;
                } else if (const auto* lhs_dre = dyn_cast_or_null<DeclRefExpr>(
                               strip_place_casts(ocall->getArg(0)))) {
                    if (const ValueDecl* cvd = canonical_value_decl(lhs_dre->getDecl())) {
                        if (unconditional) {
                            if (rhs_tree.empty()) var_trees.erase(cvd);
                            else var_trees[cvd] = std::move(rhs_tree);
                        } else if (!rhs_tree.empty()) {
                            var_trees[cvd].join_from(rhs_tree);
                        }
                    }
                }
                return false;
            }
        }

        auto apply_swap_in_ctor = [&](const Expr* a, const Expr* b) {
            CtorEvalEnv env{&var_trees, &this_tree};
            const CaptureStateTree ta =
                eval_ctor_expr_capture_tree(a, env, st, visited_ctors, depth + 1);
            const CaptureStateTree tb =
                eval_ctor_expr_capture_tree(b, env, st, visited_ctors, depth + 1);
            auto write_target = [&](const Expr* dst, CaptureStateTree incoming) {
                CaptureElemPath path;
                QualType ty;
                if (resolve_ctor_this_path(dst, path, ty)) {
                    if (!can_hold_callback_capture(ty)) {
                        incoming.has_root_ref_lambda = false;
                        incoming.elem_ref_lambdas.clear();
                    }
                    if (unconditional) this_tree.overwrite_prefix(path, incoming);
                    else this_tree.add_shifted(path, incoming);
                } else if (expr_is_rooted_at_this(dst)) {
                    if (incoming.any_ref_lambda()) this_tree.has_root_ref_lambda = true;
                } else if (const auto* dre =
                               dyn_cast_or_null<DeclRefExpr>(strip_place_casts(dst))) {
                    if (const ValueDecl* cvd = canonical_value_decl(dre->getDecl())) {
                        if (unconditional) {
                            if (incoming.empty()) var_trees.erase(cvd);
                            else var_trees[cvd] = std::move(incoming);
                        } else if (!incoming.empty()) {
                            var_trees[cvd].join_from(incoming);
                        }
                    }
                }
            };
            write_target(a, tb);
            write_target(b, ta);
        };

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj && md->getIdentifier() && md->getName() == "swap" &&
                mcall->getNumArgs() == 1) {
                apply_swap_in_ctor(obj, mcall->getArg(0));
                return false;
            }
            CtorEvalEnv env{&var_trees, &this_tree};
            bool any_tainted_arg = false;
            for (const Expr* arg : mcall->arguments()) {
                if (eval_ctor_expr_capture_tree(arg, env, st, visited_ctors, depth + 1)
                        .any_ref_lambda()) {
                    any_tainted_arg = true;
                    break;
                }
            }
            if (any_tainted_arg && obj) {
                CaptureElemPath obj_path;
                QualType obj_ty;
                if (resolve_ctor_this_path(obj, obj_path, obj_ty)) {
                    if (obj_path.empty()) {
                        this_tree.has_root_ref_lambda = true;
                    } else if (can_hold_callback_capture(obj_ty)) {
                        CaptureStateTree tainted;
                        tainted.has_root_ref_lambda = true;
                        this_tree.add_shifted(obj_path, tainted);
                    }
                } else if (expr_is_rooted_at_this(obj)) {
                    this_tree.has_root_ref_lambda = true;
                }
            }
            return false;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->getIdentifier() && callee->getName() == "swap" &&
                    call->getNumArgs() == 2) {
                    apply_swap_in_ctor(call->getArg(0), call->getArg(1));
                    return false;
                }
            }
            CtorEvalEnv env{&var_trees, &this_tree};
            bool any_tainted_arg = false;
            for (const Expr* arg : call->arguments()) {
                if (eval_ctor_expr_capture_tree(arg, env, st, visited_ctors, depth + 1)
                        .any_ref_lambda()) {
                    any_tainted_arg = true;
                    break;
                }
            }
            if (any_tainted_arg) {
                for (const Expr* arg : call->arguments()) {
                    CaptureElemPath arg_path;
                    QualType arg_ty;
                    const Expr* stripped = strip_place_casts(arg);
                    if (const auto* uo = dyn_cast_or_null<UnaryOperator>(stripped);
                        uo && uo->getOpcode() == UO_AddrOf) {
                        stripped = strip_place_casts(uo->getSubExpr());
                    }
                    if (resolve_ctor_this_path(stripped, arg_path, arg_ty)) {
                        if (arg_path.empty()) {
                            this_tree.has_root_ref_lambda = true;
                        } else if (can_hold_callback_capture(arg_ty)) {
                            CaptureStateTree tainted;
                            tainted.has_root_ref_lambda = true;
                            this_tree.add_shifted(arg_path, tainted);
                        }
                    } else if (expr_is_rooted_at_this(arg)) {
                        this_tree.has_root_ref_lambda = true;
                    }
                }
            }
            return false;
        }

        return false;
    }

    CaptureStateTree extract_user_ctor_capture_tree(
        const CXXConstructExpr* ctor,
        const CtorEvalEnv* caller_env,
        const CfgState& st,
        llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& visited_ctors,
        unsigned depth) const {
        CaptureStateTree out;
        if (!ctor) return out;

        llvm::SmallVector<CaptureStateTree, 4> arg_trees;
        arg_trees.reserve(ctor->getNumArgs());
        bool any_arg_ref_lambda = false;
        bool any_arg_local_borrow = false;
        for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
            CaptureStateTree t =
                caller_env ? eval_ctor_expr_capture_tree(ctor->getArg(i), *caller_env, st,
                                                         visited_ctors, depth + 1)
                           : extract_expr_capture_tree(ctor->getArg(i), st, depth + 1);
            if (t.any_ref_lambda()) any_arg_ref_lambda = true;
            if (t.any_local_borrow()) any_arg_local_borrow = true;
            arg_trees.push_back(std::move(t));
        }

        if (!any_arg_ref_lambda && !any_arg_local_borrow) {
            if (!caller_env && expr_borrows_local_storage(ctor, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        const CXXConstructorDecl* cd = ctor->getConstructor();
        const CXXRecordDecl* parent = cd ? cd->getParent() : nullptr;
        const CXXConstructorDecl* cd_def =
            cd ? dyn_cast_or_null<CXXConstructorDecl>(cd->getDefinition()) : nullptr;
        bool is_inherited_fallback = false;
        if (cd && !cd_def && cd->isInheritingConstructor()) {
            if (const CXXConstructorDecl* inherited =
                    cd->getInheritedConstructor().getConstructor()) {
                cd_def = dyn_cast_or_null<CXXConstructorDecl>(inherited->getDefinition());
                if (cd_def) is_inherited_fallback = true;
            }
        }

        const bool can_analyze_def =
            cd_def && parent && !parent->isInStdNamespace() && !cd_def->isDeleted() &&
            depth <= 8 && visited_ctors.insert(cd_def).second;
        if (!can_analyze_def) {
            if (any_arg_ref_lambda) {
                taint_opaque_record_fields(parent, out);
            }
            if (!caller_env && expr_borrows_local_storage(ctor, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        llvm::DenseMap<const ValueDecl*, CaptureStateTree> var_trees;
        const unsigned n_bind = std::min<unsigned>(arg_trees.size(), cd_def->getNumParams());
        for (unsigned i = 0; i < n_bind; ++i) {
            if (const ParmVarDecl* param = cd_def->getParamDecl(i)) {
                if (!arg_trees[i].empty()) {
                    var_trees[canonical_value_decl(param)] = arg_trees[i];
                }
            }
        }

        const bool has_flat_layout = record_base_field_offset(parent).has_value();
        for (const CXXCtorInitializer* init : cd_def->inits()) {
            if (!init) continue;
            const Expr* init_expr = init->getInit();
            if (!init_expr) continue;
            CtorEvalEnv env{&var_trees, &out};
            const CaptureStateTree init_tree =
                eval_ctor_expr_capture_tree(init_expr, env, st, visited_ctors, depth + 1);

            if (init->isDelegatingInitializer()) {
                out = init_tree;
                continue;
            }
            if (init->isBaseInitializer()) {
                if (has_flat_layout) {
                    out.join_from(init_tree);
                } else if (init_tree.any_ref_lambda()) {
                    out.has_root_ref_lambda = true;
                }
                continue;
            }
            if (init->isMemberInitializer()) {
                const FieldDecl* fd = init->getMember();
                if (!fd) continue;
                const std::optional<unsigned> fidx =
                    (is_inherited_fallback && !has_flat_layout) ? std::nullopt
                                                                : field_capture_index(fd);
                if (fidx) {
                    CaptureStateTree field_tree = init_tree;
                    if (!can_hold_callback_capture(fd->getType())) {
                        field_tree.has_root_ref_lambda = false;
                        field_tree.elem_ref_lambdas.clear();
                    }
                    if (!field_tree.empty()) {
                        out.add_shifted(CaptureElemPath{*fidx}, field_tree);
                    }
                } else if (init_tree.any_ref_lambda() &&
                           can_hold_callback_capture(fd->getType())) {
                    out.has_root_ref_lambda = true;
                }
                continue;
            }
            if (init->isIndirectMemberInitializer()) {
                if (init_tree.any_ref_lambda()) {
                    out.has_root_ref_lambda = true;
                }
                continue;
            }
        }

        if (const Stmt* body = cd_def->getBody()) {
            eval_ctor_body_stmt(body, var_trees, out, /*unconditional=*/true, st, visited_ctors,
                                depth + 1);
        }

        visited_ctors.erase(cd_def);
        if (!caller_env && expr_borrows_local_storage(ctor, st)) {
            out.has_root_local_borrow = true;
        }
        return out;
    }

    CaptureStateTree extract_expr_capture_tree(const Expr* e,
                                               const CfgState& st,
                                               unsigned depth = 0) const {
        CaptureStateTree out;
        if (!e || depth > 8) return out;
        e = strip_transparent(e);
        if (!e) return out;

        if (const auto* aile = dyn_cast<ArrayInitLoopExpr>(e)) {
            if (const OpaqueValueExpr* common = aile->getCommonExpr()) {
                if (const Expr* src = common->getSourceExpr()) {
                    return extract_expr_capture_tree(src, st, depth + 1);
                }
            }
            return out;
        }

        if (const auto* le = dyn_cast<LambdaExpr>(e)) {
            if (lambda_captures_ref_or_this(le, st)) {
                out.has_root_ref_lambda = true;
            }
            return out;
        }

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            if (cast->getCastKind() == CK_ArrayToPointerDecay) {
                if (expr_borrows_local_storage(e, st)) {
                    out.has_root_local_borrow = true;
                }
                return out;
            }
            out = extract_expr_capture_tree(cast->getSubExpr(), st, depth + 1);
            if (!is_local_borrow_value_type(e->getType())) {
                out.has_root_local_borrow = false;
            } else if (!out.has_root_local_borrow && expr_borrows_local_storage(e, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(e)) {
            out = extract_expr_capture_tree(fcast->getSubExpr(), st, depth + 1);
            if (!is_local_borrow_value_type(e->getType())) {
                out.has_root_local_borrow = false;
            } else if (!out.has_root_local_borrow && expr_borrows_local_storage(e, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                return extract_expr_capture_tree(
                    *cval ? cond->getTrueExpr() : cond->getFalseExpr(), st, depth + 1);
            }
            out.join_from(extract_expr_capture_tree(cond->getTrueExpr(), st, depth + 1));
            out.join_from(extract_expr_capture_tree(cond->getFalseExpr(), st, depth + 1));
            return out;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                return extract_expr_capture_tree(bo->getRHS(), st, depth + 1);
            }
            if (bo->getOpcode() == BO_Assign) {
                if (resolve_callback_targets(bo->getLHS(), st).is_must_alias()) {
                    return extract_expr_capture_tree(bo->getLHS(), st, depth + 1);
                }
                return extract_expr_capture_tree(bo->getRHS(), st, depth + 1);
            }
            if (expr_borrows_local_storage(e, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall) && ocall->getOperator() == OO_Equal) {
                if (resolve_callback_targets(ocall->getArg(0), st).is_must_alias()) {
                    return extract_expr_capture_tree(ocall->getArg(0), st, depth + 1);
                }
                return extract_expr_capture_tree(ocall->getArg(1), st, depth + 1);
            }
            if (ocall->getOperator() == OO_Subscript && ocall->getNumArgs() >= 2 &&
                is_std_array_type(ocall->getArg(0)->getType())) {
                const CaptureStateTree base_tree =
                    extract_expr_capture_tree(ocall->getArg(0), st, depth + 1);
                if (const std::optional<unsigned> cidx =
                        extract_const_unsigned_index(ocall->getArg(1))) {
                    out = slice_capture_tree(base_tree, CaptureElemPath{*cidx}, ocall->getType());
                } else if (base_tree.any_ref_lambda() &&
                           can_hold_callback_capture(ocall->getType())) {
                    out.has_root_ref_lambda = true;
                }
                if (!out.has_root_local_borrow && expr_borrows_local_storage(ocall, st)) {
                    out.has_root_local_borrow = true;
                }
                return out;
            }
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj && is_std_array_type(obj->getType())) {
                std::optional<unsigned> elem_idx;
                bool is_elem_access = false;
                if (md->getOverloadedOperator() == OO_Subscript && mcall->getNumArgs() >= 1) {
                    is_elem_access = true;
                    elem_idx = extract_const_unsigned_index(mcall->getArg(0));
                } else if (md->getIdentifier()) {
                    const llvm::StringRef name = md->getName();
                    if (name == "at" && mcall->getNumArgs() >= 1) {
                        is_elem_access = true;
                        elem_idx = extract_const_unsigned_index(mcall->getArg(0));
                    } else if (name == "front" && mcall->getNumArgs() == 0) {
                        is_elem_access = true;
                        elem_idx = 0u;
                    } else if (name == "back" && mcall->getNumArgs() == 0) {
                        is_elem_access = true;
                        if (const std::optional<unsigned> sz =
                                extract_std_array_size(obj->getType());
                            sz && *sz > 0) {
                            elem_idx = *sz - 1u;
                        }
                    }
                }
                if (is_elem_access) {
                    const bool is_arrow =
                        isa<MemberExpr>(mcall->getCallee()->IgnoreParens()) &&
                        cast<MemberExpr>(mcall->getCallee()->IgnoreParens())->isArrow();
                    CaptureStateTree base_tree;
                    if (is_arrow) {
                        const QualType obj_ty = extract_deref_element_type(obj->getType());
                        const CallbackSlotTargetSet ptr_targets =
                            resolve_callback_ptr_targets(obj, st);
                        for (const CallbackSlotTarget& slot : ptr_targets.targets) {
                            base_tree.join_from(lookup_slot_capture_tree(slot, st, obj_ty));
                        }
                    } else {
                        base_tree = extract_expr_capture_tree(obj, st, depth + 1);
                    }
                    if (elem_idx) {
                        out = slice_capture_tree(base_tree, CaptureElemPath{*elem_idx},
                                                 mcall->getType());
                    } else if (base_tree.any_ref_lambda() &&
                               can_hold_callback_capture(mcall->getType())) {
                        out.has_root_ref_lambda = true;
                    }
                    if (!out.has_root_local_borrow && expr_borrows_local_storage(mcall, st)) {
                        out.has_root_local_borrow = true;
                    }
                    return out;
                }
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                return extract_expr_capture_tree(call->getArg(0), st, depth + 1);
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                const CallbackSlotTargetSet targets =
                    resolve_callback_ptr_targets(iter_arg, st);
                for (const CallbackSlotTarget& slot : targets.targets) {
                    out.join_from(lookup_slot_capture_tree(slot, st, call->getType()));
                    if (slot.path.empty()) {
                        if (const auto tcit = st.tuple_elem_callback_refs.find(slot.base);
                            tcit != st.tuple_elem_callback_refs.end()) {
                            for (const TupleElementCallbackRef& entry : tcit->second) {
                                const QualType ety =
                                    extract_tuple_type_element_type(call->getType(), entry.index);
                                for (const CallbackSlotTarget& eslot : entry.targets.targets) {
                                    const CaptureStateTree slot_tree =
                                        lookup_slot_capture_tree(eslot, st, ety);
                                    if (!slot_tree.empty()) {
                                        out.add_shifted(CaptureElemPath{entry.index}, slot_tree);
                                    }
                                }
                            }
                        }
                    }
                }
                if (!out.has_root_local_borrow && expr_borrows_local_storage(call, st)) {
                    out.has_root_local_borrow = true;
                }
                return out;
            }
            if (const auto ex_it = st.exchange_captures.find(call);
                ex_it != st.exchange_captures.end()) {
                out.join_from(ex_it->second);
            }
            if (st.exchange_ref_lambdas.count(call)) out.has_root_ref_lambda = true;
            if (st.exchange_local_borrows.count(call)) out.has_root_local_borrow = true;
            if (!out.empty()) return out;

            if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                if (std_get_element_is_reference(call->getArg(0), *idx)) {
                    TupleElementCallbackRefList elem_refs;
                    extract_tuple_elem_callback_refs(call->getArg(0), st, elem_refs);
                    for (const TupleElementCallbackRef& entry : elem_refs) {
                        if (entry.index != *idx) continue;
                        for (const CallbackSlotTarget& slot : entry.targets.targets) {
                            out.join_from(lookup_slot_capture_tree(slot, st, call->getType()));
                        }
                    }
                }
                const CaptureStateTree base_tree =
                    extract_expr_capture_tree(call->getArg(0), st, depth + 1);
                out.join_from(
                    slice_capture_tree(base_tree, CaptureElemPath{*idx}, call->getType()));
                if (!out.has_root_local_borrow && expr_borrows_local_storage(call, st)) {
                    out.has_root_local_borrow = true;
                }
                return out;
            }

            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier()) {
                    const llvm::StringRef name = callee->getName();
                    if (name == "make_pair" || name == "make_tuple" || name == "tie" ||
                        name == "forward_as_tuple") {
                        for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                            const CaptureStateTree elem =
                                extract_expr_capture_tree(call->getArg(i), st, depth + 1);
                            if (!elem.empty()) out.add_shifted(CaptureElemPath{i}, elem);
                        }
                        return out;
                    }
                }
            }
            if (expr_borrows_local_storage(call, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* parent = cd ? cd->getParent() : nullptr;
            if (ctor->getNumArgs() == 1) {
                const QualType elem0_ty = extract_tuple_type_element_type(ctor->getType(), 0);
                if ((cd && cd->isCopyOrMoveConstructor()) ||
                    (is_tuple_or_pair_type(ctor->getType()) &&
                     is_tuple_or_pair_type(ctor->getArg(0)->getType()) &&
                     !is_tuple_or_pair_type(elem0_ty))) {
                    return extract_expr_capture_tree(ctor->getArg(0), st, depth + 1);
                }
            }
            if (parent && parent->isInStdNamespace() && parent->getIdentifier() &&
                (parent->getName() == "pair" || parent->getName() == "tuple" ||
                 parent->getName() == "tuple_pair")) {
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    const CaptureStateTree elem =
                        extract_expr_capture_tree(ctor->getArg(i), st, depth + 1);
                    if (!elem.empty()) out.add_shifted(CaptureElemPath{i}, elem);
                }
                return out;
            }
            llvm::SmallPtrSet<const CXXConstructorDecl*, 4> visited_ctors;
            return extract_user_ctor_capture_tree(ctor, /*caller_env=*/nullptr, st, visited_ctors,
                                                  depth);
        }

        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            const QualType ty = ile->getType().getNonReferenceType().getCanonicalType();
            if (is_std_array_type(ty) && ile->getNumInits() == 1) {
                if (const auto* inner_ile =
                        dyn_cast_or_null<InitListExpr>(strip_transparent(ile->getInit(0)))) {
                    for (unsigned i = 0; i < inner_ile->getNumInits(); ++i) {
                        const CaptureStateTree elem =
                            extract_expr_capture_tree(inner_ile->getInit(i), st, depth + 1);
                        if (!elem.empty()) out.add_shifted(CaptureElemPath{i}, elem);
                    }
                    return out;
                }
            }
            if (ty->isArrayType()) {
                for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                    const CaptureStateTree elem =
                        extract_expr_capture_tree(ile->getInit(i), st, depth + 1);
                    if (!elem.empty()) out.add_shifted(CaptureElemPath{i}, elem);
                }
                return out;
            }
            const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
            if (rd && !is_std_array_type(ty)) {
                if (const std::optional<unsigned> base_offset = record_base_field_offset(rd)) {
                    const unsigned num_bases = rd->getNumBases();
                    for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                        const CaptureStateTree elem =
                            extract_expr_capture_tree(ile->getInit(i), st, depth + 1);
                        if (elem.empty()) continue;
                        if (i < num_bases) {
                            out.join_from(elem);
                        } else {
                            out.add_shifted(CaptureElemPath{*base_offset + (i - num_bases)}, elem);
                        }
                    }
                    return out;
                }
            }
            for (const Expr* init : ile->inits()) {
                if (extract_expr_capture_tree(init, st, depth + 1).any_ref_lambda()) {
                    out.has_root_ref_lambda = true;
                    break;
                }
            }
            if (expr_borrows_local_storage(ile, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(e)) {
            const QualType ty = plie->getType().getNonReferenceType().getCanonicalType();
            const auto inits = plie->getInitExprs();
            if (ty->isArrayType()) {
                for (unsigned i = 0; i < inits.size(); ++i) {
                    const CaptureStateTree elem =
                        extract_expr_capture_tree(inits[i], st, depth + 1);
                    if (!elem.empty()) out.add_shifted(CaptureElemPath{i}, elem);
                }
                return out;
            }
            const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
            if (rd && !is_std_array_type(ty)) {
                if (const std::optional<unsigned> base_offset = record_base_field_offset(rd)) {
                    const unsigned num_bases = rd->getNumBases();
                    for (unsigned i = 0; i < inits.size(); ++i) {
                        const CaptureStateTree elem =
                            extract_expr_capture_tree(inits[i], st, depth + 1);
                        if (elem.empty()) continue;
                        if (i < num_bases) {
                            out.join_from(elem);
                        } else {
                            out.add_shifted(CaptureElemPath{*base_offset + (i - num_bases)}, elem);
                        }
                    }
                    return out;
                }
            }
            for (const Expr* init : inits) {
                if (extract_expr_capture_tree(init, st, depth + 1).any_ref_lambda()) {
                    out.has_root_ref_lambda = true;
                    break;
                }
            }
            return out;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* cvd = canonical_value_decl(dre->getDecl());
            if (cvd) {
                out.join_from(lookup_decl_capture_tree(cvd, st));
                if (const auto tcit = st.tuple_elem_callback_refs.find(cvd);
                    tcit != st.tuple_elem_callback_refs.end()) {
                    for (const TupleElementCallbackRef& entry : tcit->second) {
                        const QualType ety =
                            extract_tuple_type_element_type(dre->getType(), entry.index);
                        for (const CallbackSlotTarget& slot : entry.targets.targets) {
                            const CaptureStateTree slot_tree =
                                lookup_slot_capture_tree(slot, st, ety);
                            if (!slot_tree.empty()) {
                                out.add_shifted(CaptureElemPath{entry.index}, slot_tree);
                            }
                        }
                    }
                }
            }
            const CallbackSlotTargetSet targets = resolve_callback_targets(dre, st);
            for (const CallbackSlotTarget& slot : targets.targets) {
                out.join_from(lookup_slot_capture_tree(slot, st, dre->getType()));
                if (slot.path.empty()) {
                    if (const auto tcit = st.tuple_elem_callback_refs.find(slot.base);
                        tcit != st.tuple_elem_callback_refs.end()) {
                        for (const TupleElementCallbackRef& entry : tcit->second) {
                            const QualType ety =
                                extract_tuple_type_element_type(dre->getType(), entry.index);
                            for (const CallbackSlotTarget& eslot : entry.targets.targets) {
                                const CaptureStateTree slot_tree =
                                    lookup_slot_capture_tree(eslot, st, ety);
                                if (!slot_tree.empty()) {
                                    out.add_shifted(CaptureElemPath{entry.index}, slot_tree);
                                }
                            }
                        }
                    }
                }
            }
            if (!out.has_root_local_borrow && expr_borrows_local_storage(dre, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl())) {
                auto extract_base_tree = [&]() {
                    CaptureStateTree base_tree;
                    if (me->isArrow()) {
                        const QualType base_obj_ty =
                            extract_deref_element_type(me->getBase()->getType());
                        const CallbackSlotTargetSet ptr_targets =
                            resolve_callback_ptr_targets(me->getBase(), st);
                        for (const CallbackSlotTarget& slot : ptr_targets.targets) {
                            base_tree.join_from(lookup_slot_capture_tree(slot, st, base_obj_ty));
                        }
                    } else {
                        base_tree = extract_expr_capture_tree(me->getBase(), st, depth + 1);
                    }
                    return base_tree;
                };
                if (const std::optional<unsigned> fidx = member_expr_capture_index(me)) {
                    if (fd->getType()->isReferenceType()) {
                        TupleElementCallbackRefList elem_refs;
                        extract_tuple_elem_callback_refs_from_base(me->getBase(), me->isArrow(), st,
                                                                   elem_refs);
                        for (const TupleElementCallbackRef& entry : elem_refs) {
                            if (entry.index != *fidx) continue;
                            for (const CallbackSlotTarget& slot : entry.targets.targets) {
                                out.join_from(lookup_slot_capture_tree(slot, st, fd->getType()));
                            }
                        }
                    }
                    const CaptureStateTree base_tree = extract_base_tree();
                    out.join_from(
                        slice_capture_tree(base_tree, CaptureElemPath{*fidx}, fd->getType()));
                } else if (can_hold_callback_capture(fd->getType())) {
                    const CaptureStateTree base_tree = extract_base_tree();
                    if (base_tree.has_root_ref_lambda) {
                        out.has_root_ref_lambda = true;
                    }
                }
            }
            if (!out.has_root_local_borrow && expr_borrows_local_storage(me, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (const Expr* arr_base = unwrap_array_decay(ase->getBase())) {
                const CaptureStateTree base_tree =
                    extract_expr_capture_tree(arr_base, st, depth + 1);
                if (const std::optional<unsigned> cidx =
                        extract_const_unsigned_index(ase->getIdx())) {
                    out = slice_capture_tree(base_tree, CaptureElemPath{*cidx}, ase->getType());
                } else if (base_tree.any_ref_lambda() &&
                           can_hold_callback_capture(ase->getType())) {
                    out.has_root_ref_lambda = true;
                }
            } else {
                const CallbackSlotTargetSet targets =
                    resolve_callback_ptr_targets(ase->getBase(), st);
                for (const CallbackSlotTarget& slot : targets.targets) {
                    out.join_from(lookup_slot_capture_tree(slot, st, ase->getType()));
                }
            }
            if (!out.has_root_local_borrow && expr_borrows_local_storage(ase, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                const CallbackSlotTargetSet targets =
                    resolve_callback_ptr_targets(uo->getSubExpr(), st);
                for (const CallbackSlotTarget& slot : targets.targets) {
                    out.join_from(lookup_slot_capture_tree(slot, st, uo->getType()));
                }
            }
            if (!out.has_root_local_borrow && expr_borrows_local_storage(uo, st)) {
                out.has_root_local_borrow = true;
            }
            return out;
        }

        if (expr_borrows_local_storage(e, st)) {
            out.has_root_local_borrow = true;
        }
        return out;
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
                            const CaptureStateTree init_tree = extract_expr_capture_tree(init, st);
                            if (init_tree.any_ref_lambda() || init_tree.any_local_borrow() ||
                                find_escaping_lambda(init, st).has_value() ||
                                expr_borrows_local_storage(init, st)) {
                                return true;
                            }
                        }
                    }
                }
            } else if (cap.capturesVariable()) {
                if (const ValueDecl* vd = canonical_value_decl(cap.getCapturedVar())) {
                    const CaptureStateTree direct = lookup_decl_capture_tree(vd, st);
                    if (direct.any_ref_lambda() || direct.any_local_borrow()) return true;
                    if (const auto crit = st.callback_refs.find(vd);
                        crit != st.callback_refs.end()) {
                        for (const CallbackSlotTarget& slot : crit->second.targets) {
                            const CaptureStateTree t =
                                lookup_slot_capture_tree(slot, st, vd->getType());
                            if (t.any_ref_lambda() || t.any_local_borrow()) return true;
                        }
                    }
                    if (const auto tcit = st.tuple_elem_callback_refs.find(vd);
                        tcit != st.tuple_elem_callback_refs.end()) {
                        for (const TupleElementCallbackRef& entry : tcit->second) {
                            const QualType ety =
                                extract_tuple_type_element_type(vd->getType(), entry.index);
                            for (const CallbackSlotTarget& slot : entry.targets.targets) {
                                const CaptureStateTree t =
                                    lookup_slot_capture_tree(slot, st, ety);
                                if (t.any_ref_lambda() || t.any_local_borrow()) return true;
                            }
                        }
                    }
                    const auto rit = st.container_refs.find(vd);
                    if (rit != st.container_refs.end()) {
                        for (const ContainerKey& ck : rit->second.keys) {
                            if (const std::optional<CallbackSlotTarget> slot =
                                    container_key_to_callback_slot(ck)) {
                                const CaptureStateTree t =
                                    lookup_slot_capture_tree(*slot, st, vd->getType());
                                if (t.any_ref_lambda() || t.any_local_borrow()) return true;
                            }
                        }
                    }
                    const auto ait = st.alias_refs.find(vd);
                    if (ait != st.alias_refs.end()) {
                        for (const AliasTarget& target : ait->second.targets) {
                            if (const std::optional<CallbackSlotTarget> slot =
                                    alias_target_to_callback_slot(target)) {
                                const CaptureStateTree t =
                                    lookup_slot_capture_tree(*slot, st, vd->getType());
                                if (t.any_ref_lambda() || t.any_local_borrow()) return true;
                            }
                            if (const AliasInfo* info = lookup_alias_target(target, st)) {
                                if (origin_list_has_local_storage(info->origins)) return true;
                            }
                        }
                    }
                }
            }
        }
        for (const Expr* init : le->capture_inits()) {
            if (!init) continue;
            const CaptureStateTree init_tree = extract_expr_capture_tree(init, st);
            if (init_tree.any_ref_lambda() || init_tree.any_local_borrow() ||
                find_escaping_lambda(init, st).has_value() ||
                expr_borrows_local_storage(init, st)) {
                return true;
            }
        }
        return false;
    }

    // Check if an expression directly is or contains an escaping ref/this-capturing lambda
    // (either inline LambdaExpr or a local variable/binding/subobject tracked in `st`).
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

        if (const auto* aile = dyn_cast<ArrayInitLoopExpr>(e)) {
            if (const OpaqueValueExpr* common = aile->getCommonExpr()) {
                if (const Expr* src = common->getSourceExpr()) {
                    return find_escaping_lambda(src, st);
                }
            }
            return std::nullopt;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (extract_expr_capture_tree(dre, st).any_ref_lambda()) {
                return std::make_pair(dre->getLocation(), dre->getSourceRange());
            }
            return std::nullopt;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (extract_expr_capture_tree(me, st).any_ref_lambda()) {
                return std::make_pair(me->getMemberLoc(), me->getSourceRange());
            }
            return std::nullopt;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                if (extract_expr_capture_tree(uo, st).any_ref_lambda()) {
                    return std::make_pair(uo->getOperatorLoc(), uo->getSourceRange());
                }
            }
            return std::nullopt;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (extract_expr_capture_tree(ase, st).any_ref_lambda()) {
                return std::make_pair(ase->getExprLoc(), ase->getSourceRange());
            }
            return std::nullopt;
        }

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            if (cast->getCastKind() == CK_ArrayToPointerDecay) return std::nullopt;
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

        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(e)) {
            for (const Expr* init : plie->getInitExprs()) {
                if (auto found = find_escaping_lambda(init, st)) return found;
            }
            return std::nullopt;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall) && ocall->getOperator() == OO_Equal) {
                if (resolve_callback_targets(ocall->getArg(0), st).is_must_alias()) {
                    return find_escaping_lambda(ocall->getArg(0), st);
                }
                return find_escaping_lambda(ocall->getArg(1), st);
            }
            if (ocall->getOperator() == OO_Subscript && ocall->getNumArgs() >= 2 &&
                is_std_array_type(ocall->getArg(0)->getType())) {
                if (extract_expr_capture_tree(ocall, st).any_ref_lambda()) {
                    return std::make_pair(ocall->getExprLoc(), ocall->getSourceRange());
                }
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                return find_escaping_lambda(call->getArg(0), st);
            }
            if (extract_iter_move_arg(call)) {
                if (extract_expr_capture_tree(call, st).any_ref_lambda()) {
                    return std::make_pair(call->getExprLoc(), call->getSourceRange());
                }
                return std::nullopt;
            }
            if (st.exchange_ref_lambdas.count(call)) {
                return std::make_pair(call->getExprLoc(), call->getSourceRange());
            }
            if (const auto ex_it = st.exchange_captures.find(call);
                ex_it != st.exchange_captures.end() && ex_it->second.any_ref_lambda()) {
                return std::make_pair(call->getExprLoc(), call->getSourceRange());
            }
            if (extract_std_get_index(call).has_value()) {
                if (extract_expr_capture_tree(call, st).any_ref_lambda()) {
                    return std::make_pair(call->getExprLoc(), call->getSourceRange());
                }
                return std::nullopt;
            }
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                const Expr* obj = mcall->getImplicitObjectArgument();
                if (obj && is_std_array_type(obj->getType())) {
                    if (extract_expr_capture_tree(mcall, st).any_ref_lambda()) {
                        return std::make_pair(mcall->getExprLoc(), mcall->getSourceRange());
                    }
                    return std::nullopt;
                }
            }
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier()) {
                    const llvm::StringRef name = callee->getName();
                    if (name == "make_pair" || name == "make_tuple" || name == "tie" ||
                        name == "forward_as_tuple") {
                        for (const Expr* arg : call->arguments()) {
                            if (auto found = find_escaping_lambda(arg, st)) return found;
                        }
                    }
                }
            }
            return std::nullopt;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                return find_escaping_lambda(
                    *cval ? cond->getTrueExpr() : cond->getFalseExpr(), st);
            }
            if (auto found = find_escaping_lambda(cond->getTrueExpr(), st)) return found;
            return find_escaping_lambda(cond->getFalseExpr(), st);
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                return find_escaping_lambda(bo->getRHS(), st);
            }
            if (bo->getOpcode() == BO_Assign) {
                if (resolve_callback_targets(bo->getLHS(), st).is_must_alias()) {
                    return find_escaping_lambda(bo->getLHS(), st);
                }
                return find_escaping_lambda(bo->getRHS(), st);
            }
            return std::nullopt;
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

        if (const auto* bo = dyn_cast<BinaryOperator>(lhs)) {
            if (bo->getOpcode() == BO_Comma) {
                return is_escaping_assignment_target(bo->getRHS());
            }
            if (bo->getOpcode() == BO_Assign) {
                return is_escaping_assignment_target(bo->getLHS());
            }
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(lhs)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                return is_escaping_assignment_target(ocall->getArg(0));
            }
        }

        return false;
    }

    struct MovableTargets {
        llvm::SmallVector<ContainerKey, 2> keys;
        // True iff the expression unambiguously refers to a single storage location (must-alias),
        // so reassignment / resetting methods / SAFECPP_OUT_PARAM can safely restore Valid state.
        bool is_must_alias = false;
        // True iff the expression may also refer to an untracked object (parameter, global,
        // member, nullptr, etc.) on some CFG path or ternary branch.
        bool may_be_unknown = false;
        // True iff the expression is a simple DeclRefExpr to a movable local variable/binding or
        // a local reference aliasing movable local storage (and not an element alias in `st.aliases`).
        bool is_direct_or_ref = false;
    };

    struct AliasVarTargets {
        llvm::SmallVector<AliasTarget, 2> targets;
        bool is_must_alias = false;
        bool is_direct_or_ref = false;
    };

    bool is_trackable_alias_decl(const ValueDecl* d, const CfgState& st) const {
        if (!d || d->isImplicit()) return false;
        const ValueDecl* cvd = canonical_value_decl(d);
        if (const auto* bd = dyn_cast<BindingDecl>(cvd)) {
            const auto* dd = dyn_cast_or_null<DecompositionDecl>(bd->getDecomposedDecl());
            if (!dd || !dd->hasLocalStorage()) return false;
            if (is_reference_to_existing_object(dd)) return false;
            if (st.alias_refs.count(cvd)) return false;
            const QualType qt = bd->getType();
            if (qt.isNull() || qt->isReferenceType()) return false;
            if (st.aliases.count(cvd)) return true;
            if (is_non_owning_view_type(qt) || is_non_owning_element_proxy_type(qt) ||
                is_iterator_like_type(qt)) {
                return true;
            }
            const QualType canon = qt.getCanonicalType();
            if (canon->isPointerType() && !canon->isFunctionPointerType()) return true;
            return false;
        }
        const auto* vd = dyn_cast<VarDecl>(cvd);
        if (!vd || !vd->hasLocalStorage() || isa<DecompositionDecl>(vd)) return false;
        const QualType qt = vd->getType();
        if (qt.isNull() || qt->isReferenceType()) return false;
        if (st.aliases.count(cvd)) return true;
        if (is_non_owning_view_type(qt) || is_non_owning_element_proxy_type(qt) ||
            is_iterator_like_type(qt)) {
            return true;
        }
        const QualType canon = qt.getCanonicalType();
        if (canon->isPointerType() && !canon->isFunctionPointerType()) return true;
        return false;
    }

    void extract_alias_var_targets(const Expr* e,
                                   const CfgState& st,
                                   AliasVarTargetSet& out) const {
        e = strip_place_casts(e);
        if (!e) {
            out.may_be_unknown = true;
            return;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                extract_alias_var_targets(ocall->getArg(0), st, out);
                return;
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                extract_alias_var_targets(call->getArg(0), st, out);
                return;
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                extract_alias_var_ptr_targets(iter_arg, st, out);
                return;
            }
            if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                if (std_get_element_is_reference(call->getArg(0), *idx)) {
                    TupleElementAliasRefList elem_refs;
                    extract_tuple_elem_alias_refs(call->getArg(0), st, elem_refs);
                    bool matched = false;
                    for (const TupleElementAliasRef& entry : elem_refs) {
                        if (entry.index != *idx) continue;
                        if (!entry.targets.targets.empty()) {
                            out.join_from(entry.targets);
                            matched = true;
                        }
                    }
                    if (matched) return;
                    out.may_be_unknown = true;
                    return;
                }
            }
            if (const std::optional<TupleElemAccess> access = extract_tuple_elem_access(call, st)) {
                if (is_trackable_tuple_elem_alias(*access, st)) {
                    for (const ValueDecl* tvd : access->targets.vars) {
                        add_unique_alias_target(out.targets, AliasTarget{tvd, access->index});
                    }
                    if (access->targets.may_be_unknown) {
                        out.may_be_unknown = true;
                    }
                    return;
                }
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
                if (fd && fd->getType()->isReferenceType()) {
                    TupleElementAliasRefList elem_refs;
                    extract_tuple_elem_alias_refs_from_base(me->getBase(), me->isArrow(), st,
                                                            elem_refs);
                    bool matched = false;
                    for (const TupleElementAliasRef& entry : elem_refs) {
                        if (entry.index != *fidx) continue;
                        if (!entry.targets.targets.empty()) {
                            out.join_from(entry.targets);
                            matched = true;
                        }
                    }
                    if (matched) return;
                    out.may_be_unknown = true;
                    return;
                }
            }
            if (const std::optional<TupleElemAccess> access = extract_tuple_elem_access(me, st)) {
                if (is_trackable_tuple_elem_alias(*access, st)) {
                    for (const ValueDecl* tvd : access->targets.vars) {
                        add_unique_alias_target(out.targets, AliasTarget{tvd, access->index});
                    }
                    if (access->targets.may_be_unknown) {
                        out.may_be_unknown = true;
                    }
                    return;
                }
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* cvd = canonical_value_decl(dre->getDecl());
            if (!cvd) {
                out.may_be_unknown = true;
                return;
            }
            if (is_trackable_alias_decl(cvd, st)) {
                add_unique_alias_target(out.targets, AliasTarget{cvd, std::nullopt});
                return;
            }
            if (!st.aliases.count(cvd)) {
                const auto ait = st.alias_refs.find(cvd);
                if (ait != st.alias_refs.end() && !ait->second.targets.empty()) {
                    out.join_from(ait->second);
                    return;
                }
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            extract_alias_var_targets(cond->getTrueExpr(), st, out);
            extract_alias_var_targets(cond->getFalseExpr(), st, out);
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_alias_var_targets(bo->getRHS(), st, out);
                return;
            }
            if (bo->getOpcode() == BO_Assign || bo->getOpcode() == BO_AddAssign ||
                bo->getOpcode() == BO_SubAssign) {
                extract_alias_var_targets(bo->getLHS(), st, out);
                return;
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                extract_alias_var_ptr_targets(uo->getSubExpr(), st, out);
                return;
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            extract_alias_var_ptr_targets(ase->getBase(), st, out);
            return;
        }

        out.may_be_unknown = true;
    }

    void extract_alias_var_ptr_targets(const Expr* e,
                                       const CfgState& st,
                                       AliasVarTargetSet& out) const {
        while (e) {
            e = strip_transparent(e);
            if (!e) {
                out.may_be_unknown = true;
                return;
            }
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
                        out.may_be_unknown = true;
                        return;
                }
            }
            break;
        }
        if (!e) {
            out.may_be_unknown = true;
            return;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            extract_alias_var_ptr_targets(cond->getTrueExpr(), st, out);
            extract_alias_var_ptr_targets(cond->getFalseExpr(), st, out);
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_alias_var_ptr_targets(bo->getRHS(), st, out);
                return;
            }
            if (bo->getOpcode() == BO_Assign) {
                const VarDecl* lhs_vd = extract_direct_local_var(bo->getLHS());
                if (lhs_vd && !lhs_vd->getType()->isReferenceType()) {
                    extract_alias_var_ptr_targets(bo->getLHS(), st, out);
                } else {
                    extract_alias_var_ptr_targets(bo->getRHS(), st, out);
                }
                return;
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_AddrOf) {
                extract_alias_var_targets(uo->getSubExpr(), st, out);
                return;
            }
            if (uo->getOpcode() == UO_Deref) {
                const AliasVarTargets ptr_targets =
                    resolve_alias_var_ptr_targets(uo->getSubExpr(), st);
                if (!ptr_targets.targets.empty()) {
                    if (!ptr_targets.is_must_alias) out.may_be_unknown = true;
                    for (const AliasTarget& at : ptr_targets.targets) {
                        if (at.tuple_index) {
                            out.may_be_unknown = true;
                            continue;
                        }
                        const auto pit = st.alias_ptrs.find(at.var);
                        if (pit != st.alias_ptrs.end() && !pit->second.targets.empty()) {
                            out.join_from(pit->second);
                        } else {
                            out.may_be_unknown = true;
                        }
                    }
                    return;
                }
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const auto expit = st.exchange_alias_ptrs.find(call);
            if (expit != st.exchange_alias_ptrs.end()) {
                out.join_from(expit->second);
                return;
            }
            if (call->getNumArgs() == 1) {
                if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call)) {
                    extract_alias_var_ptr_targets(call->getArg(0), st, out);
                    return;
                }
                if (const FunctionDecl* callee = call->getDirectCallee()) {
                    const bool is_addressof =
                        (callee->isInStdNamespace() && callee->getIdentifier() &&
                         callee->getName() == "addressof") ||
                        callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                    if (is_addressof) {
                        extract_alias_var_targets(call->getArg(0), st, out);
                        return;
                    }
                }
                if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                    TupleElementAliasRefList arefs;
                    extract_tuple_elem_alias_refs(call->getArg(0), st, arefs);
                    bool matched = false;
                    for (const TupleElementAliasRef& entry : arefs) {
                        if (entry.index != *idx) continue;
                        matched = true;
                        if (entry.targets.may_be_unknown) out.may_be_unknown = true;
                        for (const AliasTarget& at : entry.targets.targets) {
                            if (at.tuple_index) {
                                out.may_be_unknown = true;
                                continue;
                            }
                            const auto pit = st.alias_ptrs.find(at.var);
                            if (pit != st.alias_ptrs.end() && !pit->second.targets.empty()) {
                                out.join_from(pit->second);
                            } else {
                                out.may_be_unknown = true;
                            }
                        }
                    }
                    if (matched) return;
                }
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                TupleElementAliasRefList arefs;
                extract_tuple_elem_alias_refs_from_base(me->getBase(), me->isArrow(), st, arefs);
                bool matched = false;
                for (const TupleElementAliasRef& entry : arefs) {
                    if (entry.index != *fidx) continue;
                    matched = true;
                    if (entry.targets.may_be_unknown) out.may_be_unknown = true;
                    for (const AliasTarget& at : entry.targets.targets) {
                        if (at.tuple_index) {
                            out.may_be_unknown = true;
                            continue;
                        }
                        const auto pit = st.alias_ptrs.find(at.var);
                        if (pit != st.alias_ptrs.end() && !pit->second.targets.empty()) {
                            out.join_from(pit->second);
                        } else {
                            out.may_be_unknown = true;
                        }
                    }
                }
                if (matched) return;
            }
            out.may_be_unknown = true;
            return;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* cvd = canonical_value_decl(dre->getDecl());
            if (!cvd) {
                out.may_be_unknown = true;
                return;
            }
            const auto pit = st.alias_ptrs.find(cvd);
            if (pit != st.alias_ptrs.end() && !pit->second.targets.empty()) {
                out.join_from(pit->second);
                return;
            }
            const auto arit = st.alias_refs.find(cvd);
            if (arit != st.alias_refs.end() && !arit->second.targets.empty()) {
                if (arit->second.may_be_unknown) out.may_be_unknown = true;
                for (const AliasTarget& at : arit->second.targets) {
                    if (at.tuple_index) {
                        out.may_be_unknown = true;
                        continue;
                    }
                    const auto tpit = st.alias_ptrs.find(at.var);
                    if (tpit != st.alias_ptrs.end() && !tpit->second.targets.empty()) {
                        out.join_from(tpit->second);
                    } else {
                        out.may_be_unknown = true;
                    }
                }
                return;
            }
            out.may_be_unknown = true;
            return;
        }

        out.may_be_unknown = true;
    }

    AliasVarTargets resolve_alias_var_ptr_targets(const Expr* ptr_expr, const CfgState& st) const {
        AliasVarTargets res;
        ptr_expr = strip_place_casts(ptr_expr);
        if (!ptr_expr) return res;
        const QualType ty = ptr_expr->getType().getNonReferenceType().getCanonicalType();
        if (!ty->isPointerType() || ty->isFunctionPointerType()) return res;

        AliasVarTargetSet set;
        extract_alias_var_ptr_targets(ptr_expr, st, set);
        res.targets = std::move(set.targets);
        if (!res.targets.empty()) {
            res.is_must_alias = (!set.may_be_unknown && res.targets.size() == 1);
        }
        return res;
    }

    AliasVarTargets resolve_alias_var_targets(const Expr* e, const CfgState& st) const {
        AliasVarTargets res;
        e = strip_place_casts(e);
        if (!e) return res;

        AliasVarTargetSet set;
        extract_alias_var_targets(e, st, set);
        res.targets = std::move(set.targets);
        if (!res.targets.empty()) {
            res.is_must_alias = (!set.may_be_unknown && res.targets.size() == 1);
            res.is_direct_or_ref = isa<DeclRefExpr>(e);
        }
        return res;
    }

    MovableTargets resolve_movable_ptr_targets(const Expr* ptr_expr, const CfgState& st) const {
        MovableTargets res;
        ptr_expr = strip_place_casts(ptr_expr);
        if (!ptr_expr) return res;

        const QualType ty = ptr_expr->getType().getNonReferenceType().getCanonicalType();
        if (!ty->isPointerType() || ty->isFunctionPointerType()) return res;

        TrackedKeySet ptr_info;
        extract_container_ptr_keys(ptr_expr, st, ptr_info);
        for (const ContainerKey& ck : ptr_info.keys) {
            if (is_trackable_movable_key(ck)) {
                add_unique_container_key(res.keys, ck);
            }
        }
        if (!res.keys.empty()) {
            res.may_be_unknown = ptr_info.may_be_unknown || (ptr_info.keys.size() > res.keys.size());
            res.is_must_alias = (!res.may_be_unknown && res.keys.size() == 1);
        }
        return res;
    }

    MovableTargets resolve_iter_move_targets(const Expr* ptr_expr, const CfgState& st) const {
        MovableTargets res;
        ptr_expr = unwrap_iter_move_transparent_adapter(ptr_expr);
        if (!ptr_expr) return res;

        if (const auto* cond = dyn_cast<ConditionalOperator>(ptr_expr)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                return resolve_iter_move_targets(
                    *cval ? cond->getTrueExpr() : cond->getFalseExpr(), st);
            }
            const MovableTargets t = resolve_iter_move_targets(cond->getTrueExpr(), st);
            const MovableTargets f = resolve_iter_move_targets(cond->getFalseExpr(), st);
            for (const ContainerKey& k : t.keys) add_unique_container_key(res.keys, k);
            for (const ContainerKey& k : f.keys) add_unique_container_key(res.keys, k);
            res.may_be_unknown =
                t.may_be_unknown || f.may_be_unknown || t.keys.empty() || f.keys.empty();
            res.is_must_alias = (t.is_must_alias && f.is_must_alias && res.keys.size() == 1);
            return res;
        }

        res = resolve_movable_ptr_targets(ptr_expr, st);
        if (!res.keys.empty()) return res;

        if (const Expr* arr_base = extract_fixed_array_first_elem_base(ptr_expr)) {
            ContainerKeyList base_keys;
            extract_container_keys(arr_base, st, base_keys);
            ContainerKeyList elem_keys;
            append_container_step(base_keys, ContainerStep::make_index(0, false), elem_keys);
            for (const ContainerKey& ck : elem_keys) {
                if (is_trackable_movable_key(ck)) {
                    add_unique_container_key(res.keys, ck);
                }
            }
            if (!res.keys.empty()) {
                res.may_be_unknown = expr_container_may_be_unknown(arr_base, st) ||
                                     (elem_keys.size() > res.keys.size());
                res.is_must_alias = (!res.may_be_unknown && res.keys.size() == 1);
            }
            return res;
        }

        return res;
    }

    MovableTargets resolve_movable_targets(const Expr* e, const CfgState& st) const {
        MovableTargets res;
        e = strip_place_casts(e);
        if (!e) return res;

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const ValueDecl* cvd = canonical_value_decl(dre->getDecl());
            if (!cvd) return res;
            if (is_trackable_movable_decl(cvd)) {
                res.keys.push_back(ContainerKey{cvd, {}});
                res.is_must_alias = true;
                res.is_direct_or_ref = true;
                return res;
            }
            const bool is_ref_decl =
                (isa<VarDecl>(cvd) && cvd->getType()->isReferenceType()) ||
                isa<BindingDecl>(cvd);
            if (is_ref_decl && !st.aliases.count(cvd)) {
                const auto rit = st.container_refs.find(cvd);
                if (rit != st.container_refs.end() && !rit->second.keys.empty()) {
                    for (const ContainerKey& ck : rit->second.keys) {
                        if (is_trackable_movable_key(ck)) {
                            add_unique_container_key(res.keys, ck);
                        }
                    }
                    if (!res.keys.empty()) {
                        res.is_direct_or_ref = true;
                        res.may_be_unknown =
                            rit->second.may_be_unknown ||
                            (rit->second.keys.size() > res.keys.size());
                        res.is_must_alias = (!res.may_be_unknown && res.keys.size() == 1);
                    }
                }
            }
            return res;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (isa_and_nonnull<FieldDecl>(me->getMemberDecl())) {
                ContainerKeyList keys;
                extract_container_keys(me, st, keys);
                for (const ContainerKey& ck : keys) {
                    if (is_trackable_movable_key(ck)) {
                        add_unique_container_key(res.keys, ck);
                    }
                }
                if (!res.keys.empty()) {
                    res.may_be_unknown =
                        expr_container_may_be_unknown(me, st) || (keys.size() > res.keys.size());
                    res.is_must_alias = (!res.may_be_unknown && res.keys.size() == 1);
                }
            }
            return res;
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            if (const std::optional<bool> cval = try_eval_const_bool(cond->getCond())) {
                return resolve_movable_targets(*cval ? cond->getTrueExpr() : cond->getFalseExpr(),
                                               st);
            }
            const MovableTargets t = resolve_movable_targets(cond->getTrueExpr(), st);
            const MovableTargets f = resolve_movable_targets(cond->getFalseExpr(), st);
            for (const ContainerKey& k : t.keys) add_unique_container_key(res.keys, k);
            for (const ContainerKey& k : f.keys) add_unique_container_key(res.keys, k);
            res.may_be_unknown =
                t.may_be_unknown || f.may_be_unknown || t.keys.empty() || f.keys.empty();
            res.is_must_alias = (t.is_must_alias && f.is_must_alias && res.keys.size() == 1);
            return res;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                MovableTargets rhs = resolve_movable_targets(bo->getRHS(), st);
                rhs.is_direct_or_ref = false;
                return rhs;
            }
            if (bo->getOpcode() == BO_Assign) {
                MovableTargets lhs = resolve_movable_targets(bo->getLHS(), st);
                lhs.is_direct_or_ref = false;
                return lhs;
            }
            return res;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                return resolve_iter_move_targets(iter_arg, st);
            }
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            if (is_lvalue_returning_assignment_op(ocall)) {
                MovableTargets lhs = resolve_movable_targets(ocall->getArg(0), st);
                lhs.is_direct_or_ref = false;
                return lhs;
            }
            if (ocall->getOperator() == OO_Subscript && ocall->getNumArgs() >= 2) {
                ContainerKeyList keys;
                extract_container_keys(ocall, st, keys);
                for (const ContainerKey& ck : keys) {
                    if (is_trackable_movable_key(ck)) {
                        add_unique_container_key(res.keys, ck);
                    }
                }
                if (!res.keys.empty()) {
                    res.may_be_unknown = expr_container_may_be_unknown(ocall->getArg(0), st) ||
                                         (keys.size() > res.keys.size());
                    res.is_must_alias = (!res.may_be_unknown && res.keys.size() == 1);
                }
            }
            return res;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && obj && md->getIdentifier()) {
                const llvm::StringRef name = md->getName();
                if ((name == "at" && mcall->getNumArgs() >= 1) ||
                    (name == "front" && mcall->getNumArgs() == 0)) {
                    ContainerKeyList keys;
                    extract_container_keys(mcall, st, keys);
                    for (const ContainerKey& ck : keys) {
                        if (is_trackable_movable_key(ck)) {
                            add_unique_container_key(res.keys, ck);
                        }
                    }
                    if (!res.keys.empty()) {
                        res.may_be_unknown = expr_container_may_be_unknown(obj, st) ||
                                             (keys.size() > res.keys.size());
                        res.is_must_alias = (!res.may_be_unknown && res.keys.size() == 1);
                    }
                }
            }
            return res;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                MovableTargets inner = resolve_movable_targets(call->getArg(0), st);
                inner.is_direct_or_ref = false;
                return inner;
            }
            if (extract_std_get_index(call).has_value()) {
                ContainerKeyList keys;
                extract_container_keys(call, st, keys);
                for (const ContainerKey& ck : keys) {
                    if (is_trackable_movable_key(ck)) {
                        add_unique_container_key(res.keys, ck);
                    }
                }
                if (!res.keys.empty()) {
                    res.may_be_unknown = expr_container_may_be_unknown(call, st) ||
                                         expr_container_may_be_unknown(call->getArg(0), st) ||
                                         (keys.size() > res.keys.size());
                    res.is_must_alias = (!res.may_be_unknown && res.keys.size() == 1);
                }
            }
            return res;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                return resolve_movable_ptr_targets(uo->getSubExpr(), st);
            }
            return res;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (const Expr* arr_base = unwrap_array_decay(ase->getBase())) {
                ContainerKeyList keys;
                extract_container_keys(ase, st, keys);
                for (const ContainerKey& ck : keys) {
                    if (is_trackable_movable_key(ck)) {
                        add_unique_container_key(res.keys, ck);
                    }
                }
                if (!res.keys.empty()) {
                    res.may_be_unknown = expr_container_may_be_unknown(arr_base, st) ||
                                         (keys.size() > res.keys.size());
                    res.is_must_alias = (!res.may_be_unknown && res.keys.size() == 1);
                }
                return res;
            }
            return resolve_movable_ptr_targets(ase->getBase(), st);
        }

        return res;
    }

    MoveState compute_incoming_move_state(const MovableTargets& src, const CfgState& st) const {
        if (src.keys.empty()) {
            // Untracked source (parameter, global, member field, temporary, external pointer):
            // conservatively treat as Valid.
            return MoveState::Valid;
        }
        MoveState incoming = MoveState::Unknown;
        for (const ContainerKey& k : src.keys) {
            MoveState s = st.lookup_move_key(k);
            if (s == MoveState::Unknown) s = MoveState::Valid;
            incoming = join_move(incoming, s);
        }
        if (src.may_be_unknown) {
            incoming = join_move(incoming, MoveState::Valid);
        }
        return incoming == MoveState::Unknown ? MoveState::Valid : incoming;
    }

    void transfer_swap_move_states(const MovableTargets& lhs,
                                   const MovableTargets& rhs,
                                   CfgState& st) const {
        if (lhs.keys.empty() && rhs.keys.empty()) return;

        const MoveState lhs_in = compute_incoming_move_state(lhs, st);
        const MoveState rhs_in = compute_incoming_move_state(rhs, st);

        if (lhs.is_must_alias && lhs.keys.size() == 1 &&
            rhs.is_must_alias && rhs.keys.size() == 1) {
            const ContainerKey& a = lhs.keys[0];
            const ContainerKey& b = rhs.keys[0];
            if (a == b) return;
            llvm::SmallVector<std::pair<llvm::SmallVector<ContainerStep, 4>, MoveState>, 4> a_desc;
            llvm::SmallVector<std::pair<llvm::SmallVector<ContainerStep, 4>, MoveState>, 4> b_desc;
            if (!a.is_prefix_of(b) && !b.is_prefix_of(a)) {
                for (const auto& entry : st.subobject_move_states) {
                    if (entry.first.steps.size() > a.steps.size() && a.is_prefix_of(entry.first)) {
                        llvm::SmallVector<ContainerStep, 4> suffix(
                            entry.first.steps.begin() + a.steps.size(), entry.first.steps.end());
                        a_desc.emplace_back(std::move(suffix), entry.second);
                    } else if (entry.first.steps.size() > b.steps.size() &&
                               b.is_prefix_of(entry.first)) {
                        llvm::SmallVector<ContainerStep, 4> suffix(
                            entry.first.steps.begin() + b.steps.size(), entry.first.steps.end());
                        b_desc.emplace_back(std::move(suffix), entry.second);
                    }
                }
            }
            st.set_move_key(a, rhs_in);
            st.set_move_key(b, lhs_in);
            for (const auto& entry : b_desc) {
                if (a.steps.size() + entry.first.size() <= kMaxContainerPathDepth) {
                    ContainerKey relocated = a;
                    relocated.steps.append(entry.first.begin(), entry.first.end());
                    st.set_move_key(relocated, entry.second);
                }
            }
            for (const auto& entry : a_desc) {
                if (b.steps.size() + entry.first.size() <= kMaxContainerPathDepth) {
                    ContainerKey relocated = b;
                    relocated.steps.append(entry.first.begin(), entry.first.end());
                    st.set_move_key(relocated, entry.second);
                }
            }
            return;
        }

        struct PendingMoveUpdate {
            ContainerKey key;
            MoveState state = MoveState::Unknown;
            bool is_strong = false;
        };
        llvm::SmallVector<PendingMoveUpdate, 4> updates;
        auto record_update = [&](const ContainerKey& k, MoveState next, bool strong) {
            for (PendingMoveUpdate& u : updates) {
                if (u.key == k) {
                    u.state = join_move(u.state, next);
                    u.is_strong = false;
                    return;
                }
            }
            updates.push_back(PendingMoveUpdate{k, next, strong});
        };
        for (const ContainerKey& k : lhs.keys) {
            if (lhs.is_must_alias) {
                record_update(k, rhs_in, true);
            } else {
                MoveState old_s = st.lookup_move_key(k);
                if (old_s == MoveState::Unknown) old_s = MoveState::Valid;
                record_update(k, join_move(old_s, rhs_in), false);
            }
        }
        for (const ContainerKey& k : rhs.keys) {
            if (rhs.is_must_alias) {
                record_update(k, lhs_in, true);
            } else {
                MoveState old_s = st.lookup_move_key(k);
                if (old_s == MoveState::Unknown) old_s = MoveState::Valid;
                record_update(k, join_move(old_s, lhs_in), false);
            }
        }
        for (const PendingMoveUpdate& u : updates) {
            if (u.is_strong) {
                st.set_move_key(u.key, u.state);
            } else {
                st.join_move_key(u.key, u.state);
            }
        }
    }

    struct SwapAliasSlot {
        AliasVarTargets alias_targets;

        bool has_targets() const { return !alias_targets.targets.empty(); }

        bool is_must_alias() const {
            return alias_targets.is_must_alias && alias_targets.targets.size() == 1;
        }

        bool is_same_must_target(const SwapAliasSlot& other) const {
            return is_must_alias() && other.is_must_alias() &&
                   alias_targets.targets[0] == other.alias_targets.targets[0];
        }
    };

    SwapAliasSlot resolve_swap_alias_slot(const Expr* e,
                                          const CfgState& st,
                                          bool is_arrow = false) const {
        SwapAliasSlot slot;
        slot.alias_targets = is_arrow ? resolve_alias_var_ptr_targets(e, st)
                                      : resolve_alias_var_targets(e, st);
        return slot;
    }

    void transfer_swap_alias_slots(const SwapAliasSlot& lhs,
                                   const SwapAliasSlot& rhs,
                                   CfgState& st) const {
        if (!lhs.has_targets() && !rhs.has_targets()) return;
        if (lhs.is_same_must_target(rhs)) return;

        auto collect_slot = [&](const SwapAliasSlot& slot) -> std::optional<AliasInfo> {
            AliasInfo combined;
            bool has_any = false;
            for (const AliasTarget& target : slot.alias_targets.targets) {
                if (const AliasInfo* info = lookup_alias_target(target, st)) {
                    if (!has_any) {
                        combined = *info;
                        has_any = true;
                    } else {
                        combined.join_from(*info);
                    }
                }
            }
            if (!has_any) return std::nullopt;
            return combined;
        };

        auto apply_slot = [&](const SwapAliasSlot& dst, const std::optional<AliasInfo>& incoming) {
            if (dst.alias_targets.targets.empty()) return;
            if (dst.alias_targets.is_must_alias && dst.alias_targets.targets.size() == 1) {
                const AliasTarget& target = dst.alias_targets.targets[0];
                if (!target.tuple_index) {
                    if (incoming) {
                        st.aliases[target.var] = *incoming;
                    } else {
                        st.aliases.erase(target.var);
                    }
                } else {
                    const unsigned idx = *target.tuple_index;
                    auto tit = st.tuple_elem_aliases.find(target.var);
                    if (tit != st.tuple_elem_aliases.end()) {
                        auto& elems = tit->second;
                        elems.erase(std::remove_if(elems.begin(), elems.end(),
                                                   [idx](const TupleElementAlias& e) {
                                                       return e.index == idx;
                                                   }),
                                    elems.end());
                        if (incoming) {
                            add_tuple_elem_alias(elems, idx, *incoming);
                        }
                        if (elems.empty()) {
                            st.tuple_elem_aliases.erase(tit);
                        }
                    } else if (incoming) {
                        TupleElementAliasList elems;
                        add_tuple_elem_alias(elems, idx, *incoming);
                        st.tuple_elem_aliases[target.var] = std::move(elems);
                    }
                }
                return;
            }
            if (!incoming) return;
            for (const AliasTarget& target : dst.alias_targets.targets) {
                if (!target.tuple_index) {
                    auto it = st.aliases.find(target.var);
                    if (it == st.aliases.end()) {
                        st.aliases[target.var] = *incoming;
                    } else {
                        it->second.join_from(*incoming);
                    }
                } else {
                    add_tuple_elem_alias(st.tuple_elem_aliases[target.var], *target.tuple_index,
                                         *incoming);
                }
            }
        };

        const std::optional<AliasInfo> lhs_in = collect_slot(lhs);
        const std::optional<AliasInfo> rhs_in = collect_slot(rhs);

        if (rhs.is_must_alias() && !lhs.is_must_alias()) {
            apply_slot(rhs, lhs_in);
            apply_slot(lhs, rhs_in);
        } else {
            apply_slot(lhs, rhs_in);
            apply_slot(rhs, lhs_in);
        }
    }

    void transfer_swap_tuple_elem_aliases(const TupleVarTargets& lhs,
                                          const TupleVarTargets& rhs,
                                          CfgState& st) const {
        if (lhs.vars.empty() && rhs.vars.empty()) return;

        if (lhs.is_must_alias && lhs.vars.size() == 1 &&
            rhs.is_must_alias && rhs.vars.size() == 1 &&
            lhs.vars[0] == rhs.vars[0]) {
            return;
        }

        // First swap referents for any reference-valued tuple elements (e.g. `r1.swap(r2)`
        // where `r1 = std::tie(it1); r2 = std::tie(it2);` swaps `it1` and `it2`, without
        // rebinding the references inside `r1` or `r2`).
        auto collect_alias_refs = [&](const TupleVarTargets& targets) -> TupleElementAliasRefList {
            TupleElementAliasRefList combined;
            for (const ValueDecl* v : targets.vars) {
                const auto it = st.tuple_elem_alias_refs.find(v);
                if (it == st.tuple_elem_alias_refs.end()) continue;
                for (const TupleElementAliasRef& entry : it->second) {
                    AliasVarTargetSet ts = entry.targets;
                    if (targets.may_be_unknown) ts.may_be_unknown = true;
                    add_tuple_elem_alias_ref(combined, entry.index, ts);
                }
            }
            return combined;
        };

        const TupleElementAliasRefList lhs_refs = collect_alias_refs(lhs);
        const TupleElementAliasRefList rhs_refs = collect_alias_refs(rhs);
        llvm::SmallVector<unsigned, 4> ref_indices;
        auto add_ref_idx = [&](unsigned idx) {
            if (!llvm::is_contained(ref_indices, idx)) ref_indices.push_back(idx);
        };
        for (const TupleElementAliasRef& e : lhs_refs) add_ref_idx(e.index);
        for (const TupleElementAliasRef& e : rhs_refs) add_ref_idx(e.index);

        for (unsigned idx : ref_indices) {
            auto build_slot = [&](const TupleVarTargets& tv,
                                  const TupleElementAliasRefList& refs) -> SwapAliasSlot {
                SwapAliasSlot slot;
                for (const TupleElementAliasRef& e : refs) {
                    if (e.index == idx) {
                        slot.alias_targets.targets = e.targets.targets;
                        slot.alias_targets.is_must_alias =
                            tv.is_must_alias && !e.targets.may_be_unknown &&
                            e.targets.targets.size() == 1;
                        return slot;
                    }
                }
                for (const ValueDecl* v : tv.vars) {
                    add_unique_alias_target(slot.alias_targets.targets, AliasTarget{v, idx});
                }
                slot.alias_targets.is_must_alias =
                    tv.is_must_alias && slot.alias_targets.targets.size() == 1;
                return slot;
            };
            const SwapAliasSlot s0 = build_slot(lhs, lhs_refs);
            const SwapAliasSlot s1 = build_slot(rhs, rhs_refs);
            transfer_swap_alias_slots(s0, s1, st);

            auto build_ptr_slot = [&](const SwapAliasSlot& aslot) -> SwapPtrSlot {
                SwapPtrSlot pslot;
                bool has_unknown = !aslot.is_must_alias();
                for (const AliasTarget& at : aslot.alias_targets.targets) {
                    if (at.tuple_index || !at.var) {
                        has_unknown = true;
                        continue;
                    }
                    const QualType aty = at.var->getType().getNonReferenceType().getCanonicalType();
                    if (!aty.isNull() && aty->isPointerType() && !aty->isFunctionPointerType()) {
                        if (!llvm::is_contained(pslot.vars, at.var)) pslot.vars.push_back(at.var);
                    } else {
                        has_unknown = true;
                    }
                }
                pslot.is_must_alias = (!has_unknown && pslot.vars.size() == 1);
                if (has_unknown) {
                    pslot.ptr_keys.may_be_unknown = true;
                    pslot.alias_ptrs.may_be_unknown = true;
                }
                for (const ValueDecl* cvd : pslot.vars) {
                    const auto pit = st.ptr_aliases.find(cvd);
                    if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                        pslot.ptr_keys.join_from(pit->second);
                    } else {
                        pslot.ptr_keys.may_be_unknown = true;
                    }
                    const auto ait = st.alias_ptrs.find(cvd);
                    if (ait != st.alias_ptrs.end() && !ait->second.targets.empty()) {
                        pslot.alias_ptrs.join_from(ait->second);
                    } else {
                        pslot.alias_ptrs.may_be_unknown = true;
                    }
                }
                return pslot;
            };
            const SwapPtrSlot p0 = build_ptr_slot(s0);
            const SwapPtrSlot p1 = build_ptr_slot(s1);
            if (p0.has_vars() || p1.has_vars()) {
                transfer_swap_ptr_slots(p0, p1, st);
            }
        }

        auto collect_tuple = [&](const TupleVarTargets& targets) -> TupleElementAliasList {
            TupleElementAliasList combined;
            for (const ValueDecl* v : targets.vars) {
                const auto it = st.tuple_elem_aliases.find(v);
                if (it == st.tuple_elem_aliases.end()) continue;
                for (const TupleElementAlias& elem : it->second) {
                    if (llvm::is_contained(ref_indices, elem.index)) continue;
                    add_tuple_elem_alias(combined, elem.index, elem.info);
                }
            }
            return combined;
        };

        auto apply_tuple = [&](const TupleVarTargets& dst,
                               const TupleElementAliasList& incoming) {
            if (dst.is_must_alias && dst.vars.size() == 1) {
                if (ref_indices.empty()) {
                    if (!incoming.empty()) {
                        st.tuple_elem_aliases[dst.vars[0]] = incoming;
                    } else {
                        st.tuple_elem_aliases.erase(dst.vars[0]);
                    }
                } else {
                    auto& elems = st.tuple_elem_aliases[dst.vars[0]];
                    elems.erase(std::remove_if(elems.begin(), elems.end(),
                                               [&](const TupleElementAlias& e) {
                                                   return !llvm::is_contained(ref_indices, e.index);
                                               }),
                                elems.end());
                    for (const TupleElementAlias& entry : incoming) {
                        add_tuple_elem_alias(elems, entry.index, entry.info);
                    }
                    if (elems.empty()) st.tuple_elem_aliases.erase(dst.vars[0]);
                }
            } else if (!incoming.empty()) {
                for (const ValueDecl* v : dst.vars) {
                    auto& elems = st.tuple_elem_aliases[v];
                    for (const TupleElementAlias& entry : incoming) {
                        add_tuple_elem_alias(elems, entry.index, entry.info);
                    }
                }
            }
        };

        const TupleElementAliasList lhs_in = collect_tuple(lhs);
        const TupleElementAliasList rhs_in = collect_tuple(rhs);
        if (lhs_in.empty() && rhs_in.empty()) return;

        if (rhs.is_must_alias && !lhs.is_must_alias) {
            apply_tuple(rhs, lhs_in);
            apply_tuple(lhs, rhs_in);
        } else {
            apply_tuple(lhs, rhs_in);
            apply_tuple(rhs, lhs_in);
        }
    }

    void extract_moved_container_target_keys(const Expr* inner,
                                             const CfgState& st,
                                             ContainerKeyList& out) const {
        while (inner) {
            inner = strip_place_casts(inner);
            if (!inner) return;
            if (const auto* bo = dyn_cast<BinaryOperator>(inner)) {
                if (bo->getOpcode() == BO_Comma) {
                    inner = bo->getRHS();
                    continue;
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(inner)) {
                if (is_std_identity_ref_call(call)) {
                    inner = call->getArg(0);
                    continue;
                }
            }
            if (const Expr* cast_sub = unwrap_glvalue_ref_cast(inner)) {
                inner = cast_sub;
                continue;
            }
            break;
        }
        if (!inner) return;
        if (const auto* cond = dyn_cast<AbstractConditionalOperator>(inner)) {
            if (const auto* co = dyn_cast<ConditionalOperator>(cond)) {
                if (const std::optional<bool> cval = try_eval_const_bool(co->getCond())) {
                    extract_moved_container_target_keys(
                        *cval ? co->getTrueExpr() : co->getFalseExpr(), st, out);
                    return;
                }
            }
            extract_moved_container_target_keys(cond->getTrueExpr(), st, out);
            extract_moved_container_target_keys(cond->getFalseExpr(), st, out);
            return;
        }
        const QualType inner_ty = inner->getType().getNonReferenceType().getCanonicalType();
        if (!inner_ty->isRecordType() || is_non_owning_view_type(inner_ty) ||
            is_non_owning_element_proxy_type(inner_ty) || is_iterator_like_type(inner_ty)) {
            return;
        }
        extract_container_keys(inner, st, out);
    }

    // If `arg` is an rvalue-producing move/forward/cast expression (including through comma or
    // conditional expressions) where the moved object is a container-like record object, populate
    // `out` with its possible ContainerKey(s) so derived aliases are invalidated when consumed.
    void extract_std_moved_container_keys(const Expr* arg,
                                          const CfgState& st,
                                          ContainerKeyList& out) const {
        arg = strip_place_casts(arg);
        while (const auto* bo = dyn_cast_or_null<BinaryOperator>(arg)) {
            if (bo->getOpcode() != BO_Comma) break;
            arg = strip_place_casts(bo->getRHS());
        }
        if (!arg) return;
        if (const auto* cond = dyn_cast<AbstractConditionalOperator>(arg)) {
            if (const auto* co = dyn_cast<ConditionalOperator>(cond)) {
                if (const std::optional<bool> cval = try_eval_const_bool(co->getCond())) {
                    extract_std_moved_container_keys(
                        *cval ? co->getTrueExpr() : co->getFalseExpr(), st, out);
                    return;
                }
            }
            extract_std_moved_container_keys(cond->getTrueExpr(), st, out);
            extract_std_moved_container_keys(cond->getFalseExpr(), st, out);
            return;
        }
        if (const Expr* inner = unwrap_consuming_move_expr(arg)) {
            extract_moved_container_target_keys(inner, st, out);
        } else if (const auto* call = dyn_cast<CallExpr>(arg)) {
            if (const Expr* iter_arg = extract_rvalue_iter_move_arg(call)) {
                extract_iter_move_container_keys(iter_arg, call->getType(), st, out);
            }
        }
    }

    struct ConsumedMoveUpdate {
        ContainerKey key;
        MoveState state = MoveState::Unknown;
        bool is_strong = false;
    };
    using ConsumedMoveUpdateList = llvm::SmallVector<ConsumedMoveUpdate, 4>;

    static const ConsumedMoveUpdate* find_consumed_move_update(const ConsumedMoveUpdateList& list,
                                                               const ContainerKey& key) {
        for (const ConsumedMoveUpdate& entry : list) {
            if (entry.key == key) return &entry;
        }
        return nullptr;
    }

    static void record_consumed_move_update(ConsumedMoveUpdateList& out,
                                            const ContainerKey& key,
                                            MoveState state,
                                            bool is_strong) {
        for (ConsumedMoveUpdate& entry : out) {
            if (entry.key == key) {
                entry.state = join_move(entry.state, state);
                entry.is_strong = entry.is_strong && is_strong;
                return;
            }
        }
        out.push_back(ConsumedMoveUpdate{key, state, is_strong});
    }

    void collect_consumed_move_target_states(const Expr* inner,
                                             const CfgState& st,
                                             ConsumedMoveUpdateList& out) const {
        while (inner) {
            inner = strip_place_casts(inner);
            if (!inner) return;
            if (const auto* bo = dyn_cast<BinaryOperator>(inner)) {
                if (bo->getOpcode() == BO_Comma) {
                    inner = bo->getRHS();
                    continue;
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(inner)) {
                if (is_std_identity_ref_call(call)) {
                    inner = call->getArg(0);
                    continue;
                }
            }
            if (const Expr* cast_sub = unwrap_glvalue_ref_cast(inner)) {
                inner = cast_sub;
                continue;
            }
            break;
        }
        if (!inner) return;
        if (const auto* cond = dyn_cast<AbstractConditionalOperator>(inner)) {
            if (const auto* co = dyn_cast<ConditionalOperator>(cond)) {
                if (const std::optional<bool> cval = try_eval_const_bool(co->getCond())) {
                    collect_consumed_move_target_states(
                        *cval ? co->getTrueExpr() : co->getFalseExpr(), st, out);
                    return;
                }
            }
            ConsumedMoveUpdateList t_updates;
            ConsumedMoveUpdateList f_updates;
            collect_consumed_move_target_states(cond->getTrueExpr(), st, t_updates);
            collect_consumed_move_target_states(cond->getFalseExpr(), st, f_updates);
            auto merge_key = [&](const ContainerKey& k) {
                MoveState base_s = st.lookup_move_key(k);
                if (base_s == MoveState::Unknown) base_s = MoveState::Valid;
                const ConsumedMoveUpdate* tu = find_consumed_move_update(t_updates, k);
                const ConsumedMoveUpdate* fu = find_consumed_move_update(f_updates, k);
                const MoveState t_s = tu ? tu->state : base_s;
                const MoveState f_s = fu ? fu->state : base_s;
                const bool strong = tu && fu && tu->is_strong && fu->is_strong;
                record_consumed_move_update(out, k, join_move(t_s, f_s), strong);
            };
            for (const ConsumedMoveUpdate& entry : t_updates) merge_key(entry.key);
            for (const ConsumedMoveUpdate& entry : f_updates) {
                if (!find_consumed_move_update(t_updates, entry.key)) merge_key(entry.key);
            }
            return;
        }
        const MovableTargets targets = resolve_movable_targets(inner, st);
        for (const ContainerKey& moved : targets.keys) {
            if (targets.is_must_alias) {
                record_consumed_move_update(out, moved, MoveState::Moved, /*is_strong=*/true);
            } else {
                MoveState old_s = st.lookup_move_key(moved);
                if (old_s == MoveState::Unknown) old_s = MoveState::Valid;
                record_consumed_move_update(out, moved, join_move(old_s, MoveState::Moved),
                                            /*is_strong=*/false);
            }
        }
    }

    void collect_consumed_move_ptr_target_states(const Expr* ptr_expr,
                                                 const CfgState& st,
                                                 ConsumedMoveUpdateList& out) const {
        ptr_expr = unwrap_iter_move_transparent_adapter(ptr_expr);
        if (!ptr_expr) return;
        if (const auto* cond = dyn_cast<AbstractConditionalOperator>(ptr_expr)) {
            if (const auto* co = dyn_cast<ConditionalOperator>(cond)) {
                if (const std::optional<bool> cval = try_eval_const_bool(co->getCond())) {
                    collect_consumed_move_ptr_target_states(
                        *cval ? co->getTrueExpr() : co->getFalseExpr(), st, out);
                    return;
                }
            }
            ConsumedMoveUpdateList t_updates;
            ConsumedMoveUpdateList f_updates;
            collect_consumed_move_ptr_target_states(cond->getTrueExpr(), st, t_updates);
            collect_consumed_move_ptr_target_states(cond->getFalseExpr(), st, f_updates);
            auto merge_key = [&](const ContainerKey& k) {
                MoveState base_s = st.lookup_move_key(k);
                if (base_s == MoveState::Unknown) base_s = MoveState::Valid;
                const ConsumedMoveUpdate* tu = find_consumed_move_update(t_updates, k);
                const ConsumedMoveUpdate* fu = find_consumed_move_update(f_updates, k);
                const MoveState t_s = tu ? tu->state : base_s;
                const MoveState f_s = fu ? fu->state : base_s;
                const bool strong = tu && fu && tu->is_strong && fu->is_strong;
                record_consumed_move_update(out, k, join_move(t_s, f_s), strong);
            };
            for (const ConsumedMoveUpdate& entry : t_updates) merge_key(entry.key);
            for (const ConsumedMoveUpdate& entry : f_updates) {
                if (!find_consumed_move_update(t_updates, entry.key)) merge_key(entry.key);
            }
            return;
        }
        const MovableTargets targets = resolve_iter_move_targets(ptr_expr, st);
        for (const ContainerKey& moved : targets.keys) {
            if (targets.is_must_alias) {
                record_consumed_move_update(out, moved, MoveState::Moved, /*is_strong=*/true);
            } else {
                MoveState old_s = st.lookup_move_key(moved);
                if (old_s == MoveState::Unknown) old_s = MoveState::Valid;
                record_consumed_move_update(out, moved, join_move(old_s, MoveState::Moved),
                                            /*is_strong=*/false);
            }
        }
    }

    void collect_consumed_move_states(const Expr* arg,
                                      const CfgState& st,
                                      ConsumedMoveUpdateList& out) const {
        arg = strip_place_casts(arg);
        while (const auto* bo = dyn_cast_or_null<BinaryOperator>(arg)) {
            if (bo->getOpcode() != BO_Comma) break;
            arg = strip_place_casts(bo->getRHS());
        }
        if (!arg) return;
        if (const auto* cond = dyn_cast<AbstractConditionalOperator>(arg)) {
            if (const auto* co = dyn_cast<ConditionalOperator>(cond)) {
                if (const std::optional<bool> cval = try_eval_const_bool(co->getCond())) {
                    collect_consumed_move_states(
                        *cval ? co->getTrueExpr() : co->getFalseExpr(), st, out);
                    return;
                }
            }
            ConsumedMoveUpdateList t_updates;
            ConsumedMoveUpdateList f_updates;
            collect_consumed_move_states(cond->getTrueExpr(), st, t_updates);
            collect_consumed_move_states(cond->getFalseExpr(), st, f_updates);
            auto merge_key = [&](const ContainerKey& k) {
                MoveState base_s = st.lookup_move_key(k);
                if (base_s == MoveState::Unknown) base_s = MoveState::Valid;
                const ConsumedMoveUpdate* tu = find_consumed_move_update(t_updates, k);
                const ConsumedMoveUpdate* fu = find_consumed_move_update(f_updates, k);
                const MoveState t_s = tu ? tu->state : base_s;
                const MoveState f_s = fu ? fu->state : base_s;
                const bool strong = tu && fu && tu->is_strong && fu->is_strong;
                record_consumed_move_update(out, k, join_move(t_s, f_s), strong);
            };
            for (const ConsumedMoveUpdate& entry : t_updates) merge_key(entry.key);
            for (const ConsumedMoveUpdate& entry : f_updates) {
                if (!find_consumed_move_update(t_updates, entry.key)) merge_key(entry.key);
            }
            return;
        }
        if (const Expr* inner = unwrap_consuming_move_expr(arg)) {
            collect_consumed_move_target_states(inner, st, out);
        } else if (const auto* call = dyn_cast<CallExpr>(arg)) {
            if (const Expr* iter_arg = extract_rvalue_iter_move_arg(call)) {
                collect_consumed_move_ptr_target_states(iter_arg, st, out);
            }
        }
    }

    void consume_moved_expr(const Expr* arg, CfgState& st) const {
        consume_temp_smart_ptr_expr(arg, st);
        ConsumedMoveUpdateList moved_keys;
        collect_consumed_move_states(arg, st, moved_keys);
        for (const ConsumedMoveUpdate& entry : moved_keys) {
            if (entry.is_strong) {
                st.set_move_key(entry.key, entry.state);
            } else {
                st.join_move_key(entry.key, entry.state);
            }
        }
        ContainerKeyList moved_cks;
        extract_std_moved_container_keys(arg, st, moved_cks);
        st.invalidate_containers(moved_cks);
    }

    // Check if an expression is a direct reference to a local variable.
    const VarDecl* extract_direct_local_var(const Expr* e) const {
        e = strip_place_casts(e);
        const auto* dre = dyn_cast_or_null<DeclRefExpr>(e);
        if (!dre) return nullptr;
        const auto* vd = dyn_cast_or_null<VarDecl>(dre->getDecl());
        if (!vd || !vd->hasLocalStorage()) return nullptr;
        return canonical_var_decl(vd);
    }

    void update_alias_for_decl(const ValueDecl* vd, const Expr* rhs, CfgState& st) const {
        if (!vd || !rhs) return;
        const ValueDecl* cvd = canonical_value_decl(vd);
        const QualType vty = vd->getType();

        // Track local reference aliases:
        //   (1) references to local alias variables (`auto& r = it;`, `auto& rsv = sv;`),
        //   (2) element references (`auto& elem = vec[0];`),
        //   (3) container/object references (`auto& r = vec;`, range-for `__range1`).
        if (vty->isReferenceType()) {
            st.ptr_aliases.erase(cvd);
            st.alias_ptrs.erase(cvd);
            st.tuple_elem_aliases.erase(cvd);
            st.tuple_elem_alias_refs.erase(cvd);
            st.tuple_elem_container_refs.erase(cvd);

            AliasVarTargetSet alias_targets;
            extract_alias_var_targets(rhs, st, alias_targets);
            if (!alias_targets.targets.empty()) {
                st.alias_refs[cvd] = std::move(alias_targets);
                st.aliases.erase(cvd);
                st.container_refs.erase(cvd);
                return;
            }
            st.alias_refs.erase(cvd);

            ContainerKeyList origins;
            extract_alias_origins(rhs, st, origins, false, /*lvalue_address=*/true);
            if (!origins.empty()) {
                AliasInfo info;
                info.origins = std::move(origins);
                info.invalidated = expr_has_invalidated_alias(rhs, st);
                info.is_iterator = false;
                if (const std::optional<TupleElemAccess> tea = extract_tuple_elem_access(rhs, st)) {
                    for (const ValueDecl* tvd : tea->targets.vars) {
                        const auto tit = st.tuple_elem_aliases.find(tvd);
                        if (tit == st.tuple_elem_aliases.end()) continue;
                        for (const TupleElementAlias& elem : tit->second) {
                            if (elem.index == tea->index && elem.info.is_iterator) {
                                info.is_iterator = true;
                                break;
                            }
                        }
                        if (info.is_iterator) break;
                    }
                }
                st.aliases[cvd] = std::move(info);
            } else {
                st.aliases.erase(cvd);
            }

            TrackedKeySet ref_keys;
            if (is_container_record_type(vty) ||
                vty.getNonReferenceType().getCanonicalType()->isArrayType()) {
                extract_container_ref_keys(rhs, st, ref_keys);
            }
            if (!ref_keys.keys.empty()) {
                st.container_refs[cvd] = std::move(ref_keys);
            } else {
                st.container_refs.erase(cvd);
            }
            return;
        }

        st.alias_refs.erase(cvd);

        // Track local pointers to local alias variables or tuple elements
        // (`auto* pit = &it;`, `auto* pit = &result.first;`, `auto* psv = &sv;`).
        if (vty->isPointerType() && !vty->isFunctionPointerType()) {
            AliasVarTargetSet alias_ptr_targets;
            extract_alias_var_ptr_targets(rhs, st, alias_ptr_targets);
            if (!alias_ptr_targets.targets.empty()) {
                st.alias_ptrs[cvd] = std::move(alias_ptr_targets);
                st.aliases.erase(cvd);
                st.ptr_aliases.erase(cvd);
                st.tuple_elem_aliases.erase(cvd);
                st.tuple_elem_alias_refs.erase(cvd);
                st.tuple_elem_container_refs.erase(cvd);
                return;
            }
        }
        st.alias_ptrs.erase(cvd);

        if (!can_hold_container_alias(vty) && !expr_returns_iterator(rhs)) {
            st.aliases.erase(cvd);
            st.ptr_aliases.erase(cvd);

            TupleElementAliasRefList raw_alias_refs;
            extract_tuple_elem_alias_refs(rhs, st, raw_alias_refs);
            TupleElementAliasRefList filtered_alias_refs;
            for (TupleElementAliasRef& entry : raw_alias_refs) {
                if (tuple_type_element_is_reference(vty, entry.index)) {
                    filtered_alias_refs.push_back(std::move(entry));
                }
            }
            if (!filtered_alias_refs.empty()) {
                st.tuple_elem_alias_refs[cvd] = filtered_alias_refs;
            } else {
                st.tuple_elem_alias_refs.erase(cvd);
            }

            TupleElementContainerRefList raw_container_refs;
            extract_tuple_elem_container_refs(rhs, st, raw_container_refs);
            TupleElementContainerRefList filtered_container_refs;
            for (TupleElementContainerRef& entry : raw_container_refs) {
                if (tuple_type_element_is_reference(vty, entry.index)) {
                    filtered_container_refs.push_back(std::move(entry));
                }
            }
            if (!filtered_container_refs.empty()) {
                st.tuple_elem_container_refs[cvd] = std::move(filtered_container_refs);
            } else {
                st.tuple_elem_container_refs.erase(cvd);
            }

            TupleElementAliasList tuple_elems;
            extract_tuple_elem_aliases(rhs, st, tuple_elems);
            // Do not store a stale snapshot in `tuple_elem_aliases` for reference elements
            // whose referent identity is tracked dynamically in `tuple_elem_alias_refs`.
            if (!filtered_alias_refs.empty()) {
                tuple_elems.erase(
                    std::remove_if(tuple_elems.begin(), tuple_elems.end(),
                                   [&](const TupleElementAlias& elem) {
                                       for (const TupleElementAliasRef& ref : filtered_alias_refs) {
                                           if (ref.index == elem.index &&
                                               !ref.targets.may_be_unknown) {
                                               return true;
                                           }
                                       }
                                       return false;
                                   }),
                    tuple_elems.end());
            }
            if (!tuple_elems.empty()) {
                st.tuple_elem_aliases[cvd] = std::move(tuple_elems);
            } else {
                st.tuple_elem_aliases.erase(cvd);
            }
            return;
        }

        st.tuple_elem_aliases.erase(cvd);
        st.tuple_elem_alias_refs.erase(cvd);
        st.tuple_elem_container_refs.erase(cvd);

        ContainerKeyList origins;
        extract_alias_origins(rhs, st, origins, is_non_owning_view_type(vty));
        if (!origins.empty()) {
            AliasInfo info;
            info.origins = std::move(origins);
            info.invalidated = expr_has_invalidated_alias(rhs, st);
            info.is_iterator = is_iterator_like_type(vty) || expr_produces_iterator(rhs, st);
            st.aliases[cvd] = std::move(info);
        } else {
            st.aliases.erase(cvd);
        }

        if (vty->isPointerType() && !vty->isFunctionPointerType()) {
            TrackedKeySet ptr_keys;
            extract_container_ptr_keys(rhs, st, ptr_keys);
            if (!ptr_keys.keys.empty()) {
                st.ptr_aliases[cvd] = std::move(ptr_keys);
                return;
            }
        }
        st.ptr_aliases.erase(cvd);
    }

    void update_alias_for_decomposition(const DecompositionDecl* dd,
                                        const Expr* init,
                                        CfgState& st) const {
        if (!dd || !init) return;
        const ValueDecl* cdd = canonical_value_decl(dd);
        st.aliases.erase(cdd);
        st.tuple_elem_aliases.erase(cdd);
        st.tuple_elem_alias_refs.erase(cdd);
        st.tuple_elem_container_refs.erase(cdd);
        st.alias_refs.erase(cdd);
        st.alias_ptrs.erase(cdd);
        st.container_refs.erase(cdd);
        st.ptr_aliases.erase(cdd);
        st.erase_capture_state(cdd);

        const bool is_ref_to_obj = is_reference_to_existing_object(dd);
        ContainerKeyList elem_origins;
        TrackedKeySet dd_ref_keys;
        TupleVarTargets init_tuple_vars;
        if (is_ref_to_obj) {
            extract_alias_origins(init, st, elem_origins, false, /*lvalue_address=*/true);
            extract_container_ref_keys(init, st, dd_ref_keys);
            init_tuple_vars = resolve_tuple_var_targets(init, st, false);
        }

        TupleElementAliasList tuple_elems;
        extract_tuple_elem_aliases(init, st, tuple_elems);
        TupleElementAliasRefList tuple_alias_refs;
        extract_tuple_elem_alias_refs(init, st, tuple_alias_refs);
        TupleElementContainerRefList tuple_container_refs;
        extract_tuple_elem_container_refs(init, st, tuple_container_refs);

        unsigned idx = 0;
        for (const BindingDecl* bd : dd->flat_bindings()) {
            const unsigned cur_idx = idx++;
            if (!bd) continue;
            const ValueDecl* cbd = canonical_value_decl(bd);
            st.aliases.erase(cbd);
            st.tuple_elem_aliases.erase(cbd);
            st.tuple_elem_alias_refs.erase(cbd);
            st.tuple_elem_container_refs.erase(cbd);
            st.alias_refs.erase(cbd);
            st.alias_ptrs.erase(cbd);
            st.container_refs.erase(cbd);
            st.ptr_aliases.erase(cbd);
            st.erase_capture_state(cbd);

            const QualType bty = bd->getType();
            const QualType bcanon = bty.getNonReferenceType().getCanonicalType();
            const bool is_iter_or_ptr =
                is_iterator_like_type(bty) ||
                (bcanon->isPointerType() && !bcanon->isFunctionPointerType());
            const bool elem_is_ref =
                bty->isReferenceType() || tuple_type_element_is_reference(dd->getType(), cur_idx);

            // Structured bindings over reference-valued tuple/pair elements
            // (e.g. `auto [r0, r1] = std::tie(it1, it2);` or `auto [ra] = std::tie(a);`)
            // preserve referent identity directly onto the underlying alias/container slot.
            if (elem_is_ref) {
                bool bound_exact_alias_ref = false;
                for (const TupleElementAliasRef& entry : tuple_alias_refs) {
                    if (entry.index != cur_idx || entry.targets.targets.empty()) continue;
                    st.alias_refs[cbd] = entry.targets;
                    if (!entry.targets.may_be_unknown) bound_exact_alias_ref = true;
                    break;
                }
                if (bound_exact_alias_ref) continue;

                for (const TupleElementContainerRef& entry : tuple_container_refs) {
                    if (entry.index != cur_idx || entry.keys.keys.empty()) continue;
                    st.container_refs[cbd] = entry.keys;
                    break;
                }
            }

            // Reference structured bindings to a tracked local pair/tuple (`auto& [it, ok] = res;`)
            // retain dynamic element identity so mutations through `it` or `res.first` stay in sync.
            if (is_ref_to_obj && !init_tuple_vars.vars.empty() && elem_origins.empty() &&
                !elem_is_ref) {
                bool has_tracked_elem = is_non_owning_view_type(bty) ||
                                        is_non_owning_element_proxy_type(bty) || is_iter_or_ptr;
                if (!has_tracked_elem) {
                    for (const ValueDecl* tvd : init_tuple_vars.vars) {
                        if (lookup_alias_target(AliasTarget{tvd, cur_idx}, st)) {
                            has_tracked_elem = true;
                            break;
                        }
                    }
                }
                if (has_tracked_elem) {
                    AliasVarTargetSet ref_targets;
                    for (const ValueDecl* tvd : init_tuple_vars.vars) {
                        add_unique_alias_target(ref_targets.targets, AliasTarget{tvd, cur_idx});
                    }
                    ref_targets.may_be_unknown = init_tuple_vars.may_be_unknown;
                    st.alias_refs[cbd] = std::move(ref_targets);
                    continue;
                }
            }
            bool bound_from_tuple = false;
            for (const TupleElementAlias& entry : tuple_elems) {
                if (entry.index != cur_idx) continue;
                const bool ok_type =
                    entry.info.is_iterator
                        ? is_iter_or_ptr
                        : (is_ref_to_obj || elem_is_ref || can_hold_container_alias(bty));
                if (ok_type && !entry.info.origins.empty()) {
                    st.aliases[cbd] = entry.info;
                    bound_from_tuple = true;
                }
                break;
            }

            if (is_ref_to_obj && !elem_origins.empty()) {
                AliasInfo elem_info;
                elem_info.origins = elem_origins;
                elem_info.invalidated = false;
                elem_info.is_iterator = false;
                if (bound_from_tuple) {
                    st.aliases[cbd].join_from(elem_info);
                } else {
                    st.aliases[cbd] = std::move(elem_info);
                }
            }

            if (is_ref_to_obj && !elem_is_ref && !dd_ref_keys.keys.empty() &&
                (is_container_record_type(bty) ||
                 bty.getNonReferenceType().getCanonicalType()->isArrayType())) {
                ContainerStep step = ContainerStep::make_index(static_cast<int64_t>(cur_idx));
                if (const Expr* binding_expr = strip_place_casts(bd->getBinding())) {
                    if (const auto* me = dyn_cast<MemberExpr>(binding_expr)) {
                        if (const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl())) {
                            step = make_member_container_step(fd);
                        }
                    }
                }
                TrackedKeySet ref_keys;
                ref_keys.may_be_unknown = dd_ref_keys.may_be_unknown;
                append_container_step(dd_ref_keys.keys, step, ref_keys.keys);
                if (!ref_keys.keys.empty()) {
                    st.container_refs[cbd] = std::move(ref_keys);
                }
            }
        }
    }

    void update_ref_lambda_for_decomposition(const DecompositionDecl* dd,
                                             const Expr* init,
                                             CfgState& st) const {
        if (!dd) return;
        st.erase_capture_state(canonical_value_decl(dd));
        for (const BindingDecl* bd : dd->flat_bindings()) {
            if (bd) st.erase_capture_state(canonical_value_decl(bd));
        }
        if (!init) return;

        const bool is_ref_to_obj = is_reference_to_existing_object(dd);
        CallbackSlotTargetSet init_targets;
        if (is_ref_to_obj) {
            init_targets = resolve_callback_targets(init, st);
        }
        TupleElementCallbackRefList tuple_cb_refs;
        extract_tuple_elem_callback_refs(init, st, tuple_cb_refs);
        const CaptureStateTree init_tree = extract_expr_capture_tree(init, st);

        unsigned idx = 0;
        for (const BindingDecl* bd : dd->flat_bindings()) {
            const unsigned cur_idx = idx++;
            if (!bd) continue;
            const ValueDecl* cbd = canonical_value_decl(bd);
            const QualType bty = bd->getType();
            const bool elem_is_ref =
                bty->isReferenceType() || tuple_type_element_is_reference(dd->getType(), cur_idx);

            if (elem_is_ref) {
                bool matched_ref = false;
                for (const TupleElementCallbackRef& entry : tuple_cb_refs) {
                    if (entry.index != cur_idx) continue;
                    if (!entry.targets.targets.empty() || entry.targets.may_escape) {
                        st.callback_refs[cbd] = entry.targets;
                        if (entry.targets.may_be_unknown) {
                            CaptureStateTree elem_tree =
                                slice_capture_tree(init_tree, CaptureElemPath{cur_idx}, bty);
                            elem_tree.has_root_local_borrow = false;
                            store_decl_capture_tree(cbd, elem_tree, st);
                        }
                        matched_ref = true;
                    }
                    break;
                }
                if (matched_ref) continue;

                CaptureStateTree elem_tree =
                    slice_capture_tree(init_tree, CaptureElemPath{cur_idx}, bty);
                if (!is_local_borrow_value_type(bty)) {
                    elem_tree.has_root_local_borrow = false;
                }
                store_decl_capture_tree(cbd, elem_tree, st);
                continue;
            }

            if (is_ref_to_obj) {
                if (!init_targets.targets.empty() || init_targets.may_escape) {
                    CallbackSlotTargetSet elem_targets;
                    for (CallbackSlotTarget t : init_targets.targets) {
                        t.path.push_back(cur_idx);
                        add_unique_callback_slot(elem_targets.targets, t);
                    }
                    elem_targets.may_be_unknown = init_targets.may_be_unknown;
                    elem_targets.may_escape = init_targets.may_escape;
                    st.callback_refs[cbd] = std::move(elem_targets);
                    if (init_targets.may_be_unknown) {
                        CaptureStateTree elem_tree =
                            slice_capture_tree(init_tree, CaptureElemPath{cur_idx}, bty);
                        elem_tree.has_root_local_borrow = false;
                        store_decl_capture_tree(cbd, elem_tree, st);
                    }
                    continue;
                }
                CaptureStateTree elem_tree =
                    slice_capture_tree(init_tree, CaptureElemPath{cur_idx}, bty);
                if (!is_local_borrow_value_type(bty)) {
                    elem_tree.has_root_local_borrow = false;
                }
                store_decl_capture_tree(cbd, elem_tree, st);
                continue;
            }

            // Owning structured binding (`auto [a, b] = ...;` or `auto&& [a, b] = temp;`).
            CaptureStateTree elem_tree =
                slice_capture_tree(init_tree, CaptureElemPath{cur_idx}, bty);
            if (!is_local_borrow_value_type(bty)) {
                elem_tree.has_root_local_borrow = false;
            }
            store_decl_capture_tree(cbd, elem_tree, st);
        }
    }

    void update_move_for_decomposition(const DecompositionDecl* dd, CfgState& st) const {
        if (!dd) return;
        for (const BindingDecl* bd : dd->flat_bindings()) {
            if (!bd) continue;
            const ValueDecl* cbd = canonical_value_decl(bd);
            st.erase_move_tree(cbd);
            if (is_trackable_movable_decl(cbd)) {
                st.move_states[cbd] = MoveState::Valid;
            }
        }
    }

    void weak_update_alias_for_decl(const ValueDecl* vd, const Expr* rhs, CfgState& st) const {
        if (!vd || !rhs) return;
        const ValueDecl* cvd = canonical_value_decl(vd);
        const QualType vty = vd->getType();
        if (vty->isReferenceType()) return;
        if (!can_hold_container_alias(vty) && !expr_returns_iterator(rhs)) return;

        if (vty->isPointerType() && !vty->isFunctionPointerType()) {
            AliasVarTargetSet alias_ptr_targets;
            extract_alias_var_ptr_targets(rhs, st, alias_ptr_targets);
            if (!alias_ptr_targets.targets.empty()) {
                auto ait = st.alias_ptrs.find(cvd);
                if (ait == st.alias_ptrs.end()) {
                    alias_ptr_targets.may_be_unknown = true;
                    st.alias_ptrs[cvd] = std::move(alias_ptr_targets);
                } else {
                    ait->second.join_from(alias_ptr_targets);
                }
            } else if (auto ait = st.alias_ptrs.find(cvd); ait != st.alias_ptrs.end()) {
                ait->second.may_be_unknown = true;
            }

            TrackedKeySet ptr_keys;
            extract_container_ptr_keys(rhs, st, ptr_keys);
            if (!ptr_keys.keys.empty()) {
                auto pit = st.ptr_aliases.find(cvd);
                if (pit == st.ptr_aliases.end()) {
                    ptr_keys.may_be_unknown = true;
                    st.ptr_aliases[cvd] = std::move(ptr_keys);
                } else {
                    pit->second.join_from(ptr_keys);
                }
            } else if (auto pit = st.ptr_aliases.find(cvd); pit != st.ptr_aliases.end()) {
                pit->second.may_be_unknown = true;
            }
        }

        ContainerKeyList origins;
        extract_alias_origins(rhs, st, origins, is_non_owning_view_type(vty));
        if (!origins.empty()) {
            AliasInfo info;
            info.origins = std::move(origins);
            info.invalidated = expr_has_invalidated_alias(rhs, st);
            info.is_iterator = is_iterator_like_type(vty) || expr_produces_iterator(rhs, st);
            auto it = st.aliases.find(cvd);
            if (it == st.aliases.end()) {
                st.aliases[cvd] = std::move(info);
            } else {
                it->second.join_from(info);
            }
        }
    }

    void update_ref_lambda_for_var(const VarDecl* vd, const Expr* rhs, CfgState& st) const {
        if (!vd) return;
        const ValueDecl* cvd = canonical_value_decl(vd);
        st.erase_capture_state(cvd);
        if (!rhs) return;

        if (vd->getType()->isReferenceType()) {
            if (!is_materialized_temporary_expr(rhs)) {
                CallbackSlotTargetSet ref_targets = resolve_callback_targets(rhs, st);
                if (!ref_targets.targets.empty() || ref_targets.may_escape) {
                    st.callback_refs[cvd] = std::move(ref_targets);
                    return;
                }
            }
            CaptureStateTree tree = extract_expr_capture_tree(rhs, st);
            tree.has_root_local_borrow = false;
            store_decl_capture_tree(cvd, tree, st);
            return;
        }

        TupleElementCallbackRefList raw_cb_refs;
        extract_tuple_elem_callback_refs(rhs, st, raw_cb_refs);
        TupleElementCallbackRefList filtered_cb_refs;
        for (TupleElementCallbackRef& entry : raw_cb_refs) {
            if (tuple_type_element_is_reference(vd->getType(), entry.index)) {
                filtered_cb_refs.push_back(std::move(entry));
            }
        }
        if (!filtered_cb_refs.empty()) {
            st.tuple_elem_callback_refs[cvd] = filtered_cb_refs;
        }

        CaptureStateTree tree = extract_expr_capture_tree(rhs, st);
        // Do not cache a stale capture snapshot for reference tuple elements dynamically tracked
        // as exact referents in `tuple_elem_callback_refs`.
        for (const TupleElementCallbackRef& entry : filtered_cb_refs) {
            if (!entry.targets.may_be_unknown) {
                tree.overwrite_prefix(CaptureElemPath{entry.index}, CaptureStateTree{});
            }
        }
        tree.has_root_local_borrow =
            is_local_borrow_value_type(vd->getType()) && expr_borrows_local_storage(rhs, st);
        store_decl_capture_tree(cvd, tree, st);
    }

    void update_ref_lambda_for_targets(const CallbackSlotTargetSet& targets,
                                       const Expr* rhs,
                                       CfgState& st) const {
        if (targets.targets.empty()) return;
        const CaptureStateTree incoming =
            rhs ? extract_expr_capture_tree(rhs, st) : CaptureStateTree{};
        if (targets.is_must_alias()) {
            overwrite_slot_capture_tree(targets.targets[0], incoming, st);
            return;
        }
        // May-alias target set: weak-join so we never clear a slot that may not have been
        // overwritten.
        for (const CallbackSlotTarget& slot : targets.targets) {
            weak_join_slot_capture_tree(slot, incoming, st);
        }
    }

    void assign_tuple_elem_callback_refs(const TupleElementCallbackRefList& dst_refs,
                                         const Expr* rhs,
                                         CfgState& st,
                                         bool emit_diags) {
        if (dst_refs.empty() || !rhs) return;
        const CaptureStateTree rhs_tree = extract_expr_capture_tree(rhs, st);
        for (const TupleElementCallbackRef& entry : dst_refs) {
            const CaptureStateTree elem_tree = rhs_tree.slice(CaptureElemPath{entry.index});
            if (entry.targets.may_escape && elem_tree.any_ref_lambda()) {
                if (emit_diags) {
                    emit_diag(rhs->getExprLoc(),
                              DiagKind::EscapingLambda,
                              "escaping lambda captures local variable or this by reference",
                              rhs->getSourceRange());
                }
            }
            if (entry.targets.targets.empty()) continue;
            if (entry.targets.is_must_alias()) {
                overwrite_slot_capture_tree(entry.targets.targets[0], elem_tree, st);
            } else {
                for (const CallbackSlotTarget& slot : entry.targets.targets) {
                    weak_join_slot_capture_tree(slot, elem_tree, st);
                }
            }
        }
    }

    void transfer_swap_ref_lambdas(const Expr* e0,
                                   const Expr* e1,
                                   bool is_arrow_e0,
                                   bool is_arrow_e1,
                                   CfgState& st,
                                   bool emit_diags) {
        const CallbackSlotTargetSet t0 = is_arrow_e0 ? resolve_callback_ptr_targets(e0, st)
                                                     : resolve_callback_targets(e0, st);
        const CallbackSlotTargetSet t1 = is_arrow_e1 ? resolve_callback_ptr_targets(e1, st)
                                                     : resolve_callback_targets(e1, st);

        const QualType ty0 =
            e0 ? (is_arrow_e0 ? extract_deref_element_type(e0->getType()) : e0->getType())
               : QualType();
        const QualType ty1 =
            e1 ? (is_arrow_e1 ? extract_deref_element_type(e1->getType()) : e1->getType())
               : QualType();

        CaptureStateTree tree0;
        for (const CallbackSlotTarget& slot : t0.targets) {
            tree0.join_from(lookup_slot_capture_tree(slot, st, ty0));
        }
        if (!is_arrow_e0) {
            tree0.join_from(extract_expr_capture_tree(e0, st));
        }

        CaptureStateTree tree1;
        for (const CallbackSlotTarget& slot : t1.targets) {
            tree1.join_from(lookup_slot_capture_tree(slot, st, ty1));
        }
        if (!is_arrow_e1) {
            tree1.join_from(extract_expr_capture_tree(e1, st));
        }

        const bool tracks0 = !t0.targets.empty() && !t0.may_be_unknown;
        const bool tracks1 = !t1.targets.empty() && !t1.may_be_unknown;
        const bool escapes0 = t0.may_escape || (!tracks0 && is_std_function_expr(e0, is_arrow_e0));
        const bool escapes1 = t1.may_escape || (!tracks1 && is_std_function_expr(e1, is_arrow_e1));

        if (escapes0 && tree1.any_ref_lambda()) {
            if (!is_arrow_e1) {
                check_escaping_lambda_expr(e1, st, emit_diags);
            } else if (emit_diags && e1) {
                emit_diag(e1->getExprLoc(),
                          DiagKind::EscapingLambda,
                          "escaping lambda captures local variable or this by reference",
                          e1->getSourceRange());
            }
        }
        if (escapes1 && tree0.any_ref_lambda()) {
            if (!is_arrow_e0) {
                check_escaping_lambda_expr(e0, st, emit_diags);
            } else if (emit_diags && e0) {
                emit_diag(e0->getExprLoc(),
                          DiagKind::EscapingLambda,
                          "escaping lambda captures local variable or this by reference",
                          e0->getSourceRange());
            }
        }

        if (t0.targets.empty() && t1.targets.empty()) return;

        if (t0.is_must_alias() && t1.is_must_alias()) {
            if (t0.targets[0] == t1.targets[0]) return;
            overwrite_slot_capture_tree(t0.targets[0], tree1, st);
            overwrite_slot_capture_tree(t1.targets[0], tree0, st);
            return;
        }

        // May-alias swap: collect per-slot final trees before mutating state so overlapping
        // target sets never lose state from either side.
        llvm::SmallVector<std::pair<CallbackSlotTarget, CaptureStateTree>, 4> updates;
        auto record = [&](const CallbackSlotTarget& slot, const CaptureStateTree& next) {
            for (auto& entry : updates) {
                if (entry.first == slot) {
                    entry.second.join_from(next);
                    return;
                }
            }
            updates.emplace_back(slot, next);
        };
        for (const CallbackSlotTarget& slot : t0.targets) {
            CaptureStateTree next =
                t0.is_must_alias() ? tree1 : lookup_slot_capture_tree(slot, st, ty0);
            if (!t0.is_must_alias()) next.join_from(tree1);
            record(slot, next);
        }
        for (const CallbackSlotTarget& slot : t1.targets) {
            CaptureStateTree next =
                t1.is_must_alias() ? tree0 : lookup_slot_capture_tree(slot, st, ty1);
            if (!t1.is_must_alias()) next.join_from(tree0);
            record(slot, next);
        }
        for (const auto& entry : updates) {
            overwrite_slot_capture_tree(entry.first, entry.second, st);
        }
    }

    struct SwapPtrSlot {
        llvm::SmallVector<const ValueDecl*, 2> vars;
        bool is_must_alias = false;
        TrackedKeySet ptr_keys;
        AliasVarTargetSet alias_ptrs;

        bool has_vars() const { return !vars.empty(); }
    };

    SwapPtrSlot resolve_swap_ptr_slot(const Expr* e, const CfgState& st) const {
        SwapPtrSlot slot;
        e = strip_place_casts(e);
        if (!e) return slot;
        const QualType ty = e->getType().getNonReferenceType().getCanonicalType();
        if (!ty->isPointerType() || ty->isFunctionPointerType()) return slot;

        bool may_be_unknown_slot = false;
        auto add_var = [&](const ValueDecl* cvd) {
            for (const ValueDecl* existing : slot.vars) {
                if (existing == cvd) return;
            }
            slot.vars.push_back(cvd);
        };
        auto collect_vars = [&](auto&& self, const Expr* expr) -> void {
            expr = strip_place_casts(expr);
            if (!expr) {
                may_be_unknown_slot = true;
                return;
            }
            if (const auto* call = dyn_cast<CallExpr>(expr)) {
                if (is_std_identity_ref_call(call)) {
                    self(self, call->getArg(0));
                    return;
                }
                if (const std::optional<unsigned> idx = extract_std_get_index(call)) {
                    TupleElementAliasRefList arefs;
                    extract_tuple_elem_alias_refs(call->getArg(0), st, arefs);
                    bool matched = false;
                    for (const TupleElementAliasRef& entry : arefs) {
                        if (entry.index != *idx) continue;
                        matched = true;
                        if (entry.targets.may_be_unknown) may_be_unknown_slot = true;
                        for (const AliasTarget& at : entry.targets.targets) {
                            if (at.tuple_index || !at.var) {
                                may_be_unknown_slot = true;
                                continue;
                            }
                            add_var(at.var);
                        }
                    }
                    if (matched) return;
                }
                may_be_unknown_slot = true;
                return;
            }
            if (const auto* me = dyn_cast<MemberExpr>(expr)) {
                if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                    TupleElementAliasRefList arefs;
                    extract_tuple_elem_alias_refs_from_base(me->getBase(), me->isArrow(), st,
                                                            arefs);
                    bool matched = false;
                    for (const TupleElementAliasRef& entry : arefs) {
                        if (entry.index != *fidx) continue;
                        matched = true;
                        if (entry.targets.may_be_unknown) may_be_unknown_slot = true;
                        for (const AliasTarget& at : entry.targets.targets) {
                            if (at.tuple_index || !at.var) {
                                may_be_unknown_slot = true;
                                continue;
                            }
                            add_var(at.var);
                        }
                    }
                    if (matched) return;
                }
                may_be_unknown_slot = true;
                return;
            }
            if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
                self(self, cond->getTrueExpr());
                self(self, cond->getFalseExpr());
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(expr)) {
                if (bo->getOpcode() == BO_Comma) {
                    self(self, bo->getRHS());
                    return;
                }
                may_be_unknown_slot = true;
                return;
            }
            if (const auto* dre = dyn_cast<DeclRefExpr>(expr)) {
                const ValueDecl* cvd = canonical_value_decl(dre->getDecl());
                if (cvd && !cvd->isImplicit()) {
                    const auto arit = st.alias_refs.find(cvd);
                    if (arit != st.alias_refs.end() && !arit->second.targets.empty()) {
                        if (arit->second.may_be_unknown) may_be_unknown_slot = true;
                        for (const AliasTarget& at : arit->second.targets) {
                            if (at.tuple_index || !at.var) {
                                may_be_unknown_slot = true;
                                continue;
                            }
                            add_var(at.var);
                        }
                        return;
                    }
                    if (const auto* vd = dyn_cast<VarDecl>(cvd)) {
                        const QualType vty = vd->getType();
                        if (vd->hasLocalStorage() && !isa<DecompositionDecl>(vd) &&
                            !vty.isNull() && !vty->isReferenceType() &&
                            vty.getCanonicalType()->isPointerType() &&
                            !vty.getCanonicalType()->isFunctionPointerType()) {
                            add_var(cvd);
                            return;
                        }
                    } else if (const auto* bd = dyn_cast<BindingDecl>(cvd)) {
                        const auto* dd =
                            dyn_cast_or_null<DecompositionDecl>(bd->getDecomposedDecl());
                        const QualType bty = bd->getType();
                        if (dd && dd->hasLocalStorage() && !is_reference_to_existing_object(dd) &&
                            !st.alias_refs.count(cvd) && !bty.isNull() && !bty->isReferenceType() &&
                            bty.getCanonicalType()->isPointerType() &&
                            !bty.getCanonicalType()->isFunctionPointerType()) {
                            add_var(cvd);
                            return;
                        }
                    }
                }
            }
            may_be_unknown_slot = true;
        };
        collect_vars(collect_vars, e);
        slot.is_must_alias = (!may_be_unknown_slot && slot.vars.size() == 1);

        if (may_be_unknown_slot) {
            slot.ptr_keys.may_be_unknown = true;
            slot.alias_ptrs.may_be_unknown = true;
        }
        for (const ValueDecl* cvd : slot.vars) {
            const auto pit = st.ptr_aliases.find(cvd);
            if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                slot.ptr_keys.join_from(pit->second);
            } else {
                slot.ptr_keys.may_be_unknown = true;
            }
            const auto ait = st.alias_ptrs.find(cvd);
            if (ait != st.alias_ptrs.end() && !ait->second.targets.empty()) {
                slot.alias_ptrs.join_from(ait->second);
            } else {
                slot.alias_ptrs.may_be_unknown = true;
            }
        }
        return slot;
    }

    void transfer_swap_ptr_slots(const SwapPtrSlot& lhs,
                                 const SwapPtrSlot& rhs,
                                 CfgState& st) const {
        if (!lhs.has_vars() && !rhs.has_vars()) return;

        auto apply_ptr_slot = [&](const SwapPtrSlot& dst, const SwapPtrSlot& src) {
            if (dst.vars.empty()) return;
            if (dst.is_must_alias && dst.vars.size() == 1) {
                const ValueDecl* vd = dst.vars[0];
                if (!src.ptr_keys.keys.empty()) {
                    st.ptr_aliases[vd] = src.ptr_keys;
                } else {
                    st.ptr_aliases.erase(vd);
                }
                if (!src.alias_ptrs.targets.empty()) {
                    st.alias_ptrs[vd] = src.alias_ptrs;
                } else {
                    st.alias_ptrs.erase(vd);
                }
                return;
            }

            // May-alias destination: weak-join incoming pointer bindings so we never erase
            // a binding on a variable that may not have been selected.
            for (const ValueDecl* vd : dst.vars) {
                auto pit = st.ptr_aliases.find(vd);
                if (!src.ptr_keys.keys.empty()) {
                    if (pit == st.ptr_aliases.end()) {
                        TrackedKeySet joined = src.ptr_keys;
                        joined.may_be_unknown = true;
                        st.ptr_aliases[vd] = std::move(joined);
                    } else {
                        pit->second.join_from(src.ptr_keys);
                    }
                } else if (pit != st.ptr_aliases.end()) {
                    pit->second.may_be_unknown = true;
                }

                auto ait = st.alias_ptrs.find(vd);
                if (!src.alias_ptrs.targets.empty()) {
                    if (ait == st.alias_ptrs.end()) {
                        AliasVarTargetSet joined = src.alias_ptrs;
                        joined.may_be_unknown = true;
                        st.alias_ptrs[vd] = std::move(joined);
                    } else {
                        ait->second.join_from(src.alias_ptrs);
                    }
                } else if (ait != st.alias_ptrs.end()) {
                    ait->second.may_be_unknown = true;
                }
            }
        };

        if (rhs.is_must_alias && !lhs.is_must_alias) {
            apply_ptr_slot(rhs, lhs);
            apply_ptr_slot(lhs, rhs);
        } else {
            apply_ptr_slot(lhs, rhs);
            apply_ptr_slot(rhs, lhs);
        }
    }

    void transfer_free_swap_effects(const Expr* e0,
                                    const Expr* e1,
                                    CfgState& st,
                                    bool emit_diags,
                                    const SwapPtrSlot& ptr_slot0,
                                    const SwapPtrSlot& ptr_slot1) {
        const MovableTargets a0 = resolve_movable_targets(e0, st);
        const MovableTargets a1 = resolve_movable_targets(e1, st);
        transfer_swap_move_states(a0, a1, st);

        // Temporarily clear tracked pointer bindings for swapped local pointer variables before
        // `resolve_swap_alias_slot`, so `is_trackable_alias_decl` can still exchange `st.aliases`
        // between pointers that hold both element-alias and pointed-to-container state (e.g.
        // `&vv[0]` vs `&b`, including through conditional lvalues). Restore any surviving
        // entries (for may-alias targets not cleared by `invalidate_mut_ptr_ref_arg`) before
        // `transfer_swap_ptr_slots` weak-joins them.
        llvm::SmallVector<std::pair<const ValueDecl*, TrackedKeySet>, 4> saved_ptr_aliases;
        llvm::SmallVector<std::pair<const ValueDecl*, AliasVarTargetSet>, 4> saved_alias_ptrs;
        auto temporarily_clear_ptr_slot = [&](const SwapPtrSlot& slot) {
            for (const ValueDecl* vd : slot.vars) {
                if (auto pit = st.ptr_aliases.find(vd); pit != st.ptr_aliases.end()) {
                    if (!slot.is_must_alias) {
                        saved_ptr_aliases.emplace_back(vd, std::move(pit->second));
                    }
                    st.ptr_aliases.erase(pit);
                }
                if (auto ait = st.alias_ptrs.find(vd); ait != st.alias_ptrs.end()) {
                    if (!slot.is_must_alias) {
                        saved_alias_ptrs.emplace_back(vd, std::move(ait->second));
                    }
                    st.alias_ptrs.erase(ait);
                }
            }
        };
        temporarily_clear_ptr_slot(ptr_slot0);
        temporarily_clear_ptr_slot(ptr_slot1);

        const SwapAliasSlot slot0 = resolve_swap_alias_slot(e0, st, false);
        const SwapAliasSlot slot1 = resolve_swap_alias_slot(e1, st, false);
        transfer_swap_alias_slots(slot0, slot1, st);

        const TupleVarTargets t0 = resolve_tuple_var_targets(e0, st, false);
        const TupleVarTargets t1 = resolve_tuple_var_targets(e1, st, false);
        transfer_swap_tuple_elem_aliases(t0, t1, st);

        transfer_swap_ref_lambdas(e0, e1, false, false, st, emit_diags);

        for (auto& entry : saved_ptr_aliases) {
            st.ptr_aliases[entry.first] = std::move(entry.second);
        }
        for (auto& entry : saved_alias_ptrs) {
            st.alias_ptrs[entry.first] = std::move(entry.second);
        }
        transfer_swap_ptr_slots(ptr_slot0, ptr_slot1, st);

        const Expr* args[2] = {e0, e1};
        if (e0 && e1) {
            const CXXRecordDecl* rd0 = unwrapped_receiver_record(e0, false);
            const CXXRecordDecl* rd1 = unwrapped_receiver_record(e1, false);
            if (is_std_owning_smart_ptr_record(rd0) && is_std_owning_smart_ptr_record(rd1)) {
                ContainerKeyList cks0;
                ContainerKeyList cks1;
                extract_container_keys(e0, st, cks0);
                extract_container_keys(e1, st, cks1);
                transfer_swap_smart_ptr_pointees(
                    cks0, expr_container_may_be_unknown(e0, st), cks1,
                    expr_container_may_be_unknown(e1, st), is_std_shared_ptr_record(rd0), st);
            } else if (is_std_weak_ptr_record(rd0) && is_std_weak_ptr_record(rd1)) {
                ContainerKeyList cks0;
                ContainerKeyList cks1;
                extract_container_keys(e0, st, cks0);
                extract_container_keys(e1, st, cks1);
                transfer_swap_weak_ptr_pointees(cks0, expr_container_may_be_unknown(e0, st), cks1,
                                                expr_container_may_be_unknown(e1, st), st);
            } else if (rd0 && rd1) {
                ContainerKeyList cks0;
                ContainerKeyList cks1;
                extract_container_keys(e0, st, cks0);
                extract_container_keys(e1, st, cks1);
                swap_container_smart_ptr_subtrees(cks0, expr_container_may_be_unknown(e0, st),
                                                  cks1, expr_container_may_be_unknown(e1, st), st);
                swap_container_weak_ptr_subtrees(cks0, expr_container_may_be_unknown(e0, st), cks1,
                                                 expr_container_may_be_unknown(e1, st), st);
            }
        }
        for (const Expr* arg : args) {
            if (!arg) continue;
            const QualType arg_ty = arg->getType().getNonReferenceType().getCanonicalType();
            if ((arg_ty->isRecordType() && !is_non_owning_view_type(arg_ty) &&
                 !is_non_owning_element_proxy_type(arg_ty) && !is_iterator_like_type(arg_ty)) ||
                arg_ty->isArrayType()) {
                ContainerKeyList cks;
                extract_container_keys(arg, st, cks);
                st.invalidate_containers(cks);
            }
        }
    }

    SwapPtrSlot resolve_swap_ptr_slot_from_ptr(const Expr* ptr_expr, const CfgState& st) const {
        SwapPtrSlot slot;
        while (ptr_expr) {
            ptr_expr = strip_transparent(ptr_expr);
            if (!ptr_expr) return slot;
            if (const auto* cast = dyn_cast<CastExpr>(ptr_expr)) {
                switch (cast->getCastKind()) {
                    case CK_LValueToRValue:
                    case CK_NoOp:
                    case CK_DerivedToBase:
                    case CK_UncheckedDerivedToBase:
                    case CK_BaseToDerived:
                    case CK_AddressSpaceConversion:
                        ptr_expr = cast->getSubExpr();
                        continue;
                    default:
                        return slot;
                }
            }
            break;
        }
        if (!ptr_expr) return slot;
        const QualType ty = ptr_expr->getType().getNonReferenceType().getCanonicalType();
        const auto* pt = ty->getAs<PointerType>();
        if (!pt || ty->isFunctionPointerType()) return slot;
        const QualType pointee = pt->getPointeeType().getNonReferenceType().getCanonicalType();
        if (!pointee->isPointerType() || pointee->isFunctionPointerType()) return slot;

        if (const auto* uo = dyn_cast<UnaryOperator>(ptr_expr)) {
            if (uo->getOpcode() == UO_AddrOf) {
                return resolve_swap_ptr_slot(uo->getSubExpr(), st);
            }
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(ptr_expr)) {
            if (bo->getOpcode() == BO_Comma) {
                return resolve_swap_ptr_slot_from_ptr(bo->getRHS(), st);
            }
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(ptr_expr)) {
            SwapPtrSlot t = resolve_swap_ptr_slot_from_ptr(cond->getTrueExpr(), st);
            SwapPtrSlot f = resolve_swap_ptr_slot_from_ptr(cond->getFalseExpr(), st);
            for (const ValueDecl* v : t.vars) {
                if (!llvm::is_contained(slot.vars, v)) slot.vars.push_back(v);
            }
            for (const ValueDecl* v : f.vars) {
                if (!llvm::is_contained(slot.vars, v)) slot.vars.push_back(v);
            }
            slot.ptr_keys.join_from(t.ptr_keys);
            slot.ptr_keys.join_from(f.ptr_keys);
            slot.alias_ptrs.join_from(t.alias_ptrs);
            slot.alias_ptrs.join_from(f.alias_ptrs);
            if (!t.has_vars() || !f.has_vars()) {
                slot.ptr_keys.may_be_unknown = true;
                slot.alias_ptrs.may_be_unknown = true;
            }
            slot.is_must_alias = (t.is_must_alias && f.is_must_alias && slot.vars.size() == 1);
            return slot;
        }
        if (const auto* call = dyn_cast<CallExpr>(ptr_expr)) {
            if (call->getNumArgs() == 1) {
                if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call)) {
                    return resolve_swap_ptr_slot_from_ptr(call->getArg(0), st);
                }
                if (const FunctionDecl* callee = call->getDirectCallee()) {
                    const bool is_addressof =
                        (callee->isInStdNamespace() && callee->getIdentifier() &&
                         callee->getName() == "addressof") ||
                        callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                    if (is_addressof) {
                        return resolve_swap_ptr_slot(call->getArg(0), st);
                    }
                }
            }
        }

        const AliasVarTargets targets = resolve_alias_var_ptr_targets(ptr_expr, st);
        if (targets.targets.empty()) return slot;
        bool has_unknown = !targets.is_must_alias;
        for (const AliasTarget& at : targets.targets) {
            if (at.tuple_index || !at.var) {
                has_unknown = true;
                continue;
            }
            const QualType aty = at.var->getType().getNonReferenceType().getCanonicalType();
            if (!aty.isNull() && aty->isPointerType() && !aty->isFunctionPointerType()) {
                if (!llvm::is_contained(slot.vars, at.var)) slot.vars.push_back(at.var);
            } else {
                has_unknown = true;
            }
        }
        slot.is_must_alias = (!has_unknown && slot.vars.size() == 1);
        if (has_unknown) {
            slot.ptr_keys.may_be_unknown = true;
            slot.alias_ptrs.may_be_unknown = true;
        }
        for (const ValueDecl* cvd : slot.vars) {
            const auto pit = st.ptr_aliases.find(cvd);
            if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                slot.ptr_keys.join_from(pit->second);
            } else {
                slot.ptr_keys.may_be_unknown = true;
            }
            const auto ait = st.alias_ptrs.find(cvd);
            if (ait != st.alias_ptrs.end() && !ait->second.targets.empty()) {
                slot.alias_ptrs.join_from(ait->second);
            } else {
                slot.alias_ptrs.may_be_unknown = true;
            }
        }
        return slot;
    }

    void transfer_iter_swap_effects(const Expr* p0,
                                    const Expr* p1,
                                    CfgState& st,
                                    bool emit_diags) {
        const MovableTargets a0 = resolve_movable_ptr_targets(p0, st);
        const MovableTargets a1 = resolve_movable_ptr_targets(p1, st);
        transfer_swap_move_states(a0, a1, st);

        const SwapPtrSlot ptr_slot0 = resolve_swap_ptr_slot_from_ptr(p0, st);
        const SwapPtrSlot ptr_slot1 = resolve_swap_ptr_slot_from_ptr(p1, st);

        llvm::SmallVector<std::pair<const ValueDecl*, TrackedKeySet>, 4> saved_ptr_aliases;
        llvm::SmallVector<std::pair<const ValueDecl*, AliasVarTargetSet>, 4> saved_alias_ptrs;
        auto temporarily_clear_ptr_slot = [&](const SwapPtrSlot& slot) {
            for (const ValueDecl* vd : slot.vars) {
                if (auto pit = st.ptr_aliases.find(vd); pit != st.ptr_aliases.end()) {
                    if (!slot.is_must_alias) {
                        saved_ptr_aliases.emplace_back(vd, std::move(pit->second));
                    }
                    st.ptr_aliases.erase(pit);
                }
                if (auto ait = st.alias_ptrs.find(vd); ait != st.alias_ptrs.end()) {
                    if (!slot.is_must_alias) {
                        saved_alias_ptrs.emplace_back(vd, std::move(ait->second));
                    }
                    st.alias_ptrs.erase(ait);
                }
            }
        };
        temporarily_clear_ptr_slot(ptr_slot0);
        temporarily_clear_ptr_slot(ptr_slot1);

        const SwapAliasSlot slot0 = resolve_swap_alias_slot(p0, st, /*is_arrow=*/true);
        const SwapAliasSlot slot1 = resolve_swap_alias_slot(p1, st, /*is_arrow=*/true);
        transfer_swap_alias_slots(slot0, slot1, st);

        const TupleVarTargets t0 = resolve_tuple_var_targets(p0, st, /*is_arrow=*/true);
        const TupleVarTargets t1 = resolve_tuple_var_targets(p1, st, /*is_arrow=*/true);
        transfer_swap_tuple_elem_aliases(t0, t1, st);

        transfer_swap_ref_lambdas(p0, p1, /*is_arrow_e0=*/true, /*is_arrow_e1=*/true, st,
                                  emit_diags);

        for (auto& entry : saved_ptr_aliases) {
            st.ptr_aliases[entry.first] = std::move(entry.second);
        }
        for (auto& entry : saved_alias_ptrs) {
            st.alias_ptrs[entry.first] = std::move(entry.second);
        }
        transfer_swap_ptr_slots(ptr_slot0, ptr_slot1, st);

        const Expr* args[2] = {p0, p1};
        if (p0 && p1) {
            const QualType elem_ty0 = extract_deref_element_type(p0->getType());
            const QualType elem_ty1 = extract_deref_element_type(p1->getType());
            const CXXRecordDecl* rd0 = elem_ty0.isNull() ? nullptr : elem_ty0->getAsCXXRecordDecl();
            const CXXRecordDecl* rd1 = elem_ty1.isNull() ? nullptr : elem_ty1->getAsCXXRecordDecl();
            if ((is_std_owning_smart_ptr_record(rd0) && is_std_owning_smart_ptr_record(rd1)) ||
                (is_std_weak_ptr_record(rd0) && is_std_weak_ptr_record(rd1))) {
                auto extract_iter_target_cks = [&](const Expr* ptr, ContainerKeyList& out,
                                                   bool& may_unk) {
                    const QualType pty = ptr->getType().getNonReferenceType().getCanonicalType();
                    if (pty->isPointerType() && !pty->isFunctionPointerType()) {
                        TrackedKeySet ptr_info;
                        extract_container_ptr_keys(ptr, st, ptr_info);
                        if (!ptr_info.keys.empty()) {
                            out = std::move(ptr_info.keys);
                            may_unk = ptr_info.may_be_unknown;
                            return;
                        }
                        extract_container_keys(ptr, st, out);
                        may_unk = out.empty() || expr_container_may_be_unknown(ptr, st);
                    } else {
                        ContainerKeyList origins;
                        extract_alias_origins(ptr, st, origins, false);
                        if (!origins.empty()) {
                            append_container_step(origins, ContainerStep::make_wildcard(false),
                                                  out);
                        }
                        may_unk = true;
                    }
                };
                ContainerKeyList cks0;
                ContainerKeyList cks1;
                bool unk0 = false;
                bool unk1 = false;
                extract_iter_target_cks(p0, cks0, unk0);
                extract_iter_target_cks(p1, cks1, unk1);
                if (is_std_weak_ptr_record(rd0)) {
                    transfer_swap_weak_ptr_pointees(cks0, unk0, cks1, unk1, st);
                } else {
                    transfer_swap_smart_ptr_pointees(cks0, unk0, cks1, unk1,
                                                     is_std_shared_ptr_record(rd0), st);
                }
            }
        }
        for (const Expr* arg : args) {
            if (!arg) continue;
            const QualType elem_ty = extract_deref_element_type(arg->getType());
            if (elem_ty.isNull() ||
                (!is_container_record_type(elem_ty) && !elem_ty->isArrayType())) {
                continue;
            }
            const QualType arg_ty = arg->getType().getNonReferenceType().getCanonicalType();
            if (arg_ty->isPointerType() && !arg_ty->isFunctionPointerType()) {
                TrackedKeySet ptr_info;
                extract_container_ptr_keys(arg, st, ptr_info);
                if (!ptr_info.keys.empty()) {
                    st.invalidate_containers(ptr_info.keys);
                } else {
                    ContainerKeyList cks;
                    extract_container_keys(arg, st, cks);
                    st.invalidate_containers(cks);
                }
            } else {
                ContainerKeyList origins;
                extract_alias_origins(arg, st, origins, false);
                if (!origins.empty()) {
                    ContainerKeyList elem_cks;
                    append_container_step(origins, ContainerStep::make_wildcard(false), elem_cks);
                    st.invalidate_containers(elem_cks);
                }
            }
        }
    }

    void check_decl_ref_use(const DeclRefExpr* dre,
                            const CfgState& st,
                            bool emit_diags,
                            bool check_alias = true,
                            bool check_uam = true) {
        if (!emit_diags || !dre) return;
        const ValueDecl* cvd = canonical_value_decl(dre->getDecl());
        if (!cvd) return;

        // Check (b): use of invalidated iterator/pointer/reference/view alias
        // (directly or via a local reference alias to an alias variable).
        if (check_alias) {
            bool invalidated_alias = false;
            const auto ait = st.aliases.find(cvd);
            if (ait != st.aliases.end() && ait->second.invalidated) {
                invalidated_alias = true;
            }
            if (!invalidated_alias) {
                const auto arit = st.alias_refs.find(cvd);
                if (arit != st.alias_refs.end()) {
                    for (const AliasTarget& target : arit->second.targets) {
                        if (const AliasInfo* info = lookup_alias_target(target, st)) {
                            if (info->invalidated) {
                                invalidated_alias = true;
                                break;
                            }
                        }
                    }
                }
            }
            if (invalidated_alias) {
                emit_diag(dre->getLocation(),
                          DiagKind::InvalidatedAlias,
                          "use of iterator, pointer, or view invalidated by container mutation",
                          dre->getSourceRange());
            }
        }

        // Check (e): use of object after std::move (direct, owning structured binding,
        // or via local reference alias / reference structured binding).
        if (check_uam) {
            bool moved = is_moved_state(st.lookup_move(cvd));
            if (!moved) {
                const auto rit = st.container_refs.find(cvd);
                if (rit != st.container_refs.end()) {
                    for (const ContainerKey& ck : rit->second.keys) {
                        if (is_trackable_movable_key(ck) &&
                            is_moved_state(st.lookup_move_key(ck))) {
                            moved = true;
                            break;
                        }
                    }
                }
            }
            if (moved) {
                emit_diag(dre->getLocation(),
                          DiagKind::UseAfterMove,
                          "use of object after std::move",
                          dre->getSourceRange());
            }
        }
    }

    void check_moved_ptr_deref(const Expr* ptr_expr,
                               SourceLocation diag_loc,
                               SourceRange diag_range,
                               const CfgState& st,
                               bool emit_diags) {
        if (!emit_diags || !ptr_expr) return;
        const MovableTargets targets = resolve_movable_ptr_targets(ptr_expr, st);
        for (const ContainerKey& target : targets.keys) {
            if (is_moved_state(st.lookup_move_key(target))) {
                emit_diag(diag_loc,
                          DiagKind::UseAfterMove,
                          "use of object after std::move",
                          diag_range);
                return;
            }
        }
    }

    bool movable_targets_all_valid(const MovableTargets& targets, const CfgState& st) const {
        if (targets.keys.empty()) return false;
        for (const ContainerKey& ck : targets.keys) {
            if (is_moved_state(st.lookup_move_key(ck))) return false;
        }
        return true;
    }

    void check_moved_subobject_use(const Expr* e,
                                   const Expr* base_expr,
                                   bool base_is_arrow,
                                   SourceLocation diag_loc,
                                   SourceRange diag_range,
                                   const CfgState& st,
                                   bool emit_diags) {
        if (!emit_diags || !e) return;
        const MovableTargets targets = resolve_movable_targets(e, st);
        if (targets.keys.empty()) return;

        MovableTargets base_targets;
        if (base_expr) {
            base_targets = base_is_arrow ? resolve_movable_ptr_targets(base_expr, st)
                                         : resolve_movable_targets(base_expr, st);
        }
        auto base_already_warned = [&](const ContainerKey& ck) {
            for (const ContainerKey& bk : base_targets.keys) {
                if (bk.steps.size() < ck.steps.size() && bk.is_prefix_of(ck) &&
                    is_moved_state(st.lookup_move_key(bk))) {
                    return true;
                }
            }
            return false;
        };

        for (const ContainerKey& ck : targets.keys) {
            if (is_moved_state(st.lookup_move_key(ck)) && !base_already_warned(ck)) {
                emit_diag(diag_loc,
                          DiagKind::UseAfterMove,
                          "use of object after std::move",
                          diag_range);
                return;
            }
        }
    }

    void check_invalidated_alias_ptr_deref(const Expr* ptr_expr,
                                           SourceLocation diag_loc,
                                           SourceRange diag_range,
                                           const CfgState& st,
                                           bool emit_diags) {
        if (!emit_diags || !ptr_expr) return;
        const AliasVarTargets targets = resolve_alias_var_ptr_targets(ptr_expr, st);
        for (const AliasTarget& target : targets.targets) {
            if (const AliasInfo* info = lookup_alias_target(target, st)) {
                if (info->invalidated) {
                    emit_diag(diag_loc,
                              DiagKind::InvalidatedAlias,
                              "use of iterator, pointer, or view invalidated by container mutation",
                              diag_range);
                    return;
                }
            }
        }
    }

    void check_invalidated_tuple_elem(const TupleVarTargets& targets,
                                      unsigned index,
                                      SourceLocation diag_loc,
                                      SourceRange diag_range,
                                      const CfgState& st,
                                      bool emit_diags) {
        if (!emit_diags || targets.vars.empty()) return;
        for (const ValueDecl* target : targets.vars) {
            const auto tit = st.tuple_elem_aliases.find(target);
            if (tit != st.tuple_elem_aliases.end()) {
                for (const TupleElementAlias& elem : tit->second) {
                    if (elem.index == index && elem.info.invalidated) {
                        emit_diag(
                            diag_loc,
                            DiagKind::InvalidatedAlias,
                            "use of iterator, pointer, or view invalidated by container mutation",
                            diag_range);
                        return;
                    }
                }
            }
            const auto trit = st.tuple_elem_alias_refs.find(target);
            if (trit != st.tuple_elem_alias_refs.end()) {
                for (const TupleElementAliasRef& elem : trit->second) {
                    if (elem.index != index) continue;
                    for (const AliasTarget& at : elem.targets.targets) {
                        if (const AliasInfo* info = lookup_alias_target(at, st)) {
                            if (info->invalidated) {
                                emit_diag(
                                    diag_loc,
                                    DiagKind::InvalidatedAlias,
                                    "use of iterator, pointer, or view invalidated by container "
                                    "mutation",
                                    diag_range);
                                return;
                            }
                        }
                    }
                }
            }
        }
    }

    void check_invalidated_exchange_result(const Expr* e,
                                           SourceLocation diag_loc,
                                           SourceRange diag_range,
                                           const CfgState& st,
                                           bool emit_diags) {
        if (!emit_diags || !e) return;
        if (expr_has_invalidated_exchange_alias(e, st, /*unwarned_only=*/true)) {
            emit_diag(diag_loc,
                      DiagKind::InvalidatedAlias,
                      "use of iterator, pointer, or view invalidated by container mutation",
                      diag_range);
        }
    }

    void check_invalidated_exchange_tuple_elem(const Expr* base,
                                               unsigned index,
                                               SourceLocation diag_loc,
                                               SourceRange diag_range,
                                               const CfgState& st,
                                               bool emit_diags) {
        if (!emit_diags || !base) return;
        if (expr_has_invalidated_exchange_tuple_elem(base, index, st)) {
            emit_diag(diag_loc,
                      DiagKind::InvalidatedAlias,
                      "use of iterator, pointer, or view invalidated by container mutation",
                      diag_range);
        }
    }

    void update_tuple_elem_for_targets(const TupleVarTargets& targets,
                                       unsigned index,
                                       QualType elem_ty,
                                       const Expr* rhs,
                                       CfgState& st) const {
        if (targets.vars.empty() || !rhs) return;
        const bool can_alias = can_hold_container_alias(elem_ty) || expr_returns_iterator(rhs);
        std::optional<AliasInfo> new_info;
        if (can_alias) {
            ContainerKeyList origins;
            extract_alias_origins(rhs, st, origins, is_non_owning_view_type(elem_ty));
            if (!origins.empty()) {
                AliasInfo info;
                info.origins = std::move(origins);
                info.invalidated = expr_has_invalidated_alias(rhs, st);
                info.is_iterator =
                    is_iterator_like_type(elem_ty) || expr_produces_iterator(rhs, st);
                new_info = std::move(info);
            }
        }
        if (targets.is_must_alias && targets.vars.size() == 1) {
            const ValueDecl* target = targets.vars[0];
            auto tit = st.tuple_elem_aliases.find(target);
            if (tit != st.tuple_elem_aliases.end()) {
                auto& elems = tit->second;
                elems.erase(std::remove_if(elems.begin(), elems.end(),
                                           [index](const TupleElementAlias& e) {
                                               return e.index == index;
                                           }),
                            elems.end());
                if (new_info) {
                    add_tuple_elem_alias(elems, index, *new_info);
                }
                if (elems.empty()) {
                    st.tuple_elem_aliases.erase(tit);
                }
            } else if (new_info) {
                TupleElementAliasList elems;
                add_tuple_elem_alias(elems, index, *new_info);
                st.tuple_elem_aliases[target] = std::move(elems);
            }
            return;
        }
        if (new_info) {
            for (const ValueDecl* target : targets.vars) {
                add_tuple_elem_alias(st.tuple_elem_aliases[target], index, *new_info);
            }
        }
    }

    void extract_tuple_rhs_extra_states(
        const Expr* rhs,
        const CfgState& st,
        llvm::SmallDenseMap<unsigned, TrackedKeySet, 2>& out_ptr_keys,
        llvm::SmallDenseMap<unsigned, AliasVarTargetSet, 2>& out_alias_ptrs,
        llvm::SmallDenseMap<unsigned, ContainerKeyList, 2>& out_container_keys) const {
        rhs = strip_transparent(rhs);
        if (!rhs) return;
        if (const auto* cast = dyn_cast<CastExpr>(rhs)) {
            switch (cast->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_DerivedToBase:
                case CK_UncheckedDerivedToBase:
                case CK_BaseToDerived:
                case CK_UserDefinedConversion:
                case CK_ConstructorConversion:
                    extract_tuple_rhs_extra_states(cast->getSubExpr(), st, out_ptr_keys,
                                                   out_alias_ptrs, out_container_keys);
                    return;
                default:
                    return;
            }
        }
        if (const auto* fcast = dyn_cast<CXXFunctionalCastExpr>(rhs)) {
            extract_tuple_rhs_extra_states(fcast->getSubExpr(), st, out_ptr_keys, out_alias_ptrs,
                                           out_container_keys);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(rhs)) {
            extract_tuple_rhs_extra_states(cond->getTrueExpr(), st, out_ptr_keys, out_alias_ptrs,
                                           out_container_keys);
            extract_tuple_rhs_extra_states(cond->getFalseExpr(), st, out_ptr_keys, out_alias_ptrs,
                                           out_container_keys);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(rhs)) {
            if (bo->getOpcode() == BO_Comma) {
                extract_tuple_rhs_extra_states(bo->getRHS(), st, out_ptr_keys, out_alias_ptrs,
                                               out_container_keys);
            }
            return;
        }
        auto record_elem_expr = [&](unsigned idx, const Expr* elem) {
            if (!elem) return;
            const QualType ety = elem->getType().getNonReferenceType().getCanonicalType();
            if (ety->isPointerType() && !ety->isFunctionPointerType()) {
                TrackedKeySet pk;
                extract_container_ptr_keys(elem, st, pk);
                if (!pk.keys.empty()) out_ptr_keys[idx].join_from(pk);
                AliasVarTargetSet ap;
                extract_alias_var_ptr_targets(elem, st, ap);
                if (!ap.targets.empty()) out_alias_ptrs[idx].join_from(ap);
            } else if (is_container_record_type(ety)) {
                ContainerKeyList cks;
                extract_container_keys(elem, st, cks);
                for (const ContainerKey& ck : cks) {
                    add_unique_container_key(out_container_keys[idx], ck);
                }
            }
        };
        if (const auto* call = dyn_cast<CallExpr>(rhs)) {
            if (is_std_identity_ref_call(call)) {
                extract_tuple_rhs_extra_states(call->getArg(0), st, out_ptr_keys, out_alias_ptrs,
                                               out_container_keys);
                return;
            }
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier()) {
                    const llvm::StringRef name = callee->getName();
                    if (name == "make_pair" || name == "make_tuple" || name == "tie" ||
                        name == "forward_as_tuple") {
                        for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                            record_elem_expr(i, call->getArg(i));
                        }
                    }
                }
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(rhs)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* parent = cd ? cd->getParent() : nullptr;
            if (ctor->getNumArgs() == 1) {
                const QualType elem0_ty = extract_tuple_type_element_type(ctor->getType(), 0);
                if ((cd && cd->isCopyOrMoveConstructor()) ||
                    (is_tuple_or_pair_type(ctor->getArg(0)->getType()) &&
                     !is_tuple_or_pair_type(elem0_ty))) {
                    extract_tuple_rhs_extra_states(ctor->getArg(0), st, out_ptr_keys,
                                                   out_alias_ptrs, out_container_keys);
                    return;
                }
            }
            if (parent && parent->isInStdNamespace() && parent->getIdentifier() &&
                (parent->getName() == "pair" || parent->getName() == "tuple")) {
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    record_elem_expr(i, ctor->getArg(i));
                }
            }
            return;
        }
        if (const auto* ile = dyn_cast<InitListExpr>(rhs)) {
            for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                record_elem_expr(i, ile->getInit(i));
            }
            return;
        }
        if (isa<DeclRefExpr>(rhs) || isa<UnaryOperator>(rhs) || isa<ArraySubscriptExpr>(rhs)) {
            TupleElementAliasRefList rhs_refs;
            extract_tuple_elem_alias_refs(rhs, st, rhs_refs);
            for (const TupleElementAliasRef& entry : rhs_refs) {
                for (const AliasTarget& at : entry.targets.targets) {
                    if (at.tuple_index || !at.var) continue;
                    const auto pit = st.ptr_aliases.find(at.var);
                    if (pit != st.ptr_aliases.end() && !pit->second.keys.empty()) {
                        out_ptr_keys[entry.index].join_from(pit->second);
                    }
                    const auto ait = st.alias_ptrs.find(at.var);
                    if (ait != st.alias_ptrs.end() && !ait->second.targets.empty()) {
                        out_alias_ptrs[entry.index].join_from(ait->second);
                    }
                }
            }
            TupleElementContainerRefList rhs_crefs;
            extract_tuple_elem_container_refs(rhs, st, rhs_crefs);
            for (const TupleElementContainerRef& entry : rhs_crefs) {
                for (const ContainerKey& ck : entry.keys.keys) {
                    add_unique_container_key(out_container_keys[entry.index], ck);
                }
            }
        }
    }

    void assign_tuple_elem_refs(const TupleElementAliasRefList& lhs_refs,
                                const Expr* rhs,
                                CfgState& st) const {
        if (lhs_refs.empty() || !rhs) return;
        // Pre-capture RHS element states before mutating any LHS targets (handles swaps like
        // `std::tie(it1, it2) = std::tie(it2, it1);`).
        TupleElementAliasList rhs_elems;
        extract_tuple_elem_aliases(rhs, st, rhs_elems);
        llvm::SmallDenseMap<unsigned, TrackedKeySet, 2> rhs_ptr_keys;
        llvm::SmallDenseMap<unsigned, AliasVarTargetSet, 2> rhs_alias_ptrs;
        llvm::SmallDenseMap<unsigned, ContainerKeyList, 2> rhs_container_keys;
        extract_tuple_rhs_extra_states(rhs, st, rhs_ptr_keys, rhs_alias_ptrs, rhs_container_keys);

        auto find_rhs_info = [&](unsigned idx, QualType dst_ty) -> std::optional<AliasInfo> {
            for (const TupleElementAlias& e : rhs_elems) {
                if (e.index == idx) return e.info;
            }
            if (is_non_owning_view_type(dst_ty)) {
                const auto ckit = rhs_container_keys.find(idx);
                if (ckit != rhs_container_keys.end() && !ckit->second.empty()) {
                    AliasInfo info;
                    info.origins = ckit->second;
                    info.invalidated = false;
                    info.is_iterator = false;
                    return info;
                }
            }
            return std::nullopt;
        };

        for (const TupleElementAliasRef& entry : lhs_refs) {
            const unsigned idx = entry.index;
            const auto pk_it = rhs_ptr_keys.find(idx);
            const auto ap_it = rhs_alias_ptrs.find(idx);
            const bool is_must =
                !entry.targets.may_be_unknown && entry.targets.targets.size() == 1;

            if (is_must) {
                const AliasTarget& target = entry.targets.targets[0];
                if (!target.tuple_index) {
                    const ValueDecl* vd = target.var;
                    const std::optional<AliasInfo> incoming = find_rhs_info(idx, vd->getType());
                    if (incoming) {
                        st.aliases[vd] = *incoming;
                    } else {
                        st.aliases.erase(vd);
                    }
                    const QualType vty = vd->getType().getNonReferenceType().getCanonicalType();
                    if (!vty.isNull() && vty->isPointerType() && !vty->isFunctionPointerType()) {
                        if (ap_it != rhs_alias_ptrs.end() && !ap_it->second.targets.empty()) {
                            st.alias_ptrs[vd] = ap_it->second;
                            st.ptr_aliases.erase(vd);
                        } else {
                            st.alias_ptrs.erase(vd);
                            if (pk_it != rhs_ptr_keys.end() && !pk_it->second.keys.empty()) {
                                st.ptr_aliases[vd] = pk_it->second;
                            } else {
                                st.ptr_aliases.erase(vd);
                            }
                        }
                    }
                } else {
                    const unsigned tidx = *target.tuple_index;
                    const QualType dst_ty =
                        extract_tuple_type_element_type(target.var->getType(), tidx);
                    const std::optional<AliasInfo> incoming = find_rhs_info(idx, dst_ty);
                    auto tit = st.tuple_elem_aliases.find(target.var);
                    if (tit != st.tuple_elem_aliases.end()) {
                        auto& elems = tit->second;
                        elems.erase(std::remove_if(elems.begin(), elems.end(),
                                                   [tidx](const TupleElementAlias& e) {
                                                       return e.index == tidx;
                                                   }),
                                    elems.end());
                        if (incoming) add_tuple_elem_alias(elems, tidx, *incoming);
                        if (elems.empty()) st.tuple_elem_aliases.erase(tit);
                    } else if (incoming) {
                        TupleElementAliasList elems;
                        add_tuple_elem_alias(elems, tidx, *incoming);
                        st.tuple_elem_aliases[target.var] = std::move(elems);
                    }
                }
                continue;
            }

            // May-alias referent set: weak-join incoming state.
            for (const AliasTarget& target : entry.targets.targets) {
                if (!target.tuple_index) {
                    const ValueDecl* vd = target.var;
                    const std::optional<AliasInfo> incoming = find_rhs_info(idx, vd->getType());
                    if (incoming) {
                        auto it = st.aliases.find(vd);
                        if (it == st.aliases.end()) {
                            st.aliases[vd] = *incoming;
                        } else {
                            it->second.join_from(*incoming);
                        }
                    }
                    const QualType vty = vd->getType().getNonReferenceType().getCanonicalType();
                    if (!vty.isNull() && vty->isPointerType() && !vty->isFunctionPointerType()) {
                        if (ap_it != rhs_alias_ptrs.end() && !ap_it->second.targets.empty()) {
                            auto ait = st.alias_ptrs.find(vd);
                            if (ait == st.alias_ptrs.end()) {
                                AliasVarTargetSet joined = ap_it->second;
                                joined.may_be_unknown = true;
                                st.alias_ptrs[vd] = std::move(joined);
                            } else {
                                ait->second.join_from(ap_it->second);
                            }
                        } else if (auto ait = st.alias_ptrs.find(vd); ait != st.alias_ptrs.end()) {
                            ait->second.may_be_unknown = true;
                        }
                        if (pk_it != rhs_ptr_keys.end() && !pk_it->second.keys.empty()) {
                            auto pit = st.ptr_aliases.find(vd);
                            if (pit == st.ptr_aliases.end()) {
                                TrackedKeySet joined = pk_it->second;
                                joined.may_be_unknown = true;
                                st.ptr_aliases[vd] = std::move(joined);
                            } else {
                                pit->second.join_from(pk_it->second);
                            }
                        } else if (auto pit = st.ptr_aliases.find(vd); pit != st.ptr_aliases.end()) {
                            pit->second.may_be_unknown = true;
                        }
                    }
                } else {
                    const QualType dst_ty =
                        extract_tuple_type_element_type(target.var->getType(), *target.tuple_index);
                    const std::optional<AliasInfo> incoming = find_rhs_info(idx, dst_ty);
                    if (incoming) {
                        add_tuple_elem_alias(st.tuple_elem_aliases[target.var], *target.tuple_index,
                                             *incoming);
                    }
                }
            }
        }
    }

    void update_whole_tuple_for_targets(const TupleVarTargets& targets,
                                        const Expr* rhs,
                                        CfgState& st) const {
        if (targets.vars.empty() || !rhs) return;
        TupleElementAliasList tuple_elems;
        extract_tuple_elem_aliases(rhs, st, tuple_elems);
        if (targets.is_must_alias && targets.vars.size() == 1) {
            const ValueDecl* target = targets.vars[0];
            const QualType tty = target->getType();
            const auto trit = st.tuple_elem_alias_refs.find(target);
            TupleElementAliasList filtered;
            for (const TupleElementAlias& entry : tuple_elems) {
                if (tuple_type_element_is_reference(tty, entry.index)) {
                    bool exact_ref = false;
                    if (trit != st.tuple_elem_alias_refs.end()) {
                        for (const TupleElementAliasRef& ref : trit->second) {
                            if (ref.index == entry.index && !ref.targets.may_be_unknown) {
                                exact_ref = true;
                                break;
                            }
                        }
                    }
                    if (exact_ref) continue;
                }
                filtered.push_back(entry);
            }
            if (!filtered.empty()) {
                st.tuple_elem_aliases[target] = std::move(filtered);
            } else {
                st.tuple_elem_aliases.erase(target);
            }
            return;
        }
        if (!tuple_elems.empty()) {
            for (const ValueDecl* target : targets.vars) {
                const QualType tty = target->getType();
                const auto trit = st.tuple_elem_alias_refs.find(target);
                auto& elems = st.tuple_elem_aliases[target];
                for (const TupleElementAlias& entry : tuple_elems) {
                    if (tuple_type_element_is_reference(tty, entry.index)) {
                        bool exact_ref = false;
                        if (trit != st.tuple_elem_alias_refs.end()) {
                            for (const TupleElementAliasRef& ref : trit->second) {
                                if (ref.index == entry.index && !ref.targets.may_be_unknown) {
                                    exact_ref = true;
                                    break;
                                }
                            }
                        }
                        if (exact_ref) continue;
                    }
                    add_tuple_elem_alias(elems, entry.index, entry.info);
                }
            }
        }
    }

    void update_alias_targets(const AliasVarTargets& dst,
                              QualType slot_ty,
                              const Expr* rhs,
                              CfgState& st) const {
        if (dst.targets.empty() || !rhs) return;
        if (dst.is_must_alias && dst.targets.size() == 1) {
            const AliasTarget& target = dst.targets[0];
            if (!target.tuple_index) {
                update_alias_for_decl(target.var, rhs, st);
            } else {
                TupleVarTargets single;
                single.vars.push_back(target.var);
                single.is_must_alias = true;
                update_tuple_elem_for_targets(single, *target.tuple_index, slot_ty, rhs, st);
            }
            return;
        }
        for (const AliasTarget& target : dst.targets) {
            if (!target.tuple_index) {
                weak_update_alias_for_decl(target.var, rhs, st);
            } else {
                TupleVarTargets weak_target;
                weak_target.vars.push_back(target.var);
                weak_target.is_must_alias = false;
                update_tuple_elem_for_targets(weak_target, *target.tuple_index, slot_ty, rhs, st);
            }
        }
    }

    bool ptr_expr_evaluates_direct_target_lvalue(const Expr* e) const {
        while (e) {
            e = strip_transparent(e);
            if (!e) return false;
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
                        return false;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    e = bo->getRHS();
                    continue;
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (call->getNumArgs() == 1) {
                    if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call)) {
                        e = call->getArg(0);
                        continue;
                    }
                    if (const FunctionDecl* callee = call->getDirectCallee()) {
                        if ((callee->isInStdNamespace() && callee->getIdentifier() &&
                             callee->getName() == "addressof") ||
                            callee->getBuiltinID() == Builtin::BI__builtin_addressof) {
                            return true;
                        }
                    }
                }
            }
            break;
        }
        if (!e) return false;
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            return uo->getOpcode() == UO_AddrOf;
        }
        return false;
    }

    void check_lvalue_without_target_checks(const Expr* e,
                                            CfgState& st,
                                            bool emit_diags,
                                            const FunctionDecl* current_fn,
                                            const llvm::DenseSet<const Stmt*>& cfg_stmts,
                                            const llvm::DenseSet<const Stmt*>& unevaluated_stmts,
                                            bool skip_uam,
                                            bool skip_invalidated_alias) {
        if (!e || st.halted()) return;
        if (unevaluated_stmts.count(e) || cfg_stmts.count(e)) return;
        e = strip_place_casts(e);
        if (!e || unevaluated_stmts.count(e) || cfg_stmts.count(e)) return;

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            const bool suppress_uam = skip_uam && !resolve_movable_targets(dre, st).keys.empty();
            const bool suppress_alias =
                skip_invalidated_alias && !resolve_alias_var_targets(dre, st).targets.empty();
            if (suppress_uam || suppress_alias) {
                check_decl_ref_use(dre, st, emit_diags, !suppress_alias, !suppress_uam);
                return;
            }
            check_and_transfer(dre, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                               false);
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (is_std_identity_ref_call(call)) {
                check_lvalue_without_target_checks(call->getArg(0), st, emit_diags, current_fn,
                                                   cfg_stmts, unevaluated_stmts, skip_uam,
                                                   skip_invalidated_alias);
                return;
            }
            if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                check_ptr_expr_without_target_checks(iter_arg, st, emit_diags, current_fn,
                                                     cfg_stmts, unevaluated_stmts, skip_uam,
                                                     skip_invalidated_alias);
                return;
            }
        }

        if (skip_invalidated_alias) {
            if (const std::optional<TupleElemAccess> access = extract_tuple_elem_access(e, st)) {
                if (is_trackable_tuple_elem_alias(*access, st) ||
                    (access->elem_is_ref && !resolve_alias_var_targets(e, st).targets.empty())) {
                    check_and_transfer(access->base_expr, st, emit_diags, current_fn, cfg_stmts,
                                       unevaluated_stmts, false);
                    if (access->is_arrow && !st.halted()) {
                        check_moved_ptr_deref(access->base_expr, e->getExprLoc(),
                                              e->getSourceRange(), st, emit_diags);
                        check_invalidated_alias_ptr_deref(access->base_expr, e->getExprLoc(),
                                                          e->getSourceRange(), st, emit_diags);
                    }
                    return;
                }
            }
        }

        if (skip_uam && !resolve_movable_targets(e, st).keys.empty()) {
            if (const auto* me = dyn_cast<MemberExpr>(e)) {
                if (me->isArrow()) {
                    check_ptr_expr_without_target_checks(me->getBase(), st, emit_diags, current_fn,
                                                         cfg_stmts, unevaluated_stmts,
                                                         /*skip_uam=*/true,
                                                         /*skip_invalidated_alias=*/false);
                    if (!st.halted()) {
                        check_invalidated_alias_ptr_deref(me->getBase(), me->getExprLoc(),
                                                          me->getSourceRange(), st, emit_diags);
                        check_invalidated_exchange_result(me->getBase(), me->getExprLoc(),
                                                          me->getSourceRange(), st, emit_diags);
                    }
                } else {
                    check_lvalue_without_target_checks(me->getBase(), st, emit_diags, current_fn,
                                                       cfg_stmts, unevaluated_stmts,
                                                       /*skip_uam=*/true,
                                                       /*skip_invalidated_alias=*/false);
                }
                return;
            }
            if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
                if (ocall->getOperator() == OO_Subscript && ocall->getNumArgs() >= 2) {
                    check_lvalue_without_target_checks(ocall->getArg(0), st, emit_diags, current_fn,
                                                       cfg_stmts, unevaluated_stmts,
                                                       /*skip_uam=*/true,
                                                       /*skip_invalidated_alias=*/false);
                    check_and_transfer(ocall->getArg(1), st, emit_diags, current_fn, cfg_stmts,
                                       unevaluated_stmts, false);
                    return;
                }
            }
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
                const CXXMethodDecl* md = mcall->getMethodDecl();
                const Expr* obj = mcall->getImplicitObjectArgument();
                const auto* mme =
                    dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                if (md && obj && md->getIdentifier() &&
                    ((md->getName() == "at" && mcall->getNumArgs() >= 1) ||
                     (md->getName() == "front" && mcall->getNumArgs() == 0))) {
                    if (mme && mme->isArrow()) {
                        check_ptr_expr_without_target_checks(obj, st, emit_diags, current_fn,
                                                             cfg_stmts, unevaluated_stmts,
                                                             /*skip_uam=*/true,
                                                             /*skip_invalidated_alias=*/false);
                    } else {
                        check_lvalue_without_target_checks(obj, st, emit_diags, current_fn,
                                                           cfg_stmts, unevaluated_stmts,
                                                           /*skip_uam=*/true,
                                                           /*skip_invalidated_alias=*/false);
                    }
                    for (unsigned i = 0; i < mcall->getNumArgs(); ++i) {
                        check_and_transfer(mcall->getArg(i), st, emit_diags, current_fn, cfg_stmts,
                                           unevaluated_stmts, false);
                    }
                    return;
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (extract_std_get_index(call).has_value() && call->getNumArgs() == 1) {
                    check_lvalue_without_target_checks(call->getArg(0), st, emit_diags, current_fn,
                                                       cfg_stmts, unevaluated_stmts,
                                                       /*skip_uam=*/true,
                                                       /*skip_invalidated_alias=*/false);
                    return;
                }
            }
        }

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            check_and_transfer(cond->getCond(), st, emit_diags, current_fn, cfg_stmts,
                               unevaluated_stmts, false);
            check_lvalue_without_target_checks(cond->getTrueExpr(), st, emit_diags, current_fn,
                                               cfg_stmts, unevaluated_stmts, skip_uam,
                                               skip_invalidated_alias);
            check_lvalue_without_target_checks(cond->getFalseExpr(), st, emit_diags, current_fn,
                                               cfg_stmts, unevaluated_stmts, skip_uam,
                                               skip_invalidated_alias);
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                check_and_transfer(bo->getLHS(), st, emit_diags, current_fn, cfg_stmts,
                                   unevaluated_stmts, false);
                check_lvalue_without_target_checks(bo->getRHS(), st, emit_diags, current_fn,
                                                   cfg_stmts, unevaluated_stmts, skip_uam,
                                                   skip_invalidated_alias);
                return;
            }
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                check_ptr_expr_without_target_checks(uo->getSubExpr(), st, emit_diags, current_fn,
                                                     cfg_stmts, unevaluated_stmts, skip_uam,
                                                     skip_invalidated_alias);
                return;
            }
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            check_ptr_expr_without_target_checks(ase->getBase(), st, emit_diags, current_fn,
                                                 cfg_stmts, unevaluated_stmts, skip_uam,
                                                 skip_invalidated_alias);
            check_and_transfer(ase->getIdx(), st, emit_diags, current_fn, cfg_stmts,
                               unevaluated_stmts, false);
            return;
        }

        check_and_transfer(e, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts, false);
    }

    void check_ptr_expr_without_target_checks(const Expr* e,
                                              CfgState& st,
                                              bool emit_diags,
                                              const FunctionDecl* current_fn,
                                              const llvm::DenseSet<const Stmt*>& cfg_stmts,
                                              const llvm::DenseSet<const Stmt*>& unevaluated_stmts,
                                              bool skip_uam,
                                              bool skip_invalidated_alias) {
        if (!e || st.halted()) return;
        while (e) {
            if (unevaluated_stmts.count(e) || cfg_stmts.count(e)) return;
            e = strip_transparent(e);
            if (!e || unevaluated_stmts.count(e) || cfg_stmts.count(e)) return;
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
                        break;
                }
            }
            break;
        }
        if (!e) return;

        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            check_and_transfer(cond->getCond(), st, emit_diags, current_fn, cfg_stmts,
                               unevaluated_stmts, false);
            check_ptr_expr_without_target_checks(cond->getTrueExpr(), st, emit_diags, current_fn,
                                                 cfg_stmts, unevaluated_stmts, skip_uam,
                                                 skip_invalidated_alias);
            check_ptr_expr_without_target_checks(cond->getFalseExpr(), st, emit_diags, current_fn,
                                                 cfg_stmts, unevaluated_stmts, skip_uam,
                                                 skip_invalidated_alias);
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                check_and_transfer(bo->getLHS(), st, emit_diags, current_fn, cfg_stmts,
                                   unevaluated_stmts, false);
                check_ptr_expr_without_target_checks(bo->getRHS(), st, emit_diags, current_fn,
                                                     cfg_stmts, unevaluated_stmts, skip_uam,
                                                     skip_invalidated_alias);
                return;
            }
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_AddrOf) {
                check_lvalue_without_target_checks(uo->getSubExpr(), st, emit_diags, current_fn,
                                                   cfg_stmts, unevaluated_stmts, skip_uam,
                                                   skip_invalidated_alias);
                return;
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (call->getNumArgs() == 1) {
                if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call)) {
                    check_ptr_expr_without_target_checks(call->getArg(0), st, emit_diags,
                                                         current_fn, cfg_stmts, unevaluated_stmts,
                                                         skip_uam, skip_invalidated_alias);
                    return;
                }
                if (const FunctionDecl* callee = call->getDirectCallee()) {
                    const bool is_addressof =
                        (callee->isInStdNamespace() && callee->getIdentifier() &&
                         callee->getName() == "addressof") ||
                        callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                    if (is_addressof) {
                        check_lvalue_without_target_checks(call->getArg(0), st, emit_diags,
                                                           current_fn, cfg_stmts, unevaluated_stmts,
                                                           skip_uam, skip_invalidated_alias);
                        return;
                    }
                }
            }
        }

        check_and_transfer(e, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts, false);
    }

    void handle_assignment(const Expr* lhs,
                           const Expr* rhs,
                           const CXXMethodDecl* assign_md,
                           CfgState& st,
                           bool emit_diags,
                           const FunctionDecl* current_fn,
                           const llvm::DenseSet<const Stmt*>& cfg_stmts,
                           const llvm::DenseSet<const Stmt*>& unevaluated_stmts,
                           bool is_arrow_lhs = false) {
        const VarDecl* lhs_vd = is_arrow_lhs ? nullptr : extract_direct_local_var(lhs);
        const bool lhs_is_ref = lhs_vd && lhs_vd->getType()->isReferenceType();
        QualType lhs_obj_ty;
        if (lhs) {
            lhs_obj_ty = lhs->getType().getNonReferenceType().getCanonicalType();
            if (is_arrow_lhs && !lhs_obj_ty.isNull() && lhs_obj_ty->isPointerType()) {
                lhs_obj_ty = lhs_obj_ty->getPointeeType().getNonReferenceType().getCanonicalType();
            }
        }
        const bool lhs_is_non_owning_proxy = is_non_owning_element_proxy_type(lhs_obj_ty);

        // Assigning to a non-owning element proxy (e.g. `std::vector<bool>::reference` via
        // `bit = false` or `bit = bit2`) writes through the proxy to the referenced container
        // element without rebinding the proxy itself. Both RHS and LHS must be checked for
        // invalidated aliases, and LHS retains its existing container origin.
        if (lhs_is_non_owning_proxy) {
            check_and_transfer(rhs, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                               false);
            if (st.halted()) return;
            check_and_transfer(lhs, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                               false);
            if (is_arrow_lhs && !st.halted()) {
                check_invalidated_alias_ptr_deref(lhs, lhs->getExprLoc(), lhs->getSourceRange(), st,
                                                  emit_diags);
            }
            return;
        }

        // In C++17+, RHS is sequenced before LHS in assignment expressions (`m[k] = *it`
        // reads `*it` before `m[k]` inserts). Evaluate RHS first, then LHS.
        // Taking the address of a moved-from or invalidated local variable solely to store it
        // into a tracked local pointer variable (`pp = &p;`, `pit = &it;`) does not read the
        // pointee's value; subsequent dereferences of the pointer are checked instead.
        const bool lhs_is_tracked_ptr_slot =
            (!is_arrow_lhs && !lhs_obj_ty.isNull() && lhs_obj_ty->isPointerType() &&
             !lhs_obj_ty->isFunctionPointerType()) &&
            ((lhs_vd && !lhs_is_ref) || !resolve_alias_var_targets(lhs, st).targets.empty());
        if (lhs_is_tracked_ptr_slot) {
            const bool skip_rhs_uam = !resolve_movable_ptr_targets(rhs, st).keys.empty();
            const bool skip_rhs_alias = !resolve_alias_var_ptr_targets(rhs, st).targets.empty();
            if (skip_rhs_uam || skip_rhs_alias) {
                check_ptr_expr_without_target_checks(rhs, st, emit_diags, current_fn, cfg_stmts,
                                                     unevaluated_stmts, skip_rhs_uam,
                                                     skip_rhs_alias);
            } else {
                check_and_transfer(rhs, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
            }
        } else {
            check_and_transfer(rhs, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                               false);
        }
        if (st.halted()) return;

        const MovableTargets lhs_movable =
            is_arrow_lhs ? resolve_movable_ptr_targets(lhs, st) : resolve_movable_targets(lhs, st);
        const AliasVarTargets lhs_alias =
            is_arrow_lhs ? resolve_alias_var_ptr_targets(lhs, st)
                         : resolve_alias_var_targets(lhs, st);
        const std::optional<TupleElemAccess> lhs_tuple_elem =
            is_arrow_lhs ? std::nullopt : extract_tuple_elem_access(lhs, st);

        // If LHS is an invalidated element alias (e.g. `int& r = v[0]; r = 5;`) or complex lvalue
        // (e.g. `s.field = 5;`, `*up = ...`), writing through it IS a use of the LHS.
        // Exception: overwriting a movable local variable, a local alias variable, or an element
        // of a tracked local pair/tuple variable (e.g. `result.first = m.begin();`,
        // `std::get<0>(result) = m.begin();`) overwrites the slot rather than reading its old
        // invalidated/moved value.
        const bool skip_lhs_uam = !lhs_movable.keys.empty();
        const bool skip_lhs_alias = !lhs_alias.targets.empty();
        if (is_arrow_lhs) {
            if (skip_lhs_uam || skip_lhs_alias) {
                check_ptr_expr_without_target_checks(lhs, st, emit_diags, current_fn, cfg_stmts,
                                                     unevaluated_stmts, skip_lhs_uam,
                                                     skip_lhs_alias);
            } else {
                check_and_transfer(lhs, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
            }
        } else if (!lhs_vd) {
            if (skip_lhs_uam || skip_lhs_alias) {
                check_lvalue_without_target_checks(lhs, st, emit_diags, current_fn, cfg_stmts,
                                                   unevaluated_stmts, skip_lhs_uam,
                                                   skip_lhs_alias);
            } else if (lhs_tuple_elem && !lhs_tuple_elem->elem_is_ref &&
                       !lhs_tuple_elem->targets.vars.empty()) {
                check_and_transfer(lhs_tuple_elem->base_expr, st, emit_diags, current_fn,
                                   cfg_stmts, unevaluated_stmts, false);
                if (lhs_tuple_elem->is_arrow && !st.halted()) {
                    check_moved_ptr_deref(lhs_tuple_elem->base_expr, lhs->getExprLoc(),
                                          lhs->getSourceRange(), st, emit_diags);
                    check_invalidated_alias_ptr_deref(lhs_tuple_elem->base_expr, lhs->getExprLoc(),
                                                      lhs->getSourceRange(), st, emit_diags);
                }
            } else {
                check_and_transfer(lhs, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
            }
        } else if (lhs_is_ref && !lhs_movable.is_direct_or_ref && !lhs_alias.is_direct_or_ref) {
            check_and_transfer(lhs, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                               false);
        }
        if (st.halted()) return;

        // Check (c): escaping lambda assigned to global/static/member/out-param, untracked
        // std::function target, or SAFECPP_ASYNC_RETAINED operator=.
        // Direct or aliased local std::function / move_only_function / copyable_function
        // variables are tracked flow-sensitively in `st.ref_lambdas` and checked at escape points.
        const CallbackSlotTargetSet lhs_cb =
            is_arrow_lhs ? resolve_callback_ptr_targets(lhs, st)
                         : resolve_callback_targets(lhs, st);
        const bool tracks_lhs_ref_lambda = !lhs_cb.targets.empty() && !lhs_cb.may_be_unknown;
        if (lhs_cb.may_escape) {
            check_escaping_lambda_expr(rhs, st, emit_diags);
        }
        if (assign_md &&
            ((!tracks_lhs_ref_lambda && is_std_function_record(assign_md->getParent())) ||
             param_has_async_retained(
                 assign_md, assign_md->isExplicitObjectMemberFunction() ? 1u : 0u))) {
            check_escaping_lambda_expr(rhs, st, emit_diags);
        }

        // Check (b)/(e): move-assignment consumes rvalue move/forward expressions on RHS.
        const unsigned assign_rhs_pidx =
            (assign_md && assign_md->isExplicitObjectMemberFunction()) ? 1u : 0u;
        if (assign_md &&
            (assign_md->isMoveAssignmentOperator() ||
             (assign_md->getNumParams() > assign_rhs_pidx &&
              assign_md->getParamDecl(assign_rhs_pidx)->getType()->isRValueReferenceType() &&
              !assign_md->getParamDecl(assign_rhs_pidx)
                   ->getType()
                   .getNonReferenceType()
                   .isConstQualified()))) {
            consume_moved_expr(rhs, st);
        }

        // Check (b): container or enclosing-struct operator= invalidates aliases of LHS container(s).
        const QualType lhs_ty =
            lhs ? lhs->getType().getNonReferenceType().getCanonicalType() : QualType();
        const bool lhs_is_record_obj =
            !lhs_ty.isNull() && lhs_ty->isRecordType() && !is_non_owning_view_type(lhs_ty) &&
            !is_non_owning_element_proxy_type(lhs_ty) && !is_iterator_like_type(lhs_ty);
        if (assign_md || lhs_is_record_obj) {
            ContainerKeyList lhs_cks;
            extract_container_keys(lhs, st, lhs_cks);
            st.invalidate_containers(lhs_cks);
            const CXXRecordDecl* lhs_recv_rd = unwrapped_receiver_record(lhs, is_arrow_lhs);
            if (is_std_owning_smart_ptr_record(lhs_recv_rd)) {
                handle_smart_ptr_assignment(lhs, rhs, assign_md, lhs_cks, is_arrow_lhs,
                                            is_std_shared_ptr_record(lhs_recv_rd), st);
            } else if (is_std_weak_ptr_record(lhs_recv_rd)) {
                handle_weak_ptr_assignment(lhs, rhs, assign_md, lhs_cks, st);
            } else if (lhs_is_record_obj) {
                handle_container_smart_ptr_assignment(lhs, rhs, assign_md, lhs_cks, lhs_recv_rd,
                                                      st);
                const bool lhs_may_unk = expr_container_may_be_unknown(lhs, st);
                const Expr* rhs_src = strip_smart_ptr_value_wrappers(rhs);
                if (const auto* sc = dyn_cast_or_null<CallExpr>(rhs_src)) {
                    if (sc->getNumArgs() == 1 && is_std_identity_ref_call(sc)) {
                        rhs_src = strip_smart_ptr_value_wrappers(sc->getArg(0));
                    }
                }
                ContainerKeyList rhs_cks;
                if (rhs_src && !isa<InitListExpr>(rhs_src) &&
                    !isa<CXXStdInitializerListExpr>(rhs_src) &&
                    !isa<CXXConstructExpr>(rhs_src)) {
                    extract_container_keys(rhs_src, st, rhs_cks);
                }
                const bool rhs_may_unk = rhs_src ? expr_container_may_be_unknown(rhs_src, st)
                                                 : false;
                if (!(!lhs_may_unk && !rhs_may_unk &&
                      is_same_single_exact_container(lhs_cks, rhs_cks))) {
                    const bool is_move_assign =
                        (assign_md &&
                         (assign_md->isMoveAssignmentOperator() ||
                          (assign_md->getNumParams() > assign_rhs_pidx &&
                           assign_md->getParamDecl(assign_rhs_pidx)
                               ->getType()
                               ->isRValueReferenceType() &&
                           !assign_md->getParamDecl(assign_rhs_pidx)
                                ->getType()
                                .getNonReferenceType()
                                .isConstQualified()))) ||
                        (rhs && !rhs->isLValue());
                    clear_container_elem_weak_ptrs(lhs_cks, lhs_may_unk, /*whole_container=*/true,
                                                   st);
                    if (!rhs_cks.empty()) {
                        relocate_weak_ptr_subtrees(rhs_cks, rhs_may_unk, lhs_cks, lhs_may_unk,
                                                   is_move_assign, st);
                    }
                }
            }
        }

        // Reassigning a movable local variable (directly or via a must-alias reference/pointer)
        // restores MoveState; direct or aliased local alias variables refresh alias bindings.
        if (lhs_movable.is_must_alias && lhs_movable.keys.size() == 1) {
            st.set_move_key(lhs_movable.keys[0], MoveState::Valid);
        }
        TupleElementCallbackRefList lhs_tuple_cb_refs;
        if (lhs_alias.targets.empty() && !lhs_tuple_elem) {
            extract_tuple_elem_callback_refs_from_base(lhs, is_arrow_lhs, st, lhs_tuple_cb_refs);
        }
        if (!lhs_tuple_cb_refs.empty()) {
            assign_tuple_elem_callback_refs(lhs_tuple_cb_refs, rhs, st, emit_diags);
        }
        if (!lhs_cb.targets.empty()) {
            if (!lhs_tuple_cb_refs.empty()) {
                // Keep non-reference tuple elements updated without caching stale snapshots for
                // reference elements handled by `assign_tuple_elem_callback_refs`.
                CaptureStateTree rhs_tree =
                    rhs ? extract_expr_capture_tree(rhs, st) : CaptureStateTree{};
                for (const TupleElementCallbackRef& entry : lhs_tuple_cb_refs) {
                    if (!entry.targets.may_be_unknown) {
                        rhs_tree.overwrite_prefix(CaptureElemPath{entry.index}, CaptureStateTree{});
                    }
                }
                if (lhs_cb.is_must_alias()) {
                    overwrite_slot_capture_tree(lhs_cb.targets[0], rhs_tree, st);
                } else {
                    for (const CallbackSlotTarget& slot : lhs_cb.targets) {
                        weak_join_slot_capture_tree(slot, rhs_tree, st);
                    }
                }
            } else {
                update_ref_lambda_for_targets(lhs_cb, rhs, st);
            }
        }
        // Whole-tuple assignment into a tuple with reference-valued elements (e.g.
        // `refs = std::make_tuple(b.begin())` or `std::tie(it, ok) = m.emplace(...)`)
        // assigns through each reference element to its underlying referent without rebinding
        // the tuple's references.
        TupleElementAliasRefList lhs_tuple_alias_refs;
        if (lhs_alias.targets.empty() && !lhs_tuple_elem) {
            extract_tuple_elem_alias_refs_from_base(lhs, is_arrow_lhs, st, lhs_tuple_alias_refs);
        }
        if (!lhs_tuple_alias_refs.empty()) {
            assign_tuple_elem_refs(lhs_tuple_alias_refs, rhs, st);
            const TupleVarTargets lhs_tuple_vars =
                resolve_tuple_var_targets(lhs, st, is_arrow_lhs);
            if (!lhs_tuple_vars.vars.empty()) {
                update_whole_tuple_for_targets(lhs_tuple_vars, rhs, st);
            }
        } else if (lhs_vd && !lhs_is_ref) {
            update_alias_for_decl(lhs_vd, rhs, st);
        } else if (!lhs_alias.targets.empty()) {
            QualType lhs_slot_ty;
            if (lhs) {
                QualType lty = lhs->getType().getNonReferenceType();
                if (is_arrow_lhs && !lty.isNull() && lty->isPointerType()) {
                    lty = lty->getPointeeType().getNonReferenceType();
                }
                lhs_slot_ty = lty;
            }
            update_alias_targets(lhs_alias, lhs_slot_ty, rhs, st);
        } else if (lhs_tuple_elem && !lhs_tuple_elem->elem_is_ref &&
                   !lhs_tuple_elem->targets.vars.empty()) {
            update_tuple_elem_for_targets(lhs_tuple_elem->targets, lhs_tuple_elem->index,
                                          lhs_tuple_elem->elem_type, rhs, st);
        } else {
            const TupleVarTargets lhs_tuple_vars =
                resolve_tuple_var_targets(lhs, st, is_arrow_lhs);
            if (!lhs_tuple_vars.vars.empty()) {
                update_whole_tuple_for_targets(lhs_tuple_vars, rhs, st);
            }
        }
    }

    void check_call_arg_with_out_param(const FunctionDecl* callee,
                                       unsigned param_idx,
                                       const Expr* arg,
                                       CfgState& st,
                                       bool emit_diags,
                                       const FunctionDecl* current_fn,
                                       const llvm::DenseSet<const Stmt*>& cfg_stmts,
                                       const llvm::DenseSet<const Stmt*>& unevaluated_stmts) {
        if (callee && param_is_out_param(callee, param_idx)) {
            const ParmVarDecl* param =
                (param_idx < callee->getNumParams()) ? callee->getParamDecl(param_idx) : nullptr;
            const bool param_is_ptr =
                param && param->getType().getCanonicalType()->isPointerType();
            if (param_is_ptr) {
                if (!resolve_movable_ptr_targets(arg, st).keys.empty()) {
                    check_ptr_expr_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                         unevaluated_stmts, /*skip_uam=*/true,
                                                         /*skip_invalidated_alias=*/false);
                    return;
                }
            } else if (!resolve_movable_targets(arg, st).keys.empty()) {
                check_lvalue_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                   unevaluated_stmts, /*skip_uam=*/true,
                                                   /*skip_invalidated_alias=*/false);
                return;
            }
        }
        check_and_transfer(arg, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts, false);
    }

    void apply_out_param_effect(const FunctionDecl* callee,
                                unsigned param_idx,
                                const Expr* arg,
                                CfgState& st) const {
        if (!callee || !arg || !param_is_out_param(callee, param_idx)) return;
        const ParmVarDecl* param =
            (param_idx < callee->getNumParams()) ? callee->getParamDecl(param_idx) : nullptr;
        if (!param) return;
        const QualType param_canon = param->getType().getCanonicalType();
        const bool param_is_ptr = param_canon->isPointerType();

        // Restore MoveState::Valid when the out-param must-aliases a single movable local variable.
        const MovableTargets out_movable =
            param_is_ptr ? resolve_movable_ptr_targets(arg, st)
                         : resolve_movable_targets(arg, st);
        if (out_movable.is_must_alias && out_movable.keys.size() == 1) {
            st.set_move_key(out_movable.keys[0], MoveState::Valid);
        }

        // Overwriting a container / record object via an out-param invalidates derived aliases.
        const QualType target_ty =
            param_is_ptr ? param_canon->getPointeeType().getCanonicalType()
                         : param->getType().getNonReferenceType().getCanonicalType();
        if (!target_ty.isNull() && target_ty->isRecordType() &&
            !is_non_owning_view_type(target_ty) && !is_non_owning_element_proxy_type(target_ty) &&
            !is_iterator_like_type(target_ty)) {
            ContainerKeyList out_cks;
            bool out_may_unknown = false;
            if (param_is_ptr) {
                TrackedKeySet ptr_keys;
                extract_container_ptr_keys(arg, st, ptr_keys);
                out_cks = std::move(ptr_keys.keys);
                out_may_unknown = ptr_keys.may_be_unknown;
            } else {
                extract_container_keys(arg, st, out_cks);
                out_may_unknown = expr_container_may_be_unknown(arg, st);
            }
            st.invalidate_containers(out_cks);
            const CXXRecordDecl* target_rd = target_ty->getAsCXXRecordDecl();
            if (is_std_owning_smart_ptr_record(target_rd)) {
                const bool is_shared = is_std_shared_ptr_record(target_rd);
                ContainerKeyList old_pointees;
                resolve_smart_ptr_pointee_keys(out_cks, st, old_pointees);
                SmartPtrPointeeState fresh =
                    SmartPtrPointeeState::make_single(make_alloc_site_key(arg), is_shared);
                fresh.may_be_unknown = true;
                assign_smart_ptr_owners(out_cks, out_may_unknown, fresh, st);
                const bool out_strong = is_exact_single_container_key(out_cks) && !out_may_unknown;
                const ContainerKeyList empty_excl;
                invalidate_smart_ptr_pointees(old_pointees, is_shared,
                                              out_strong ? empty_excl : out_cks, st);
            } else if (is_std_weak_ptr_record(target_rd)) {
                SmartPtrPointeeState unk_wp = SmartPtrPointeeState::make_empty(/*shared=*/true);
                unk_wp.may_be_unknown = true;
                assign_weak_ptr_owners(out_cks, out_may_unknown, unk_wp, st);
            } else {
                destroy_container_elem_smart_ptrs(out_cks, out_may_unknown, target_rd,
                                                  /*whole_container=*/true, st);
                clear_container_elem_weak_ptrs(out_cks, out_may_unknown, /*whole_container=*/true,
                                               st);
            }
        }
    }

    void invalidate_mut_ptr_ref_arg(const ParmVarDecl* param,
                                    const Expr* arg,
                                    CfgState& st) const {
        if (!param || !arg) return;
        if (param->getType()->isLValueReferenceType() &&
            !param->getType().getNonReferenceType().isConstQualified()) {
            if (const VarDecl* arg_vd = extract_direct_local_var(arg)) {
                if (!arg_vd->getType()->isReferenceType() &&
                    arg_vd->getType()->isPointerType()) {
                    st.ptr_aliases.erase(arg_vd);
                    st.alias_ptrs.erase(arg_vd);
                }
            }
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
                st.erase_move_tree(ex_vd);
                if (is_trackable_movable_decl(ex_vd)) {
                    st.move_states[ex_vd] = MoveState::Valid;
                }
                st.aliases.erase(ex_vd);
                st.tuple_elem_aliases.erase(ex_vd);
                st.tuple_elem_alias_refs.erase(ex_vd);
                st.tuple_elem_container_refs.erase(ex_vd);
                st.alias_refs.erase(ex_vd);
                st.alias_ptrs.erase(ex_vd);
                st.container_refs.erase(ex_vd);
                st.ptr_aliases.erase(ex_vd);
                st.erase_capture_state(ex_vd);
            }
            return;
        }

        if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(s)) {
            if (const Expr* sub = bte->getSubExpr()) {
                check_and_transfer(sub, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
            }
            if (!st.halted() && cfg_temp_dtor_exprs.count(bte)) {
                record_temp_smart_ptr_binding(bte, st);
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
            if (!st.halted() && discarded_smart_ptr_exprs.count(le) &&
                !cfg_temp_dtor_subexprs.count(le)) {
                destroy_temporary_lambda_smart_ptrs(le, st);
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

        if (const auto* me = dyn_cast<MemberExpr>(s)) {
            const MovableTargets me_movable = resolve_movable_targets(me, st);
            const bool skip_base_uam = movable_targets_all_valid(me_movable, st);
            if (skip_base_uam) {
                if (me->isArrow()) {
                    check_ptr_expr_without_target_checks(me->getBase(), st, emit_diags, current_fn,
                                                         cfg_stmts, unevaluated_stmts,
                                                         /*skip_uam=*/true,
                                                         /*skip_invalidated_alias=*/false);
                } else {
                    check_lvalue_without_target_checks(me->getBase(), st, emit_diags, current_fn,
                                                       cfg_stmts, unevaluated_stmts,
                                                       /*skip_uam=*/true,
                                                       /*skip_invalidated_alias=*/false);
                }
            } else {
                check_and_transfer(me->getBase(), st, emit_diags, current_fn, cfg_stmts,
                                   unevaluated_stmts, false);
            }
            if (!st.halted()) {
                if (me->isArrow()) {
                    if (!skip_base_uam) {
                        check_moved_ptr_deref(me->getBase(), me->getExprLoc(), me->getSourceRange(),
                                              st, emit_diags);
                    }
                    check_invalidated_alias_ptr_deref(me->getBase(), me->getExprLoc(),
                                                      me->getSourceRange(), st, emit_diags);
                    check_invalidated_exchange_result(me->getBase(), me->getExprLoc(),
                                                      me->getSourceRange(), st, emit_diags);
                }
                if (!skip_base_uam) {
                    check_moved_subobject_use(me, me->getBase(), me->isArrow(), me->getMemberLoc(),
                                              me->getSourceRange(), st, emit_diags);
                }
                if (const std::optional<TupleElemAccess> access =
                        extract_tuple_elem_access(me, st)) {
                    check_invalidated_tuple_elem(access->targets, access->index,
                                                 me->getMemberLoc(), me->getSourceRange(), st,
                                                 emit_diags);
                } else if (!me->isArrow()) {
                    if (const std::optional<unsigned> fidx = extract_member_tuple_index(me)) {
                        check_invalidated_exchange_tuple_elem(me->getBase(), *fidx,
                                                              me->getMemberLoc(),
                                                              me->getSourceRange(), st, emit_diags);
                    }
                }
            }
            return;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(s)) {
            const Expr* arr_base = unwrap_array_decay(ase->getBase());
            const MovableTargets ase_movable =
                arr_base ? resolve_movable_targets(ase, st) : MovableTargets{};
            const bool skip_base_uam = arr_base && movable_targets_all_valid(ase_movable, st);
            if (skip_base_uam) {
                check_lvalue_without_target_checks(arr_base, st, emit_diags, current_fn, cfg_stmts,
                                                   unevaluated_stmts, /*skip_uam=*/true,
                                                   /*skip_invalidated_alias=*/false);
            } else {
                check_and_transfer(ase->getBase(), st, emit_diags, current_fn, cfg_stmts,
                                   unevaluated_stmts, false);
            }
            check_and_transfer(ase->getIdx(), st, emit_diags, current_fn, cfg_stmts,
                               unevaluated_stmts, false);
            if (!st.halted()) {
                if (arr_base) {
                    if (!skip_base_uam) {
                        check_moved_subobject_use(ase, arr_base, /*base_is_arrow=*/false,
                                                  ase->getExprLoc(), ase->getSourceRange(), st,
                                                  emit_diags);
                    }
                } else {
                    check_moved_ptr_deref(ase->getBase(), ase->getExprLoc(), ase->getSourceRange(),
                                          st, emit_diags);
                }
                check_invalidated_alias_ptr_deref(ase->getBase(), ase->getExprLoc(),
                                                  ase->getSourceRange(), st, emit_diags);
                check_invalidated_exchange_result(ase->getBase(), ase->getExprLoc(),
                                                  ase->getSourceRange(), st, emit_diags);
            }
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
                        st.alias_ptrs.erase(lhs_vd);
                    }
                }
            }
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(s)) {
            check_and_transfer(uo->getSubExpr(), st, emit_diags, current_fn, cfg_stmts,
                               unevaluated_stmts, false);
            if (!st.halted()) {
                if (uo->getOpcode() == UO_Deref) {
                    check_moved_ptr_deref(uo->getSubExpr(), uo->getOperatorLoc(),
                                          uo->getSourceRange(), st, emit_diags);
                    check_invalidated_alias_ptr_deref(uo->getSubExpr(), uo->getOperatorLoc(),
                                                      uo->getSourceRange(), st, emit_diags);
                    check_invalidated_exchange_result(uo->getSubExpr(), uo->getOperatorLoc(),
                                                      uo->getSourceRange(), st, emit_diags);
                } else if (uo->isIncrementDecrementOp()) {
                    if (const VarDecl* sub_vd = extract_direct_local_var(uo->getSubExpr())) {
                        if (!sub_vd->getType()->isReferenceType()) {
                            st.ptr_aliases.erase(sub_vd);
                            st.alias_ptrs.erase(sub_vd);
                        }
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
                    const QualType vty = vd->getType();
                    if (vty->isReferenceType()) {
                        const bool skip_uam = !resolve_movable_targets(init, st).keys.empty();
                        const bool skip_alias = !resolve_alias_var_targets(init, st).targets.empty();
                        if (skip_uam || skip_alias) {
                            check_lvalue_without_target_checks(init, st, emit_diags, current_fn,
                                                               cfg_stmts, unevaluated_stmts,
                                                               skip_uam, skip_alias);
                        } else {
                            check_and_transfer(init, st, emit_diags, current_fn, cfg_stmts,
                                               unevaluated_stmts, false);
                        }
                    } else if (vty->isPointerType() && !vty->isFunctionPointerType()) {
                        const bool skip_uam = !resolve_movable_ptr_targets(init, st).keys.empty();
                        const bool skip_alias =
                            !resolve_alias_var_ptr_targets(init, st).targets.empty();
                        if (skip_uam || skip_alias) {
                            check_ptr_expr_without_target_checks(init, st, emit_diags, current_fn,
                                                                 cfg_stmts, unevaluated_stmts,
                                                                 skip_uam, skip_alias);
                        } else {
                            check_and_transfer(init, st, emit_diags, current_fn, cfg_stmts,
                                               unevaluated_stmts, false);
                        }
                    } else {
                        check_and_transfer(init, st, emit_diags, current_fn, cfg_stmts,
                                           unevaluated_stmts, false);
                    }
                    if (st.halted()) return;
                }

                // Check (c): static local initialized with ref/this-capturing lambda escapes.
                if (vd->hasGlobalStorage() && init) {
                    check_escaping_lambda_expr(init, st, emit_diags);
                }

                if (const auto* dd = dyn_cast<DecompositionDecl>(vd)) {
                    if (init) {
                        update_alias_for_decomposition(dd, init, st);
                    }
                    update_ref_lambda_for_decomposition(dd, init, st);
                    update_move_for_decomposition(dd, st);
                    update_smart_ptr_for_decomposition(dd, init, st);
                    continue;
                }

                const VarDecl* cvd = canonical_var_decl(vd);
                st.erase_move_tree(cvd);
                if (is_trackable_movable_decl(cvd)) {
                    st.move_states[cvd] = MoveState::Valid;
                }
                if (init) {
                    update_alias_for_decl(cvd, init, st);
                    update_ref_lambda_for_var(cvd, init, st);
                } else {
                    st.aliases.erase(cvd);
                    st.tuple_elem_aliases.erase(cvd);
                    st.tuple_elem_alias_refs.erase(cvd);
                    st.tuple_elem_container_refs.erase(cvd);
                    st.alias_refs.erase(cvd);
                    st.alias_ptrs.erase(cvd);
                    st.container_refs.erase(cvd);
                    st.ptr_aliases.erase(cvd);
                    st.erase_capture_state(cvd);
                }
                update_smart_ptr_for_decl(cvd, init, st);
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

        if (const auto* aile = dyn_cast<ArrayInitLoopExpr>(s)) {
            if (const OpaqueValueExpr* common = aile->getCommonExpr()) {
                if (const Expr* src = common->getSourceExpr()) {
                    check_and_transfer(src, st, emit_diags, current_fn, cfg_stmts,
                                       unevaluated_stmts, false);
                }
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            const CXXRecordDecl* rd = cd ? cd->getParent() : nullptr;
            const bool is_std_tuple_or_pair_ctor =
                rd && rd->isInStdNamespace() && rd->getIdentifier() &&
                (rd->getName() == "pair" || rd->getName() == "tuple");

            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const Expr* arg = ctor->getArg(i);
                if (is_std_tuple_or_pair_ctor && arg && arg->isGLValue() &&
                    tuple_type_element_is_reference(ctor->getType(), i) &&
                    !resolve_alias_var_targets(arg, st).targets.empty()) {
                    check_lvalue_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                       unevaluated_stmts, /*skip_uam=*/false,
                                                       /*skip_invalidated_alias=*/true);
                    continue;
                }
                check_call_arg_with_out_param(cd, i, arg, st, emit_diags, current_fn, cfg_stmts,
                                              unevaluated_stmts);
            }
            if (st.halted()) return;

            // Check (c): std::thread / std::jthread / std::function / SAFECPP_ASYNC_RETAINED ctor.
            // Skip synthesized per-element copies inside `ArrayInitLoopExpr` (e.g.
            // `auto [cb, ok] = c_arr;`) so capture state is tracked per-element on the bindings
            // rather than firing conservatively on the whole array copy.
            auto is_array_init_loop_elem_expr = [](const Expr* e) {
                e = strip_place_casts(e);
                while (const auto* ase = dyn_cast_or_null<ArraySubscriptExpr>(e)) {
                    if (isa_and_nonnull<ArrayInitIndexExpr>(strip_place_casts(ase->getIdx()))) {
                        return true;
                    }
                    const Expr* base = unwrap_array_decay(ase->getBase());
                    e = strip_place_casts(base ? base : ase->getBase());
                }
                return false;
            };
            const bool is_escape_ctor =
                rd && (is_std_thread_record(rd) ||
                       (is_std_function_record(rd) &&
                        !(ctor->getNumArgs() >= 1 &&
                          is_array_init_loop_elem_expr(ctor->getArg(0)))));
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const Expr* arg = ctor->getArg(i);
                if (is_escape_ctor || (cd && param_has_async_retained(cd, i))) {
                    check_escaping_lambda_expr(arg, st, emit_diags);
                }
            }

            // Check (b)/(e): move-constructor or constructor parameter taking non-const T&&,
            // and SAFECPP_OUT_PARAM restoration / container invalidation.
            if (cd) {
                for (unsigned i = 0; i < ctor->getNumArgs() && i < cd->getNumParams(); ++i) {
                    const ParmVarDecl* param = cd->getParamDecl(i);
                    const bool consumes =
                        (cd->isMoveConstructor() && i == 0) ||
                        (param && param->getType()->isRValueReferenceType() &&
                         !param->getType().getNonReferenceType().isConstQualified());
                    if (consumes) {
                        consume_moved_expr(ctor->getArg(i), st);
                        if (!is_std_owning_smart_ptr_record(rd) && !is_std_weak_ptr_record(rd)) {
                            consume_smart_ptr_move_arg(ctor->getArg(i), /*save_expr_pointee=*/true,
                                                       st);
                        }
                    } else if (param && !param->getType()->isReferenceType()) {
                        consume_temp_smart_ptr_expr(ctor->getArg(i), st);
                    }
                    apply_out_param_effect(cd, i, ctor->getArg(i), st);
                    if (!is_std_tuple_or_pair_ctor) {
                        invalidate_mut_ptr_ref_arg(param, ctor->getArg(i), st);
                    }
                }
                if (is_std_owning_smart_ptr_record(rd)) {
                    const bool is_shared = is_std_shared_ptr_record(rd);
                    SmartPtrPointeeState constructed =
                        SmartPtrPointeeState::make_single(make_alloc_site_key(ctor), is_shared);
                    constructed.may_be_empty = true;
                    if (ctor->getNumArgs() >= 1 && ctor->getArg(0) &&
                        !isa<CXXDefaultArgExpr>(ctor->getArg(0))) {
                        const Expr* arg0 = ctor->getArg(0);
                        const QualType arg0_ty =
                            arg0->getType().getNonReferenceType().getCanonicalType();
                        const CXXRecordDecl* arg0_rd = arg0_ty->getAsCXXRecordDecl();
                        if (arg0_ty->isNullPtrType() ||
                            arg0->isNullPointerConstant(context, Expr::NPC_ValueDependentIsNull)) {
                            constructed = SmartPtrPointeeState::make_empty(is_shared);
                        } else if (is_std_owning_smart_ptr_record(arg0_rd)) {
                            const ParmVarDecl* param0 =
                                cd->getNumParams() >= 1 ? cd->getParamDecl(0) : nullptr;
                            const bool moves_src =
                                cd->isMoveConstructor() ||
                                (param0 && param0->getType()->isRValueReferenceType() &&
                                 !param0->getType().getNonReferenceType().isConstQualified());
                            ContainerKeyList src_cks;
                            bool src_may_unknown = false;
                            constructed = extract_smart_ptr_value_pointees(
                                arg0, is_shared, ctor, st, &src_cks, &src_may_unknown,
                                /*materialize_src_if_shared=*/!moves_src && is_shared);
                            // Handle `std::shared_ptr` aliasing constructors:
                            //   shared_ptr(const shared_ptr<Y>& r, element_type* ptr) noexcept
                            //   shared_ptr(shared_ptr<Y>&& r, element_type* ptr) noexcept (C++20)
                            // Ownership (`keys`) stays with `r`'s shared control block, while
                            // stored-pointer access (`->`, `*`, `[]`, `get()`) targets `ptr`.
                            // Extract `arg1` before detaching `arg0` so `shared_ptr(std::move(p),
                            // p->data())` still observes `p`'s pointee.
                            if (is_shared && is_std_shared_ptr_record(arg0_rd) &&
                                ctor->getNumArgs() >= 2 && ctor->getArg(1) &&
                                !isa<CXXDefaultArgExpr>(ctor->getArg(1))) {
                                const Expr* arg1 = ctor->getArg(1);
                                const QualType arg1_ty =
                                    arg1->getType().getNonReferenceType().getCanonicalType();
                                const bool param1_is_ptr =
                                    cd->getNumParams() >= 2 &&
                                    cd->getParamDecl(1)
                                        ->getType()
                                        .getNonReferenceType()
                                        .getCanonicalType()
                                        ->isPointerType();
                                if (param1_is_ptr || arg1_ty->isPointerType() ||
                                    arg1_ty->isNullPtrType()) {
                                    constructed.has_stored_alias = true;
                                    constructed.stored_keys.clear();
                                    constructed.stored_alias_origins.clear();
                                    constructed.stored_may_be_unknown = false;
                                    if (!arg1_ty->isNullPtrType() &&
                                        !arg1->isNullPointerConstant(
                                            context, Expr::NPC_ValueDependentIsNull)) {
                                        TrackedKeySet ptr_keys;
                                        extract_container_ptr_keys(arg1, st, ptr_keys);
                                        for (const ContainerKey& ck : ptr_keys.keys) {
                                            add_unique_container_key(constructed.stored_keys, ck);
                                        }
                                        constructed.stored_may_be_unknown = ptr_keys.may_be_unknown;
                                        extract_alias_origins(
                                            arg1, st, constructed.stored_alias_origins, false);
                                        if (constructed.stored_keys.empty() &&
                                            arg1_ty->isPointerType() &&
                                            is_container_record_type(
                                                arg1_ty->getPointeeType().getCanonicalType())) {
                                            constructed.stored_keys.push_back(
                                                make_alloc_site_key(arg1));
                                        }
                                    }
                                }
                            }
                            if (moves_src && !src_cks.empty()) {
                                detach_smart_ptr_owners(src_cks, src_may_unknown,
                                                        is_std_shared_ptr_record(arg0_rd), st);
                            }
                        } else if (is_shared && is_std_weak_ptr_record(arg0_rd)) {
                            SmartPtrPointeeState wp_state =
                                extract_weak_ptr_value_pointees(arg0, st);
                            if (!wp_state.keys.empty() || wp_state.has_stored_alias) {
                                constructed = normalize_weak_ptr_state(std::move(wp_state));
                            }
                        } else if (arg0_ty->isPointerType() && !arg0_ty->isFunctionPointerType()) {
                            SmartPtrPointeeState raw_pointees;
                            extract_raw_ptr_pointee_keys(arg0, st, raw_pointees);
                            if (!raw_pointees.keys.empty()) {
                                raw_pointees.is_shared = is_shared;
                                constructed = std::move(raw_pointees);
                            } else {
                                constructed = SmartPtrPointeeState::make_single(
                                    make_alloc_site_key(ctor), is_shared);
                            }
                        } else {
                            constructed = SmartPtrPointeeState::make_single(
                                make_alloc_site_key(ctor), is_shared);
                        }
                    }
                    if (discarded_smart_ptr_exprs.count(ctor) &&
                        !cfg_temp_dtor_subexprs.count(ctor)) {
                        const ContainerKeyList empty_excl;
                        invalidate_smart_ptr_pointees(constructed.keys, is_shared, empty_excl, st);
                        st.expr_pointees.erase(ctor);
                    } else {
                        st.expr_pointees[ctor] = std::move(constructed);
                    }
                } else if (is_std_weak_ptr_record(rd)) {
                    SmartPtrPointeeState constructed =
                        SmartPtrPointeeState::make_empty(/*shared=*/true);
                    if (ctor->getNumArgs() >= 1 && ctor->getArg(0) &&
                        !isa<CXXDefaultArgExpr>(ctor->getArg(0))) {
                        const Expr* arg0 = ctor->getArg(0);
                        const QualType arg0_ty =
                            arg0->getType().getNonReferenceType().getCanonicalType();
                        const CXXRecordDecl* arg0_rd = arg0_ty->getAsCXXRecordDecl();
                        if (is_std_shared_ptr_record(arg0_rd)) {
                            constructed = normalize_weak_ptr_state(extract_smart_ptr_value_pointees(
                                arg0, /*is_shared=*/true, ctor, st, nullptr, nullptr,
                                /*materialize_src_if_shared=*/true));
                        } else if (is_std_weak_ptr_record(arg0_rd)) {
                            const ParmVarDecl* param0 =
                                cd->getNumParams() >= 1 ? cd->getParamDecl(0) : nullptr;
                            const bool moves_src =
                                cd->isMoveConstructor() ||
                                (param0 && param0->getType()->isRValueReferenceType() &&
                                 !param0->getType().getNonReferenceType().isConstQualified());
                            ContainerKeyList src_cks;
                            bool src_may_unknown = false;
                            constructed = extract_weak_ptr_value_pointees(arg0, st, &src_cks,
                                                                          &src_may_unknown);
                            if (moves_src && !src_cks.empty()) {
                                detach_weak_ptr_owners(src_cks, src_may_unknown, st);
                            }
                        }
                    }
                    st.weak_expr_pointees[ctor] = std::move(constructed);
                }
            }
            return;
        }

        if (const auto* ile = dyn_cast<InitListExpr>(s)) {
            for (unsigned i = 0; i < ile->getNumInits(); ++i) {
                const Expr* init = ile->getInit(i);
                if (!init) continue;
                if (init->isGLValue() && tuple_type_element_is_reference(ile->getType(), i) &&
                    !resolve_alias_var_targets(init, st).targets.empty()) {
                    check_lvalue_without_target_checks(init, st, emit_diags, current_fn, cfg_stmts,
                                                       unevaluated_stmts, /*skip_uam=*/false,
                                                       /*skip_invalidated_alias=*/true);
                    continue;
                }
                check_and_transfer(init, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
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

            const std::optional<StdAlgorithmCall> ranges_alg = decode_std_algorithm_call(ocall);
            const bool is_ranges_swap =
                ranges_alg && ranges_alg->is_ranges && ranges_alg->name == "swap" &&
                ranges_alg->num_args == 2;
            const bool is_ranges_iter_swap =
                ranges_alg && ranges_alg->is_ranges && ranges_alg->name == "iter_swap" &&
                ranges_alg->num_args == 2;
            const Expr* iter_move_arg = extract_iter_move_arg(ocall);

            const unsigned arg_offset =
                (md && !md->isExplicitObjectMemberFunction()) ? 1u : 0u;
            const unsigned first_out_arg = md ? 1u : 0u;

            const MovableTargets subscript_movable =
                (ook == OO_Subscript && ocall->getNumArgs() >= 2)
                    ? resolve_movable_targets(ocall, st)
                    : MovableTargets{};
            const bool suppress_subscript_uam =
                !subscript_movable.keys.empty() &&
                (suppressed_uam_subobject_calls.count(ocall) ||
                 movable_targets_all_valid(subscript_movable, st));

            // Evaluate arguments (never treating a member operator's receiver as an out-param,
            // and skipping UAM checks on `std::ranges::swap(a, b)` / `std::ranges::iter_swap(p, q)`
            // operands).
            for (unsigned i = 0; i < ocall->getNumArgs(); ++i) {
                const Expr* arg = ocall->getArg(i);
                if (suppress_subscript_uam && i == 0) {
                    check_lvalue_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                       unevaluated_stmts, /*skip_uam=*/true,
                                                       /*skip_invalidated_alias=*/false);
                    continue;
                }
                if (is_ranges_swap && i >= ranges_alg->first_arg &&
                    !resolve_movable_targets(arg, st).keys.empty()) {
                    check_lvalue_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                       unevaluated_stmts, /*skip_uam=*/true,
                                                       /*skip_invalidated_alias=*/false);
                    continue;
                }
                if (is_ranges_iter_swap && i >= ranges_alg->first_arg &&
                    !resolve_movable_ptr_targets(arg, st).keys.empty()) {
                    check_ptr_expr_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                         unevaluated_stmts, /*skip_uam=*/true,
                                                         /*skip_invalidated_alias=*/false);
                    continue;
                }
                if (callee && i >= first_out_arg) {
                    const unsigned pidx = i - arg_offset;
                    check_call_arg_with_out_param(callee, pidx, arg, st, emit_diags, current_fn,
                                                  cfg_stmts, unevaluated_stmts);
                } else {
                    check_and_transfer(arg, st, emit_diags, current_fn, cfg_stmts,
                                       unevaluated_stmts, false);
                }
            }
            if (st.halted()) return;

            if (ook == OO_Subscript && ocall->getNumArgs() >= 2 && !suppress_subscript_uam) {
                check_moved_subobject_use(ocall, ocall->getArg(0), /*base_is_arrow=*/false,
                                          ocall->getExprLoc(), ocall->getSourceRange(), st,
                                          emit_diags);
            }

            if ((ook == OO_Star || ook == OO_Arrow || ook == OO_Subscript) &&
                ocall->getNumArgs() >= 1) {
                check_invalidated_exchange_result(ocall->getArg(0), ocall->getExprLoc(),
                                                  ocall->getSourceRange(), st, emit_diags);
            }

            if (iter_move_arg && !ptr_expr_evaluates_direct_target_lvalue(iter_move_arg)) {
                check_moved_ptr_deref(iter_move_arg, ocall->getExprLoc(), ocall->getSourceRange(),
                                      st, emit_diags);
                check_invalidated_alias_ptr_deref(iter_move_arg, ocall->getExprLoc(),
                                                  ocall->getSourceRange(), st, emit_diags);
            }

            // Check (b): mutating operator like `s += "abc"` or `unordered_map::operator[]`.
            const CXXRecordDecl* ocall_recv_rd =
                ocall->getNumArgs() >= 1 ? unwrapped_receiver_record(ocall->getArg(0), false)
                                         : nullptr;
            const InvalidationKind inv_kind =
                md ? container_invalidation_kind(md, ocall_recv_rd)
                   : (ook == OO_PlusEqual ? InvalidationKind::All : InvalidationKind::None);
            if (inv_kind != InvalidationKind::None && ocall->getNumArgs() >= 1) {
                ContainerKeyList cks;
                extract_container_keys(ocall->getArg(0), st, cks);
                st.invalidate_containers(cks, inv_kind);
            }

            // Snapshot pointer-target bindings before `invalidate_mut_ptr_ref_arg` clears them.
            SwapPtrSlot ranges_swap_ptr0;
            SwapPtrSlot ranges_swap_ptr1;
            if (is_ranges_swap) {
                ranges_swap_ptr0 =
                    resolve_swap_ptr_slot(ocall->getArg(ranges_alg->first_arg), st);
                ranges_swap_ptr1 =
                    resolve_swap_ptr_slot(ocall->getArg(ranges_alg->first_arg + 1), st);
            }

            // Check (c): SAFECPP_ASYNC_RETAINED parameter on overloaded operator.
            // Check (b)/(e): non-const T&& parameter consumes std::move(x), and SAFECPP_OUT_PARAM
            // restores MoveState::Valid / invalidates container aliases.
            if (callee && !iter_move_arg) {
                for (unsigned i = arg_offset; i < ocall->getNumArgs(); ++i) {
                    const unsigned pidx = i - arg_offset;
                    if (param_has_async_retained(callee, pidx) ||
                        param_is_by_value_std_function(callee, pidx)) {
                        check_escaping_lambda_expr(ocall->getArg(i), st, emit_diags);
                    }
                    if (pidx < callee->getNumParams()) {
                        const ParmVarDecl* param = callee->getParamDecl(pidx);
                        if (param && param->getType()->isRValueReferenceType() &&
                            !param->getType().getNonReferenceType().isConstQualified()) {
                            consume_moved_expr(ocall->getArg(i), st);
                            if (!is_ranges_swap && !is_ranges_iter_swap) {
                                consume_smart_ptr_move_arg(ocall->getArg(i), false, st);
                            }
                        } else if (param && !param->getType()->isReferenceType()) {
                            consume_temp_smart_ptr_expr(ocall->getArg(i), st);
                        }
                        if (i >= first_out_arg) {
                            apply_out_param_effect(callee, pidx, ocall->getArg(i), st);
                        }
                        if (!is_ranges_iter_swap) {
                            invalidate_mut_ptr_ref_arg(param, ocall->getArg(i), st);
                        }
                    }
                }
            }

            if (is_ranges_swap) {
                transfer_free_swap_effects(ocall->getArg(ranges_alg->first_arg),
                                           ocall->getArg(ranges_alg->first_arg + 1),
                                           st, emit_diags, ranges_swap_ptr0, ranges_swap_ptr1);
            } else if (is_ranges_iter_swap) {
                transfer_iter_swap_effects(ocall->getArg(ranges_alg->first_arg),
                                           ocall->getArg(ranges_alg->first_arg + 1),
                                           st, emit_diags);
            }

            if (ook == OO_Call && ocall->getNumArgs() >= 1) {
                if (const auto* temp_le = dyn_cast_or_null<LambdaExpr>(
                        strip_smart_ptr_value_wrappers(ocall->getArg(0)))) {
                    if (!cfg_temp_dtor_subexprs.count(temp_le)) {
                        destroy_temporary_lambda_smart_ptrs(temp_le, st);
                    }
                }
            }

            record_prvalue_smart_ptr_call_pointee(ocall, st);
            if (is_noreturn_call(ocall)) st.terminated = true;
            return;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(s)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            const auto* me = dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
            const bool is_arrow = me && me->isArrow();

            // Explicit `x.operator=(rhs)` or `p->operator=(rhs)` call.
            if (md && md->getOverloadedOperator() == OO_Equal && obj && mcall->getNumArgs() == 1) {
                handle_assignment(obj, mcall->getArg(0), md, st, emit_diags, current_fn, cfg_stmts,
                                  unevaluated_stmts, is_arrow);
                return;
            }

            const unsigned param_offset =
                (md && md->isExplicitObjectMemberFunction()) ? 1u : 0u;
            const bool is_member_swap =
                md && md->getIdentifier() && md->getName() == "swap" && obj &&
                mcall->getNumArgs() == 1 && param_offset < md->getNumParams() &&
                md->getParamDecl(param_offset)->getType()->isLValueReferenceType() &&
                !md->getParamDecl(param_offset)
                     ->getType()
                     .getNonReferenceType()
                     .isConstQualified();

            // Resetting methods (`clear`, `reset`, `assign`, `emplace`, `std::array::fill`) and
            // member `swap(other)` on a moved-from local variable (directly, via local reference,
            // or via a tracked raw pointer alias) do not trigger Use-After-Move on the receiver
            // (and for `swap`, on the swapped argument either). Smart-pointer arrow calls
            // (`up->clear()`, `up->swap(...)`) have an overloaded operator-> base and do NOT
            // resolve as tracked raw-pointer aliases, so they still diagnose Use-After-Move on `up`.
            std::optional<ContainerKey> reset_key;
            bool skip_obj_uam_check = false;
            const bool is_array_fill = md && obj && std_array_fill_descendant_depth(md) > 0;
            const bool is_fixed_elem_access =
                md && obj && md->getIdentifier() &&
                ((md->getName() == "at" && mcall->getNumArgs() >= 1) ||
                 (md->getName() == "front" && mcall->getNumArgs() == 0));
            const MovableTargets elem_access_movable =
                is_fixed_elem_access ? resolve_movable_targets(mcall, st) : MovableTargets{};
            const bool suppress_elem_access_uam =
                !elem_access_movable.keys.empty() &&
                (suppressed_uam_subobject_calls.count(mcall) ||
                 movable_targets_all_valid(elem_access_movable, st));

            if (is_member_swap) {
                const MovableTargets obj_movable = is_arrow
                                                       ? resolve_movable_ptr_targets(obj, st)
                                                       : resolve_movable_targets(obj, st);
                if (!obj_movable.keys.empty()) {
                    skip_obj_uam_check = true;
                }
            } else if (((md && md->getIdentifier() && is_resetting_method_name(md->getName())) ||
                        is_array_fill) &&
                       obj) {
                const MovableTargets obj_movable = is_arrow
                                                       ? resolve_movable_ptr_targets(obj, st)
                                                       : resolve_movable_targets(obj, st);
                if (!obj_movable.keys.empty()) {
                    skip_obj_uam_check = true;
                    if (obj_movable.is_must_alias && obj_movable.keys.size() == 1) {
                        reset_key = obj_movable.keys[0];
                    }
                }
            } else if (suppress_elem_access_uam) {
                skip_obj_uam_check = true;
            }

            if (!skip_obj_uam_check) {
                check_and_transfer(mcall->getCallee(), st, emit_diags, current_fn, cfg_stmts,
                                   unevaluated_stmts, false);
            } else if (is_arrow) {
                check_ptr_expr_without_target_checks(obj, st, emit_diags, current_fn, cfg_stmts,
                                                     unevaluated_stmts, /*skip_uam=*/true,
                                                     /*skip_invalidated_alias=*/false);
            } else {
                check_lvalue_without_target_checks(obj, st, emit_diags, current_fn, cfg_stmts,
                                                   unevaluated_stmts, /*skip_uam=*/true,
                                                   /*skip_invalidated_alias=*/false);
            }
            for (unsigned i = 0; i < mcall->getNumArgs(); ++i) {
                const Expr* arg = mcall->getArg(i);
                if (is_member_swap && i == 0 && !resolve_movable_targets(arg, st).keys.empty()) {
                    check_lvalue_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                       unevaluated_stmts, /*skip_uam=*/true,
                                                       /*skip_invalidated_alias=*/false);
                    continue;
                }
                check_call_arg_with_out_param(md, i + param_offset, arg, st, emit_diags,
                                              current_fn, cfg_stmts, unevaluated_stmts);
            }
            if (st.halted()) return;

            if (is_fixed_elem_access && !suppress_elem_access_uam) {
                check_moved_subobject_use(mcall, obj, is_arrow, mcall->getExprLoc(),
                                          mcall->getSourceRange(), st, emit_diags);
            }

            if (!is_arrow && obj) {
                check_invalidated_exchange_result(obj, mcall->getExprLoc(),
                                                  mcall->getSourceRange(), st, emit_diags);
            }

            // Check (c): async-retained method parameter or member container storing callback.
            if (md) {
                for (unsigned i = 0; i < mcall->getNumArgs(); ++i) {
                    if (param_has_async_retained(md, i + param_offset) ||
                        param_is_by_value_std_function(md, i + param_offset)) {
                        check_escaping_lambda_expr(mcall->getArg(i), st, emit_diags);
                    }
                }
            }

            const Expr* mcall_iter_move_arg = extract_iter_move_arg(mcall);
            if (mcall_iter_move_arg &&
                !ptr_expr_evaluates_direct_target_lvalue(mcall_iter_move_arg)) {
                check_moved_ptr_deref(mcall_iter_move_arg, mcall->getExprLoc(),
                                      mcall->getSourceRange(), st, emit_diags);
                check_invalidated_alias_ptr_deref(mcall_iter_move_arg, mcall->getExprLoc(),
                                                  mcall->getSourceRange(), st, emit_diags);
            }

            // Snapshot smart-pointer pointee identities being inserted/emplaced/assigned into a
            // container BEFORE `consume_smart_ptr_move_arg` detaches moved-from arguments.
            const CXXRecordDecl* mcall_recv_rd =
                (md && obj) ? unwrapped_receiver_record(obj, is_arrow) : nullptr;
            const bool is_container_sp_insert =
                md && obj && !mcall_iter_move_arg &&
                is_container_smart_ptr_inserting_method(md, mcall_recv_rd);
            InsertedSmartPtrCollection inserted_sp;
            if (is_container_sp_insert) {
                bool direct_sp_is_shared = false;
                const bool allow_raw_adopt =
                    container_method_allows_raw_ptr_adopt(md) &&
                    container_direct_smart_ptr_elem_info(mcall_recv_rd, direct_sp_is_shared);
                for (unsigned i = 0; i < mcall->getNumArgs(); ++i) {
                    const Expr* arg = mcall->getArg(i);
                    if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                    const unsigned pidx = i + param_offset;
                    const ParmVarDecl* param =
                        (pidx < md->getNumParams()) ? md->getParamDecl(pidx) : nullptr;
                    const bool arg_moved =
                        !arg->isLValue() ||
                        (param && param->getType()->isRValueReferenceType() &&
                         !param->getType().getNonReferenceType().isConstQualified());
                    collect_inserted_smart_ptr_states(arg, arg_moved, allow_raw_adopt,
                                                      direct_sp_is_shared, st, inserted_sp);
                }
            }

            // Snapshot weak_ptr arguments being inserted into a container of weak_ptrs BEFORE
            // `consume_smart_ptr_move_arg` detaches moved-from arguments.
            const bool is_container_wp_insert =
                is_container_sp_insert && container_direct_weak_ptr_elem(mcall_recv_rd);
            llvm::SmallVector<SmartPtrPointeeState, 2> inserted_wp_states;
            if (is_container_wp_insert) {
                for (unsigned i = 0; i < mcall->getNumArgs(); ++i) {
                    const Expr* arg = mcall->getArg(i);
                    if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                    const Expr* u = strip_smart_ptr_value_wrappers(arg);
                    if (!u) continue;
                    const QualType uty = u->getType().getNonReferenceType().getCanonicalType();
                    const CXXRecordDecl* urd = uty.isNull() ? nullptr : uty->getAsCXXRecordDecl();
                    if (is_std_weak_ptr_record(urd) || is_std_shared_ptr_record(urd)) {
                        inserted_wp_states.push_back(extract_weak_ptr_value_pointees(arg, st));
                    }
                }
            }

            // Check (b)/(e): consuming T&& arguments and SAFECPP_OUT_PARAM effects.
            if (md && !mcall_iter_move_arg) {
                for (unsigned i = 0; i < mcall->getNumArgs(); ++i) {
                    const unsigned pidx = i + param_offset;
                    if (pidx >= md->getNumParams()) break;
                    const ParmVarDecl* param = md->getParamDecl(pidx);
                    if (param && param->getType()->isRValueReferenceType() &&
                        !param->getType().getNonReferenceType().isConstQualified()) {
                        consume_moved_expr(mcall->getArg(i), st);
                        consume_smart_ptr_move_arg(mcall->getArg(i), false, st);
                    } else if (param && !param->getType()->isReferenceType()) {
                        consume_temp_smart_ptr_expr(mcall->getArg(i), st);
                    }
                    apply_out_param_effect(md, pidx, mcall->getArg(i), st);
                    invalidate_mut_ptr_ref_arg(param, mcall->getArg(i), st);
                }
                for (const auto& dk : inserted_sp.composite_detach_keys) {
                    set_smart_ptr_pointee_exact(dk.first, SmartPtrPointeeState::make_empty(dk.second),
                                                st);
                }
            }

            // Exchange move/alias states for member `swap(other)`, or restore `reset_vd` to Valid.
            if (is_member_swap) {
                const MovableTargets obj_movable = is_arrow
                                                       ? resolve_movable_ptr_targets(obj, st)
                                                       : resolve_movable_targets(obj, st);
                const MovableTargets arg_movable =
                    resolve_movable_targets(mcall->getArg(0), st);
                transfer_swap_move_states(obj_movable, arg_movable, st);

                const SwapAliasSlot obj_slot = resolve_swap_alias_slot(obj, st, is_arrow);
                const SwapAliasSlot arg_slot =
                    resolve_swap_alias_slot(mcall->getArg(0), st, false);
                transfer_swap_alias_slots(obj_slot, arg_slot, st);

                const TupleVarTargets obj_tuple = resolve_tuple_var_targets(obj, st, is_arrow);
                const TupleVarTargets arg_tuple =
                    resolve_tuple_var_targets(mcall->getArg(0), st, false);
                transfer_swap_tuple_elem_aliases(obj_tuple, arg_tuple, st);

                transfer_swap_ref_lambdas(obj, mcall->getArg(0), is_arrow, false, st, emit_diags);

                const CXXRecordDecl* swap_rd = unwrapped_receiver_record(obj, is_arrow);
                if (is_std_owning_smart_ptr_record(swap_rd)) {
                    ContainerKeyList swap_obj_cks;
                    ContainerKeyList swap_arg_cks;
                    extract_container_keys(obj, st, swap_obj_cks);
                    extract_container_keys(mcall->getArg(0), st, swap_arg_cks);
                    const CXXBindTemporaryExpr* temp_bte =
                        is_arrow ? nullptr : extract_bound_temp_expr(obj);
                    if (temp_bte && swap_obj_cks.empty()) {
                        auto tit = st.temp_smart_ptrs.find(temp_bte);
                        const bool is_shared = is_std_shared_ptr_record(swap_rd);
                        const bool arg_unk = expr_container_may_be_unknown(mcall->getArg(0), st);
                        const SmartPtrPointeeState arg_old =
                            resolve_smart_ptr_pointee_state(swap_arg_cks, arg_unk, is_shared, st);
                        const SmartPtrPointeeState temp_old =
                            (tit != st.temp_smart_ptrs.end() && tit->second.is_direct_smart_ptr)
                                ? tit->second.direct_state
                                : SmartPtrPointeeState::make_empty(is_shared);
                        assign_smart_ptr_owners(swap_arg_cks, arg_unk, temp_old, st);
                        TempSmartPtrState new_ts;
                        new_ts.is_direct_smart_ptr = true;
                        new_ts.direct_state = arg_old;
                        if (new_ts.empty()) {
                            st.temp_smart_ptrs.erase(temp_bte);
                        } else {
                            st.temp_smart_ptrs[temp_bte] = std::move(new_ts);
                        }
                    } else {
                        transfer_swap_smart_ptr_pointees(
                            swap_obj_cks, expr_container_may_be_unknown(obj, st), swap_arg_cks,
                            expr_container_may_be_unknown(mcall->getArg(0), st),
                            is_std_shared_ptr_record(swap_rd), st);
                    }
                } else if (is_std_weak_ptr_record(swap_rd)) {
                    ContainerKeyList swap_obj_cks;
                    ContainerKeyList swap_arg_cks;
                    extract_container_keys(obj, st, swap_obj_cks);
                    extract_container_keys(mcall->getArg(0), st, swap_arg_cks);
                    transfer_swap_weak_ptr_pointees(
                        swap_obj_cks, expr_container_may_be_unknown(obj, st), swap_arg_cks,
                        expr_container_may_be_unknown(mcall->getArg(0), st), st);
                } else if (swap_rd) {
                    ContainerKeyList swap_obj_cks;
                    ContainerKeyList swap_arg_cks;
                    extract_container_keys(obj, st, swap_obj_cks);
                    extract_container_keys(mcall->getArg(0), st, swap_arg_cks);
                    swap_container_smart_ptr_subtrees(
                        swap_obj_cks, expr_container_may_be_unknown(obj, st), swap_arg_cks,
                        expr_container_may_be_unknown(mcall->getArg(0), st), st);
                    swap_container_weak_ptr_subtrees(
                        swap_obj_cks, expr_container_may_be_unknown(obj, st), swap_arg_cks,
                        expr_container_may_be_unknown(mcall->getArg(0), st), st);
                }
            } else if (reset_key) {
                st.set_move_key(*reset_key, MoveState::Valid);
            }

            // Check (b): container mutation invalidates derived aliases.
            // Member `swap(other)` mutates both the receiver and the argument container;
            // associative/list `merge(source, ...)` and list `splice`/`splice_after(pos, source, ...)`
            // extract nodes from `source` and relocate element reference/pointer/sub-container
            // origins into the destination container.
            if (md && obj) {
                const CXXRecordDecl* recv_rd = mcall_recv_rd;
                const InvalidationKind inv_kind = container_invalidation_kind(md, recv_rd);
                const unsigned min_descendant_depth =
                    (inv_kind == InvalidationKind::DescendantsOnly)
                        ? std_array_fill_descendant_depth(md)
                        : 1u;
                ContainerKeyList obj_cks;
                if (inv_kind != InvalidationKind::None) {
                    extract_container_keys(obj, st, obj_cks);
                    st.invalidate_containers(obj_cks, inv_kind, min_descendant_depth);
                    if (is_std_owning_smart_ptr_record(recv_rd) && md->getIdentifier() &&
                        md->getName() == "reset") {
                        ContainerKeyList old_pointees;
                        resolve_smart_ptr_pointee_keys(obj_cks, st, old_pointees);
                        const bool recv_is_shared = is_std_shared_ptr_record(recv_rd);
                        const bool obj_may_unknown = expr_container_may_be_unknown(obj, st);
                        SmartPtrPointeeState new_state =
                            SmartPtrPointeeState::make_empty(recv_is_shared);
                        if (mcall->getNumArgs() >= 1 && mcall->getArg(0) &&
                            !isa<CXXDefaultArgExpr>(mcall->getArg(0))) {
                            const Expr* reset_arg = mcall->getArg(0);
                            const QualType arg_ty =
                                reset_arg->getType().getNonReferenceType().getCanonicalType();
                            if (!arg_ty->isNullPtrType() &&
                                !reset_arg->isNullPointerConstant(
                                    context, Expr::NPC_ValueDependentIsNull)) {
                                SmartPtrPointeeState raw_pointees;
                                extract_raw_ptr_pointee_keys(reset_arg, st, raw_pointees);
                                if (!raw_pointees.keys.empty()) {
                                    raw_pointees.is_shared = recv_is_shared;
                                    new_state = std::move(raw_pointees);
                                } else {
                                    new_state = SmartPtrPointeeState::make_single(
                                        make_alloc_site_key(mcall), recv_is_shared);
                                }
                            }
                        }
                        assign_smart_ptr_owners(obj_cks, obj_may_unknown, new_state, st);
                        const bool obj_strong =
                            is_exact_single_container_key(obj_cks) && !obj_may_unknown;
                        const ContainerKeyList empty_excl;
                        invalidate_smart_ptr_pointees(old_pointees, recv_is_shared,
                                                      obj_strong ? empty_excl : obj_cks, st,
                                                      inv_kind);
                        if (!is_arrow) {
                            if (const CXXBindTemporaryExpr* temp_bte =
                                    extract_bound_temp_expr(obj)) {
                                if (auto tit = st.temp_smart_ptrs.find(temp_bte);
                                    tit != st.temp_smart_ptrs.end() &&
                                    tit->second.is_direct_smart_ptr) {
                                    invalidate_smart_ptr_pointees(
                                        tit->second.direct_state.keys, recv_is_shared, empty_excl,
                                        st, inv_kind);
                                    tit->second.direct_state = new_state;
                                    if (tit->second.empty()) {
                                        st.temp_smart_ptrs.erase(tit);
                                    }
                                }
                            }
                        }
                    }
                    if (md->getIdentifier() && md->getName() == "swap" &&
                        mcall->getNumArgs() == 1) {
                        ContainerKeyList arg_cks;
                        extract_container_keys(mcall->getArg(0), st, arg_cks);
                        st.invalidate_containers(arg_cks, inv_kind);
                    }
                }
                const ContainerElemDestructionKind elem_destr =
                    container_elem_destruction_kind(md, recv_rd);
                if (elem_destr != ContainerElemDestructionKind::None) {
                    if (obj_cks.empty()) extract_container_keys(obj, st, obj_cks);
                    bool whole_destr = (elem_destr == ContainerElemDestructionKind::Whole);
                    if (!whole_destr && md->getIdentifier() && md->getName() == "resize" &&
                        mcall->getNumArgs() >= 1) {
                        const ContainerStep sz_step =
                            extract_subscript_step(mcall->getArg(0), /*indirect=*/false);
                        if (sz_step.kind == ContainerStep::Kind::ConstIndex &&
                            sz_step.index == 0) {
                            whole_destr = true;
                        }
                    }
                    destroy_container_elem_smart_ptrs(
                        obj_cks, expr_container_may_be_unknown(obj, st), recv_rd, whole_destr, st);
                    clear_container_elem_weak_ptrs(obj_cks, expr_container_may_be_unknown(obj, st),
                                                   whole_destr, st);
                }
                if (is_container_sp_insert) {
                    if (obj_cks.empty()) extract_container_keys(obj, st, obj_cks);
                    store_container_elem_smart_ptrs(
                        obj_cks, expr_container_may_be_unknown(obj, st), inserted_sp.states,
                        container_method_shifts_const_indices(md), st);
                }
                if (is_container_wp_insert && !inserted_wp_states.empty()) {
                    if (obj_cks.empty()) extract_container_keys(obj, st, obj_cks);
                    for (const SmartPtrPointeeState& wps : inserted_wp_states) {
                        store_container_elem_weak_ptrs(
                            obj_cks, expr_container_may_be_unknown(obj, st), wps, st);
                    }
                }
                if (is_std_weak_ptr_record(recv_rd) && md->getIdentifier()) {
                    const llvm::StringRef wname = md->getName();
                    if (wname == "reset") {
                        if (obj_cks.empty()) extract_container_keys(obj, st, obj_cks);
                        detach_weak_ptr_owners(obj_cks, expr_container_may_be_unknown(obj, st), st);
                    } else if (wname == "lock" && mcall->getNumArgs() == 0) {
                        SmartPtrPointeeState locked_state;
                        if (is_arrow) {
                            TrackedKeySet ptr_keys;
                            extract_container_ptr_keys(obj, st, ptr_keys);
                            if (!ptr_keys.keys.empty()) {
                                locked_state = resolve_weak_ptr_pointee_state(
                                    ptr_keys.keys, ptr_keys.may_be_unknown, st);
                            } else {
                                if (obj_cks.empty()) extract_container_keys(obj, st, obj_cks);
                                locked_state = resolve_weak_ptr_pointee_state(
                                    obj_cks, expr_container_may_be_unknown(obj, st), st);
                            }
                        } else {
                            locked_state = extract_weak_ptr_value_pointees(obj, st);
                        }
                        if (!locked_state.keys.empty() || locked_state.has_stored_alias) {
                            st.expr_pointees[mcall] =
                                normalize_weak_ptr_state(std::move(locked_state));
                        } else {
                            SmartPtrPointeeState empty_lock = SmartPtrPointeeState::make_single(
                                make_alloc_site_key(mcall), /*shared=*/true);
                            empty_lock.may_be_empty = true;
                            st.expr_pointees[mcall] = std::move(empty_lock);
                        }
                    }
                }
                if (is_std_unique_ptr_record(recv_rd) && md->getIdentifier() &&
                    md->getName() == "release" && mcall->getNumArgs() == 0) {
                    if (obj_cks.empty()) extract_container_keys(obj, st, obj_cks);
                    const bool obj_may_unknown = expr_container_may_be_unknown(obj, st);
                    if (!obj_cks.empty()) {
                        st.expr_pointees[mcall] = resolve_smart_ptr_pointee_state(
                            obj_cks, obj_may_unknown, /*is_shared=*/false, st);
                        detach_smart_ptr_owners(obj_cks, obj_may_unknown, /*is_shared=*/false, st);
                    } else {
                        st.expr_pointees[mcall] =
                            extract_smart_ptr_value_pointees(obj, /*is_shared=*/false, mcall, st);
                    }
                    consume_temp_smart_ptr_expr(obj, st);
                }
                if (md->getIdentifier()) {
                    const llvm::StringRef mname = md->getName();
                    const Expr* src_arg = nullptr;
                    InvalidationKind src_kind = InvalidationKind::None;
                    if (mname == "merge" && mcall->getNumArgs() >= 1) {
                        src_arg = mcall->getArg(0);
                        src_kind = merge_source_invalidation_kind(md, src_arg);
                    } else if ((mname == "splice" || mname == "splice_after") &&
                               mcall->getNumArgs() >= 2) {
                        src_arg = mcall->getArg(1);
                        src_kind = splice_source_invalidation_kind(md, src_arg);
                    }
                    if (src_arg && src_kind != InvalidationKind::None) {
                        if (obj_cks.empty()) extract_container_keys(obj, st, obj_cks);
                        ContainerKeyList arg_cks;
                        extract_container_keys(src_arg, st, arg_cks);
                        if (!is_same_single_exact_container(obj_cks, arg_cks)) {
                            st.invalidate_containers(arg_cks, src_kind);
                            if (src_kind == InvalidationKind::IteratorsOnly && !obj_cks.empty()) {
                                const ContainerFamily parent_family =
                                    classify_container_family(md->getParent());
                                const QualType src_ty =
                                    src_arg->getType().getNonReferenceType().getCanonicalType();
                                const ContainerFamily src_family =
                                    classify_container_family(src_ty->getAsCXXRecordDecl());
                                const bool is_node_list =
                                    parent_family == ContainerFamily::NodeList &&
                                    src_family == ContainerFamily::NodeList;
                                const bool is_node_assoc =
                                    (parent_family == ContainerFamily::OrderedNode ||
                                     parent_family == ContainerFamily::UnorderedNode) &&
                                    (src_family == ContainerFamily::OrderedNode ||
                                     src_family == ContainerFamily::UnorderedNode);
                                if (is_node_list || is_node_assoc) {
                                    const bool whole_transfer =
                                        is_node_list &&
                                        (mname == "merge" || mcall->getNumArgs() == 2);
                                    const bool replace_source =
                                        whole_transfer && is_exact_single_container_key(arg_cks) &&
                                        !expr_container_may_be_unknown(src_arg, st) &&
                                        !expr_container_may_be_unknown(obj, st);
                                    st.transfer_node_origins(arg_cks, obj_cks, is_node_list,
                                                             replace_source);
                                    relocate_smart_ptr_subtrees(
                                        arg_cks, expr_container_may_be_unknown(src_arg, st),
                                        obj_cks, expr_container_may_be_unknown(obj, st),
                                        /*move_src=*/replace_source,
                                        /*erase_first_const_index=*/is_node_list, st);
                                }
                            }
                        }
                    }
                }
            }

            record_prvalue_smart_ptr_call_pointee(mcall, st);
            if (is_noreturn_call(mcall)) st.terminated = true;
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(s)) {
            const FunctionDecl* callee = call->getDirectCallee();
            const bool is_free_swap =
                callee && callee->getIdentifier() && callee->getName() == "swap" &&
                call->getNumArgs() == 2 &&
                (callee->isInStdNamespace() || is_in_std_ranges_namespace(callee) ||
                 (callee->getNumParams() >= 2 &&
                  callee->getParamDecl(0)->getType()->isLValueReferenceType() &&
                  !callee->getParamDecl(0)->getType().getNonReferenceType().isConstQualified() &&
                  callee->getParamDecl(1)->getType()->isLValueReferenceType() &&
                  !callee->getParamDecl(1)->getType().getNonReferenceType().isConstQualified()));
            const bool is_free_iter_swap = is_free_iter_swap_call(call);
            const Expr* free_iter_move_arg = extract_iter_move_arg(call);
            const bool is_std_exchange =
                callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                callee->getName() == "exchange" && call->getNumArgs() == 2;
            const bool is_ref_tuple_factory =
                callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                (callee->getName() == "tie" || callee->getName() == "forward_as_tuple");
            bool is_dynamic_ptr_cast = false;
            const bool is_shared_ptr_cast =
                is_std_shared_ptr_cast_call(call, &is_dynamic_ptr_cast);

            // Record whether `arg 0` of `std::exchange(obj, new_val)` was already invalidated
            // before evaluating arguments (so its own evaluation will diagnose it).
            const bool exchange_arg0_was_invalidated =
                is_std_exchange && expr_has_invalidated_alias(call->getArg(0), st);

            const std::optional<unsigned> std_get_idx = extract_std_get_index(call);
            const MovableTargets std_get_movable =
                std_get_idx ? resolve_movable_targets(call, st) : MovableTargets{};
            const bool suppress_std_get_uam =
                !std_get_movable.keys.empty() &&
                (suppressed_uam_subobject_calls.count(call) ||
                 movable_targets_all_valid(std_get_movable, st));

            // Evaluate callee first.
            check_and_transfer(call->getCallee(), st, emit_diags, current_fn, cfg_stmts,
                               unevaluated_stmts, false);

            // Evaluate arguments, skipping UAM warning for explicit SAFECPP_OUT_PARAM args and
            // free `swap(a, b)` / `iter_swap(p, q)` operands, and skipping invalidated-alias checks
            // when binding references to local alias slots in `std::tie` / `std::forward_as_tuple`.
            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                const Expr* arg = call->getArg(i);
                if (suppress_std_get_uam && i == 0) {
                    check_lvalue_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                       unevaluated_stmts, /*skip_uam=*/true,
                                                       /*skip_invalidated_alias=*/false);
                    continue;
                }
                if (is_free_swap && !resolve_movable_targets(arg, st).keys.empty()) {
                    check_lvalue_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                       unevaluated_stmts, /*skip_uam=*/true,
                                                       /*skip_invalidated_alias=*/false);
                    continue;
                }
                if (is_free_iter_swap && !resolve_movable_ptr_targets(arg, st).keys.empty()) {
                    check_ptr_expr_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                         unevaluated_stmts, /*skip_uam=*/true,
                                                         /*skip_invalidated_alias=*/false);
                    continue;
                }
                if (is_ref_tuple_factory && arg && arg->isGLValue() &&
                    !resolve_alias_var_targets(arg, st).targets.empty()) {
                    check_lvalue_without_target_checks(arg, st, emit_diags, current_fn, cfg_stmts,
                                                       unevaluated_stmts, /*skip_uam=*/false,
                                                       /*skip_invalidated_alias=*/true);
                    continue;
                }
                check_call_arg_with_out_param(callee, i, arg, st, emit_diags, current_fn,
                                              cfg_stmts, unevaluated_stmts);
            }
            if (st.halted()) return;

            if (const std::optional<unsigned> idx = std_get_idx) {
                if (!suppress_std_get_uam) {
                    check_moved_subobject_use(call, call->getArg(0), /*base_is_arrow=*/false,
                                              call->getExprLoc(), call->getSourceRange(), st,
                                              emit_diags);
                }
                const bool suppress_get =
                    assign_lhs_std_get_calls.count(call) &&
                    !is_non_owning_element_proxy_type(call->getType()) &&
                    (!std_get_element_is_reference(call->getArg(0), *idx) ||
                     !resolve_alias_var_targets(call, st).targets.empty());
                if (!suppress_get) {
                    if (const std::optional<TupleElemAccess> access =
                            extract_tuple_elem_access(call, st)) {
                        check_invalidated_tuple_elem(access->targets, access->index,
                                                     call->getExprLoc(), call->getSourceRange(), st,
                                                     emit_diags);
                    } else {
                        check_invalidated_exchange_tuple_elem(call->getArg(0), *idx,
                                                              call->getExprLoc(),
                                                              call->getSourceRange(), st,
                                                              emit_diags);
                        if (std_get_element_is_reference(call->getArg(0), *idx)) {
                            TupleElementAliasRefList tmp_refs;
                            extract_tuple_elem_alias_refs(call->getArg(0), st, tmp_refs);
                            for (const TupleElementAliasRef& elem : tmp_refs) {
                                if (elem.index != *idx) continue;
                                for (const AliasTarget& at : elem.targets.targets) {
                                    if (const AliasInfo* info = lookup_alias_target(at, st)) {
                                        if (info->invalidated) {
                                            if (emit_diags) {
                                                emit_diag(
                                                    call->getExprLoc(),
                                                    DiagKind::InvalidatedAlias,
                                                    "use of iterator, pointer, or view invalidated "
                                                    "by container mutation",
                                                    call->getSourceRange());
                                            }
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // Capture incoming MoveState and pre-exchange callback/borrow/alias/pointer state for
            // `std::exchange(obj, new_val)` BEFORE `consume_moved_expr` or updating `obj`.
            MoveState exchange_incoming = MoveState::Valid;
            bool exchange_old_ref_lambda = false;
            bool exchange_old_local_borrow = false;
            CaptureStateTree exchange_old_capture;
            std::optional<ExchangeAliasState> exchange_old_alias;
            TupleElementAliasList exchange_old_tuple_elems;
            TrackedKeySet exchange_old_ptr_keys;
            AliasVarTargetSet exchange_old_alias_ptrs;
            std::optional<SmartPtrPointeeState> exchange_old_smart_ptr;
            std::optional<SmartPtrPointeeState> exchange_old_weak_ptr;
            if (is_std_exchange) {
                const Expr* ex_arg0 = call->getArg(0);
                const CXXRecordDecl* ex_arg0_rd = unwrapped_receiver_record(ex_arg0, false);
                if (is_std_owning_smart_ptr_record(ex_arg0_rd)) {
                    ContainerKeyList ex_arg0_cks;
                    extract_container_keys(ex_arg0, st, ex_arg0_cks);
                    exchange_old_smart_ptr = resolve_smart_ptr_pointee_state(
                        ex_arg0_cks, expr_container_may_be_unknown(ex_arg0, st),
                        is_std_shared_ptr_record(ex_arg0_rd), st);
                } else if (is_std_weak_ptr_record(ex_arg0_rd)) {
                    ContainerKeyList ex_arg0_cks;
                    extract_container_keys(ex_arg0, st, ex_arg0_cks);
                    exchange_old_weak_ptr = resolve_weak_ptr_pointee_state(
                        ex_arg0_cks, expr_container_may_be_unknown(ex_arg0, st), st);
                }
                exchange_old_capture = extract_expr_capture_tree(ex_arg0, st);
                exchange_old_ref_lambda = exchange_old_capture.any_ref_lambda() ||
                                          find_escaping_lambda(ex_arg0, st).has_value();
                exchange_old_local_borrow = exchange_old_capture.has_root_local_borrow ||
                                            expr_borrows_local_storage(ex_arg0, st);

                const QualType ex_arg0_ty =
                    ex_arg0->getType().getNonReferenceType().getCanonicalType();
                if (ex_arg0_ty->isPointerType() && !ex_arg0_ty->isFunctionPointerType()) {
                    extract_container_ptr_keys(ex_arg0, st, exchange_old_ptr_keys);
                    extract_alias_var_ptr_targets(ex_arg0, st, exchange_old_alias_ptrs);
                }
                const bool ex_arg0_can_alias =
                    can_hold_container_alias(ex_arg0_ty) || expr_produces_iterator(ex_arg0, st);
                if (ex_arg0_can_alias) {
                    ContainerKeyList origins;
                    extract_alias_origins(ex_arg0, st, origins,
                                          is_non_owning_view_type(ex_arg0_ty));
                    const bool old_invalidated = expr_has_invalidated_alias(ex_arg0, st);
                    if (!origins.empty() || old_invalidated) {
                        ExchangeAliasState saved;
                        saved.info.origins = std::move(origins);
                        saved.info.invalidated = old_invalidated;
                        saved.info.is_iterator =
                            is_iterator_like_type(ex_arg0_ty) ||
                            expr_produces_iterator(ex_arg0, st);
                        saved.arg0_already_warned = exchange_arg0_was_invalidated;
                        exchange_old_alias = std::move(saved);
                    }
                }
                if (!ex_arg0_can_alias || is_std_ranges_subrange_type(ex_arg0_ty)) {
                    extract_tuple_elem_aliases(ex_arg0, st, exchange_old_tuple_elems);
                }

                const Expr* new_val = strip_place_casts(call->getArg(1));
                while (new_val) {
                    if (const auto* inner_call = dyn_cast<CallExpr>(new_val)) {
                        if (is_std_identity_ref_call(inner_call)) {
                            new_val = strip_place_casts(inner_call->getArg(0));
                            continue;
                        }
                    } else if (const Expr* cast_sub = unwrap_glvalue_ref_cast(new_val)) {
                        new_val = strip_place_casts(cast_sub);
                        continue;
                    } else if (const auto* bo = dyn_cast<BinaryOperator>(new_val)) {
                        if (bo->getOpcode() == BO_Comma) {
                            new_val = strip_place_casts(bo->getRHS());
                            continue;
                        }
                    }
                    break;
                }
                const MovableTargets val_targets = resolve_movable_targets(new_val, st);
                exchange_incoming = compute_incoming_move_state(val_targets, st);
            }

            // Check (c): std::async, SAFECPP_ASYNC_RETAINED sink, or by-value std::function param.
            const bool is_std_async =
                callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                callee->getName() == "async";
            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                if (is_std_async ||
                    (callee && (param_has_async_retained(callee, i) ||
                                param_is_by_value_std_function(callee, i)))) {
                    check_escaping_lambda_expr(call->getArg(i), st, emit_diags);
                }
            }

            // Snapshot pointer-target bindings before `invalidate_mut_ptr_ref_arg` clears them.
            SwapPtrSlot free_swap_ptr0;
            SwapPtrSlot free_swap_ptr1;
            if (is_free_swap) {
                free_swap_ptr0 = resolve_swap_ptr_slot(call->getArg(0), st);
                free_swap_ptr1 = resolve_swap_ptr_slot(call->getArg(1), st);
            }

            if (free_iter_move_arg &&
                !ptr_expr_evaluates_direct_target_lvalue(free_iter_move_arg)) {
                check_moved_ptr_deref(free_iter_move_arg, call->getExprLoc(),
                                      call->getSourceRange(), st, emit_diags);
                check_invalidated_alias_ptr_deref(free_iter_move_arg, call->getExprLoc(),
                                                  call->getSourceRange(), st, emit_diags);
            }

            // Check (b)/(e): non-const T&& parameters consume std::move(x) (except
            // identity-reference wrappers like std::move/forward/as_const).
            if (callee && !is_std_identity_ref_call(call) && !free_iter_move_arg) {
                const bool is_tuple_factory =
                    callee->isInStdNamespace() && callee->getIdentifier() &&
                    (callee->getName() == "make_pair" || callee->getName() == "make_tuple");
                for (unsigned i = 0; i < call->getNumArgs() && i < callee->getNumParams(); ++i) {
                    const ParmVarDecl* param = callee->getParamDecl(i);
                    if (param && param->getType()->isRValueReferenceType() &&
                        !param->getType().getNonReferenceType().isConstQualified() &&
                        !is_ref_tuple_factory) {
                        if (!(is_shared_ptr_cast && is_dynamic_ptr_cast)) {
                            consume_moved_expr(call->getArg(i), st);
                        } else {
                            consume_temp_smart_ptr_expr(call->getArg(i), st);
                        }
                        if (!is_std_exchange && !is_free_swap && !is_free_iter_swap &&
                            !is_shared_ptr_cast) {
                            consume_smart_ptr_move_arg(call->getArg(i), is_tuple_factory, st);
                        }
                    } else if (param && !param->getType()->isReferenceType()) {
                        consume_temp_smart_ptr_expr(call->getArg(i), st);
                    }
                    apply_out_param_effect(callee, i, call->getArg(i), st);
                    if (!is_ref_tuple_factory && !is_std_exchange && !is_free_iter_swap) {
                        invalidate_mut_ptr_ref_arg(param, call->getArg(i), st);
                    }
                }
            } else if (!callee && call->getCallee()) {
                const QualType cty = call->getCallee()->getType().getCanonicalType();
                const FunctionProtoType* fpt = cty->getAs<FunctionProtoType>();
                if (!fpt && cty->isPointerType()) {
                    fpt = cty->getPointeeType()->getAs<FunctionProtoType>();
                }
                if (fpt) {
                    for (unsigned i = 0; i < call->getNumArgs() && i < fpt->getNumParams(); ++i) {
                        if (!fpt->getParamType(i)->isReferenceType()) {
                            consume_temp_smart_ptr_expr(call->getArg(i), st);
                        }
                    }
                }
            }

            // `std::exchange(obj, new_val)` replaces `obj` with `new_val` and returns `obj`'s
            // pre-exchange value.
            if (is_std_exchange) {
                if (exchange_old_ref_lambda) {
                    st.exchange_ref_lambdas.insert(call);
                } else {
                    st.exchange_ref_lambdas.erase(call);
                }
                if (exchange_old_local_borrow) {
                    st.exchange_local_borrows.insert(call);
                } else {
                    st.exchange_local_borrows.erase(call);
                }
                if (!exchange_old_capture.empty()) {
                    st.exchange_captures[call] = std::move(exchange_old_capture);
                } else {
                    st.exchange_captures.erase(call);
                }
                if (exchange_old_alias) {
                    st.exchange_aliases[call] = std::move(*exchange_old_alias);
                } else {
                    st.exchange_aliases.erase(call);
                }
                if (!exchange_old_tuple_elems.empty()) {
                    st.exchange_tuple_elem_aliases[call] = std::move(exchange_old_tuple_elems);
                } else {
                    st.exchange_tuple_elem_aliases.erase(call);
                }
                if (!exchange_old_ptr_keys.keys.empty()) {
                    st.exchange_ptr_aliases[call] = std::move(exchange_old_ptr_keys);
                } else {
                    st.exchange_ptr_aliases.erase(call);
                }
                if (!exchange_old_alias_ptrs.targets.empty()) {
                    st.exchange_alias_ptrs[call] = std::move(exchange_old_alias_ptrs);
                } else {
                    st.exchange_alias_ptrs.erase(call);
                }
                const CallbackSlotTargetSet ex_targets =
                    resolve_callback_targets(call->getArg(0), st);
                const bool tracks_ex_target =
                    !ex_targets.targets.empty() && !ex_targets.may_be_unknown;
                if (ex_targets.may_escape ||
                    (!tracks_ex_target && is_std_function_expr(call->getArg(0)))) {
                    check_escaping_lambda_expr(call->getArg(1), st, emit_diags);
                }
                TupleElementCallbackRefList ex_tuple_cb_refs;
                extract_tuple_elem_callback_refs(call->getArg(0), st, ex_tuple_cb_refs);
                if (!ex_tuple_cb_refs.empty()) {
                    assign_tuple_elem_callback_refs(ex_tuple_cb_refs, call->getArg(1), st,
                                                    emit_diags);
                }
                if (!ex_targets.targets.empty()) {
                    update_ref_lambda_for_targets(ex_targets, call->getArg(1), st);
                }
                const MovableTargets obj_movable = resolve_movable_targets(call->getArg(0), st);
                if (obj_movable.is_must_alias && obj_movable.keys.size() == 1) {
                    st.set_move_key(obj_movable.keys[0], exchange_incoming);
                } else {
                    for (const ContainerKey& k : obj_movable.keys) {
                        st.join_move_key(k, exchange_incoming);
                    }
                }
                const QualType arg0_ty =
                    call->getArg(0)->getType().getNonReferenceType().getCanonicalType();
                if (arg0_ty->isRecordType() && !is_non_owning_view_type(arg0_ty) &&
                    !is_non_owning_element_proxy_type(arg0_ty) &&
                    !is_iterator_like_type(arg0_ty)) {
                    ContainerKeyList cks;
                    extract_container_keys(call->getArg(0), st, cks);
                    st.invalidate_containers(cks);
                    const CXXRecordDecl* ex_rd = arg0_ty->getAsCXXRecordDecl();
                    if (is_std_owning_smart_ptr_record(ex_rd)) {
                        const bool arg0_is_shared = is_std_shared_ptr_record(ex_rd);
                        const bool arg0_may_unknown =
                            expr_container_may_be_unknown(call->getArg(0), st);
                        const Expr* ex_arg1 = call->getArg(1);
                        const bool arg1_moves = ex_arg1 && !ex_arg1->isLValue();
                        ContainerKeyList arg1_src_cks;
                        bool arg1_src_may_unknown = false;
                        SmartPtrPointeeState new_sp_state = extract_smart_ptr_value_pointees(
                            ex_arg1, arg0_is_shared, ex_arg1, st, &arg1_src_cks,
                            &arg1_src_may_unknown,
                            /*materialize_src_if_shared=*/!arg1_moves && arg0_is_shared);
                        if (arg1_moves && !arg1_src_cks.empty() &&
                            !(!arg0_may_unknown && !arg1_src_may_unknown &&
                              is_same_single_exact_container(cks, arg1_src_cks))) {
                            const CXXRecordDecl* arg1_rd = unwrapped_receiver_record(ex_arg1, false);
                            detach_smart_ptr_owners(arg1_src_cks, arg1_src_may_unknown,
                                                    is_std_shared_ptr_record(arg1_rd), st);
                        }
                        assign_smart_ptr_owners(cks, arg0_may_unknown, new_sp_state, st);
                        if (exchange_old_smart_ptr) {
                            if (discarded_smart_ptr_exprs.count(call) &&
                                !cfg_temp_dtor_subexprs.count(call)) {
                                const ContainerKeyList empty_excl;
                                invalidate_smart_ptr_pointees(exchange_old_smart_ptr->keys,
                                                              arg0_is_shared, empty_excl, st);
                                st.expr_pointees.erase(call);
                            } else {
                                st.expr_pointees[call] = std::move(*exchange_old_smart_ptr);
                            }
                        }
                    } else if (is_std_weak_ptr_record(ex_rd)) {
                        const bool arg0_may_unknown =
                            expr_container_may_be_unknown(call->getArg(0), st);
                        const Expr* ex_arg1 = call->getArg(1);
                        const bool arg1_moves = ex_arg1 && !ex_arg1->isLValue();
                        ContainerKeyList arg1_src_cks;
                        bool arg1_src_may_unknown = false;
                        SmartPtrPointeeState new_wp_state = extract_weak_ptr_value_pointees(
                            ex_arg1, st, &arg1_src_cks, &arg1_src_may_unknown);
                        if (arg1_moves && !arg1_src_cks.empty() &&
                            !(!arg0_may_unknown && !arg1_src_may_unknown &&
                              is_same_single_exact_container(cks, arg1_src_cks))) {
                            detach_weak_ptr_owners(arg1_src_cks, arg1_src_may_unknown, st);
                        }
                        assign_weak_ptr_owners(cks, arg0_may_unknown, new_wp_state, st);
                        if (exchange_old_weak_ptr) {
                            st.weak_expr_pointees[call] = std::move(*exchange_old_weak_ptr);
                        }
                    } else if (!cks.empty()) {
                        const bool arg0_may_unknown =
                            expr_container_may_be_unknown(call->getArg(0), st);
                        SmartPtrPointeeState old_container_sp;
                        bool has_old_container_sp = false;
                        for (const auto& entry : st.smart_ptr_pointees) {
                            bool matched = false;
                            for (const ContainerKey& ck : cks) {
                                if (entry.first.steps.size() > ck.steps.size() &&
                                    ck.is_prefix_of(entry.first)) {
                                    matched = true;
                                    break;
                                }
                            }
                            if (!matched) continue;
                            if (!has_old_container_sp) {
                                old_container_sp = entry.second;
                                has_old_container_sp = true;
                            } else {
                                old_container_sp.add_container_element(
                                    entry.second, /*exact_container=*/!arg0_may_unknown);
                            }
                        }
                        if (discarded_smart_ptr_exprs.count(call) &&
                            !cfg_temp_dtor_subexprs.count(call)) {
                            handle_container_smart_ptr_assignment(
                                call->getArg(0), call->getArg(1), nullptr, cks, ex_rd, st);
                            st.expr_pointees.erase(call);
                        } else {
                            // Remove old entries from arg0 without invalidating them (they move
                            // into the returned prvalue), then install new_val's entries.
                            if (is_exact_single_container_key(cks) && !arg0_may_unknown) {
                                st.smart_ptr_pointees.erase(
                                    std::remove_if(
                                        st.smart_ptr_pointees.begin(), st.smart_ptr_pointees.end(),
                                        [&](const std::pair<ContainerKey, SmartPtrPointeeState>&
                                                entry) {
                                            return entry.first.steps.size() > cks[0].steps.size() &&
                                                   cks[0].is_prefix_of(entry.first);
                                        }),
                                    st.smart_ptr_pointees.end());
                            }
                            handle_container_smart_ptr_assignment(
                                call->getArg(0), call->getArg(1), nullptr, cks, ex_rd, st);
                            if (has_old_container_sp) {
                                st.expr_pointees[call] = std::move(old_container_sp);
                            }
                        }
                    }
                }
                const AliasVarTargets obj_alias = resolve_alias_var_targets(call->getArg(0), st);
                if (is_non_owning_element_proxy_type(arg0_ty)) {
                    // Proxy assignment writes through to the underlying element without rebinding.
                } else if (!obj_alias.targets.empty()) {
                    update_alias_targets(obj_alias,
                                         call->getArg(0)->getType().getNonReferenceType(),
                                         call->getArg(1), st);
                } else if (const std::optional<TupleElemAccess> obj_tuple_elem =
                               extract_tuple_elem_access(call->getArg(0), st);
                           obj_tuple_elem && !obj_tuple_elem->elem_is_ref) {
                    update_tuple_elem_for_targets(obj_tuple_elem->targets, obj_tuple_elem->index,
                                                  obj_tuple_elem->elem_type, call->getArg(1), st);
                } else {
                    TupleElementAliasRefList obj_tuple_alias_refs;
                    extract_tuple_elem_alias_refs(call->getArg(0), st, obj_tuple_alias_refs);
                    if (!obj_tuple_alias_refs.empty()) {
                        assign_tuple_elem_refs(obj_tuple_alias_refs, call->getArg(1), st);
                    }
                    const TupleVarTargets obj_tuple_vars =
                        resolve_tuple_var_targets(call->getArg(0), st);
                    if (!obj_tuple_vars.vars.empty()) {
                        update_whole_tuple_for_targets(obj_tuple_vars, call->getArg(1), st);
                    }
                }
            }

            // `swap(a, b)` (including `std::swap`, free `std::ranges::swap`, and ADL `swap`)
            // exchanges move/alias/callback states and mutates both containers.
            if (is_free_swap) {
                transfer_free_swap_effects(call->getArg(0), call->getArg(1), st, emit_diags,
                                           free_swap_ptr0, free_swap_ptr1);
            } else if (is_free_iter_swap) {
                transfer_iter_swap_effects(call->getArg(0), call->getArg(1), st, emit_diags);
            }

            // C++20 `std::erase(c, val)` / `std::erase_if(c, pred)` mutate container `c`.
            if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                (callee->getName() == "erase" || callee->getName() == "erase_if") &&
                call->getNumArgs() >= 2) {
                ContainerKeyList cks;
                extract_container_keys(call->getArg(0), st, cks);
                st.invalidate_containers(cks);
                destroy_container_elem_smart_ptrs(
                    cks, expr_container_may_be_unknown(call->getArg(0), st),
                    unwrapped_receiver_record(call->getArg(0), false), /*whole_container=*/false,
                    st);
            }

            // Standard `std::shared_ptr` cast functions (`static_pointer_cast`,
            // `dynamic_pointer_cast`, `const_pointer_cast`, `reinterpret_pointer_cast`):
            // propagate both shared control-block ownership and stored-pointer identity.
            if (is_shared_ptr_cast) {
                const Expr* arg0 = call->getArg(0);
                const ParmVarDecl* param0 =
                    (callee && callee->getNumParams() >= 1) ? callee->getParamDecl(0) : nullptr;
                const bool moves_src =
                    param0 && param0->getType()->isRValueReferenceType() &&
                    !param0->getType().getNonReferenceType().isConstQualified();
                ContainerKeyList src_cks;
                bool src_may_unknown = false;
                SmartPtrPointeeState cast_state = extract_smart_ptr_value_pointees(
                    arg0, /*is_shared=*/true, call, st, &src_cks, &src_may_unknown,
                    /*materialize_src_if_shared=*/!moves_src || is_dynamic_ptr_cast);
                const bool dynamic_may_fail =
                    is_dynamic_ptr_cast && dynamic_pointer_cast_may_fail(call, cast_state);
                if (dynamic_may_fail) {
                    // `std::dynamic_pointer_cast` returns an empty `shared_ptr` on failure,
                    // so the result cannot guarantee ownership of the source pointee.
                    cast_state.may_be_empty = true;
                    cast_state.guaranteed_shared_keys.clear();
                }
                if (moves_src && !src_cks.empty()) {
                    if (dynamic_may_fail) {
                        // C++20 `dynamic_pointer_cast(shared_ptr<U>&&)` only moves from the
                        // source on cast success; weakly join empty so the source no longer
                        // must-owns the pointee while retaining its possible key if cast fails.
                        const SmartPtrPointeeState empty_state =
                            SmartPtrPointeeState::make_empty(/*shared=*/true);
                        for (const ContainerKey& ck : src_cks) {
                            weak_join_smart_ptr_pointee(ck, empty_state, st);
                        }
                    } else {
                        detach_smart_ptr_owners(src_cks, src_may_unknown, /*is_shared=*/true, st);
                    }
                }
                if (discarded_smart_ptr_exprs.count(call) && !cfg_temp_dtor_subexprs.count(call)) {
                    const ContainerKeyList empty_excl;
                    invalidate_smart_ptr_pointees(cast_state.keys, /*is_shared=*/true, empty_excl,
                                                  st);
                    st.expr_pointees.erase(call);
                } else {
                    st.expr_pointees[call] = std::move(cast_state);
                }
            }

            record_prvalue_smart_ptr_call_pointee(call, st);
            if (is_noreturn_call(call)) st.terminated = true;
            return;
        }

        if (const auto* del = dyn_cast<CXXDeleteExpr>(s)) {
            if (const Expr* arg = del->getArgument()) {
                check_and_transfer(arg, st, emit_diags, current_fn, cfg_stmts, unevaluated_stmts,
                                   false);
                if (!st.halted()) {
                    SmartPtrPointeeState del_pointees;
                    extract_raw_ptr_pointee_keys(arg, st, del_pointees);
                    if (!del_pointees.keys.empty()) {
                        st.invalidate_containers(del_pointees.keys);
                    }
                    TrackedKeySet ptr_keys;
                    extract_container_ptr_keys(arg, st, ptr_keys);
                    if (!ptr_keys.keys.empty()) {
                        st.invalidate_containers(ptr_keys.keys);
                    }
                }
            }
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
                                const llvm::DenseSet<const Stmt*>& unevaluated_stmts,
                                CfgState* pre_last_state = nullptr,
                                CfgState* eh_pre_state = nullptr) {
        auto maybe_record_throwing_stmt_pre_state = [&](const Stmt* s) {
            if (!eh_pre_state || !s) return;
            const auto* expr = dyn_cast<Expr>(s);
            if (!expr) return;
            const Expr* stripped = strip_transparent(expr);
            if (const auto* ctor = dyn_cast_or_null<CXXConstructExpr>(stripped)) {
                if (!is_nothrow_ctor_expr(ctor)) {
                    eh_pre_state->join_from(cur);
                }
            }
        };
        for (const CFGElement& elem : *b) {
            if (cur.halted()) break;
            if (const auto cfg_init = elem.getAs<CFGInitializer>()) {
                if (const CXXCtorInitializer* init = cfg_init->getInitializer()) {
                    if (const Expr* init_expr = init->getInit()) {
                        if (!unevaluated_stmts.count(init_expr)) {
                            if (pre_last_state) *pre_last_state = cur;
                            maybe_record_throwing_stmt_pre_state(init_expr);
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
                if (!unevaluated_stmts.count(cfg_s) && !deferred_comma_exprs.count(cfg_s)) {
                    if (pre_last_state) *pre_last_state = cur;
                    maybe_record_throwing_stmt_pre_state(cfg_s);
                    check_and_transfer(cfg_s, cur, emit_diags, fn, cfg_stmts, unevaluated_stmts,
                                       true);
                }
            } else if (const auto cfg_life = elem.getAs<CFGLifetimeEnds>()) {
                destroy_local_var_at_scope_exit(cfg_life->getVarDecl(), cur);
            } else if (const auto cfg_tdtor = elem.getAs<CFGTemporaryDtor>()) {
                destroy_temporary_at_full_expr_end(cfg_tdtor->getBindTemporaryExpr(), cur);
            }
        }
        if (!cur.halted() && !b->getTerminator().isTemporaryDtorsBranch()) {
            if (const Stmt* term = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(term) && !unevaluated_stmts.count(term)) {
                    if (pre_last_state) *pre_last_state = cur;
                    maybe_record_throwing_stmt_pre_state(term);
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
            if (qt->isReferenceType() || is_non_owning_view_type(qt) ||
                is_non_owning_element_proxy_type(qt)) {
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
        UnevaluatedStmtCollector uneval_collector(unevaluated_stmts);
        if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fn)) {
            for (const CXXCtorInitializer* init : ctor->inits()) {
                if (init && init->getInit()) {
                    uneval_collector.TraverseStmt(init->getInit());
                }
            }
        }
        uneval_collector.TraverseStmt(cfg_body);

        discarded_smart_ptr_exprs.clear();
        DiscardedSmartPtrCollector discarded_collector(discarded_smart_ptr_exprs);
        discarded_collector.TraverseStmt(cfg_body);

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.AddLifetime = true;
        opts.AddInitializers = true;
        opts.AddEHEdges = true;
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
                if (s && !is_spurious_nothrow_eh_edge(b, s) && !reachable.test(s->getBlockID())) {
                    reachable.set(s->getBlockID());
                    stack.push_back(s);
                }
            }
        }

        // Collect top-level CFGStmt pointers so parent expressions do not re-evaluate
        // sub-expressions that were already evaluated in their own CFG blocks.
        // Also record `std::get<I>(pair)` calls that appear directly as the LHS of an
        // assignment (`std::get<0>(res) = m.begin()`), as the initializer of a local
        // reference to a trackable alias slot (`auto& it = std::get<0>(res);`), or as the
        // operand of `&`/`std::addressof` (`auto* pit = &std::get<0>(res);`), since Clang's
        // CFG emits the call as its own CFGStmt before the enclosing expression.
        llvm::DenseSet<const Stmt*> cfg_stmts;
        assign_lhs_std_get_calls.clear();
        suppressed_uam_subobject_calls.clear();
        deferred_comma_exprs.clear();
        cfg_temp_dtor_exprs.clear();
        cfg_temp_dtor_subexprs.clear();
        auto record_deferred_comma_lvalue = [&](auto& self_lv, auto& self_ptr, const Expr* e,
                                                bool in_comma) -> bool {
            llvm::SmallVector<const Expr*, 4> wrappers;
            while (e) {
                e = strip_transparent(e);
                if (!e) return false;
                if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
                    switch (ice->getCastKind()) {
                        case CK_LValueToRValue:
                        case CK_NoOp:
                        case CK_DerivedToBase:
                        case CK_UncheckedDerivedToBase:
                        case CK_BaseToDerived:
                        case CK_BitCast:
                        case CK_AddressSpaceConversion:
                            if (in_comma) wrappers.push_back(ice);
                            e = ice->getSubExpr();
                            continue;
                        default:
                            break;
                    }
                }
                break;
            }
            if (!e) return false;
            auto mark_if_in_comma = [&](bool matched) -> bool {
                if (matched && in_comma) {
                    for (const Expr* w : wrappers) deferred_comma_exprs.insert(w);
                    deferred_comma_exprs.insert(e);
                }
                return matched;
            };
            if (isa<DeclRefExpr>(e)) return mark_if_in_comma(true);
            if (const auto* me = dyn_cast<MemberExpr>(e)) {
                return mark_if_in_comma(isa_and_nonnull<FieldDecl>(me->getMemberDecl()));
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (is_std_identity_ref_call(call)) {
                    return mark_if_in_comma(self_lv(self_lv, self_ptr, call->getArg(0), in_comma));
                }
                if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                    return mark_if_in_comma(self_ptr(self_lv, self_ptr, iter_arg, in_comma));
                }
                // `std::get` calls are suppressed via `assign_lhs_std_get_calls`; deferring the
                // enclosing `BO_Comma` (without hiding the call itself) is sufficient.
                return extract_std_get_index(call).has_value();
            }
            if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
                const bool t = self_lv(self_lv, self_ptr, cond->getTrueExpr(), in_comma);
                const bool f = self_lv(self_lv, self_ptr, cond->getFalseExpr(), in_comma);
                return mark_if_in_comma(t || f);
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    if (self_lv(self_lv, self_ptr, bo->getRHS(), /*in_comma=*/true)) {
                        if (in_comma) {
                            for (const Expr* w : wrappers) deferred_comma_exprs.insert(w);
                        }
                        deferred_comma_exprs.insert(bo);
                        return true;
                    }
                }
                return false;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
                if (uo->getOpcode() == UO_Deref) {
                    return mark_if_in_comma(
                        self_ptr(self_lv, self_ptr, uo->getSubExpr(), in_comma));
                }
                return false;
            }
            if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
                return mark_if_in_comma(self_ptr(self_lv, self_ptr, ase->getBase(), in_comma));
            }
            return false;
        };
        auto record_deferred_comma_ptr = [&](auto& self_lv, auto& self_ptr, const Expr* e,
                                             bool in_comma) -> bool {
            llvm::SmallVector<const Expr*, 4> wrappers;
            while (e) {
                e = strip_transparent(e);
                if (!e) return false;
                if (const auto* cast = dyn_cast<CastExpr>(e)) {
                    switch (cast->getCastKind()) {
                        case CK_LValueToRValue:
                        case CK_NoOp:
                        case CK_DerivedToBase:
                        case CK_UncheckedDerivedToBase:
                        case CK_BaseToDerived:
                        case CK_AddressSpaceConversion:
                            if (in_comma) wrappers.push_back(cast);
                            e = cast->getSubExpr();
                            continue;
                        default:
                            return false;
                    }
                }
                break;
            }
            if (!e) return false;
            auto mark_if_in_comma = [&](bool matched) -> bool {
                if (matched && in_comma) {
                    for (const Expr* w : wrappers) deferred_comma_exprs.insert(w);
                    deferred_comma_exprs.insert(e);
                }
                return matched;
            };
            if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
                const bool t = self_ptr(self_lv, self_ptr, cond->getTrueExpr(), in_comma);
                const bool f = self_ptr(self_lv, self_ptr, cond->getFalseExpr(), in_comma);
                return mark_if_in_comma(t || f);
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    if (self_ptr(self_lv, self_ptr, bo->getRHS(), /*in_comma=*/true)) {
                        if (in_comma) {
                            for (const Expr* w : wrappers) deferred_comma_exprs.insert(w);
                        }
                        deferred_comma_exprs.insert(bo);
                        return true;
                    }
                }
                return false;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
                if (uo->getOpcode() == UO_AddrOf) {
                    return mark_if_in_comma(self_lv(self_lv, self_ptr, uo->getSubExpr(), in_comma));
                }
                return false;
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (call->getNumArgs() == 1) {
                    if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call)) {
                        return mark_if_in_comma(
                            self_ptr(self_lv, self_ptr, call->getArg(0), in_comma));
                    }
                    if (const FunctionDecl* callee = call->getDirectCallee()) {
                        const bool is_addressof =
                            (callee->isInStdNamespace() && callee->getIdentifier() &&
                             callee->getName() == "addressof") ||
                            callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                        if (is_addressof) {
                            return mark_if_in_comma(
                                self_lv(self_lv, self_ptr, call->getArg(0), in_comma));
                        }
                    }
                }
            }
            return false;
        };
        auto defer_comma_lvalue = [&](const Expr* expr) {
            record_deferred_comma_lvalue(record_deferred_comma_lvalue, record_deferred_comma_ptr,
                                         expr, /*in_comma=*/false);
        };
        auto defer_comma_ptr = [&](const Expr* expr) {
            record_deferred_comma_ptr(record_deferred_comma_lvalue, record_deferred_comma_ptr,
                                      expr, /*in_comma=*/false);
        };
        auto is_uam_subobject_access_call = [&](const CallExpr* call) -> bool {
            if (!call) return false;
            if (extract_std_get_index(call).has_value()) return true;
            if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(call)) {
                return ocall->getOperator() == OO_Subscript && ocall->getNumArgs() >= 2;
            }
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                const CXXMethodDecl* md = mcall->getMethodDecl();
                if (md && md->getIdentifier()) {
                    const llvm::StringRef name = md->getName();
                    return (name == "at" && mcall->getNumArgs() >= 1) ||
                           (name == "front" && mcall->getNumArgs() == 0);
                }
            }
            return false;
        };
        auto record_suppressed_uam_subobject_lv = [&](auto& self_lv, auto& self_ptr,
                                                    const Expr* e) -> void {
            e = strip_place_casts(e);
            if (!e) return;
            if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
                self_lv(self_lv, self_ptr, cond->getTrueExpr());
                self_lv(self_lv, self_ptr, cond->getFalseExpr());
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    self_lv(self_lv, self_ptr, bo->getRHS());
                }
                return;
            }
            if (const auto* me = dyn_cast<MemberExpr>(e)) {
                if (!me->isArrow()) self_lv(self_lv, self_ptr, me->getBase());
                return;
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (is_std_identity_ref_call(call)) {
                    self_lv(self_lv, self_ptr, call->getArg(0));
                    return;
                }
                if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                    self_ptr(self_lv, self_ptr, iter_arg);
                    return;
                }
                if (is_uam_subobject_access_call(call) &&
                    is_trackable_movable_type(call->getType())) {
                    suppressed_uam_subobject_calls.insert(call);
                    if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                        const auto* mme =
                            dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                        if (!mme || !mme->isArrow()) {
                            self_lv(self_lv, self_ptr, mcall->getImplicitObjectArgument());
                        }
                    } else if (call->getNumArgs() >= 1) {
                        self_lv(self_lv, self_ptr, call->getArg(0));
                    }
                }
            }
        };
        auto record_suppressed_uam_subobject_p = [&](auto& self_lv, auto& self_ptr,
                                                   const Expr* e) -> void {
            while (e) {
                e = strip_transparent(e);
                if (!e) return;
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
                            return;
                    }
                }
                break;
            }
            if (!e) return;
            if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
                self_ptr(self_lv, self_ptr, cond->getTrueExpr());
                self_ptr(self_lv, self_ptr, cond->getFalseExpr());
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    self_ptr(self_lv, self_ptr, bo->getRHS());
                }
                return;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
                if (uo->getOpcode() == UO_AddrOf) {
                    self_lv(self_lv, self_ptr, uo->getSubExpr());
                }
                return;
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (call->getNumArgs() == 1) {
                    if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call)) {
                        self_ptr(self_lv, self_ptr, call->getArg(0));
                        return;
                    }
                    if (const FunctionDecl* callee = call->getDirectCallee()) {
                        const bool is_addressof =
                            (callee->isInStdNamespace() && callee->getIdentifier() &&
                             callee->getName() == "addressof") ||
                            callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                        if (is_addressof) {
                            self_lv(self_lv, self_ptr, call->getArg(0));
                        }
                    }
                }
            }
        };
        auto record_suppressed_uam_subobject = [&](const Expr* expr) {
            record_suppressed_uam_subobject_lv(record_suppressed_uam_subobject_lv,
                                               record_suppressed_uam_subobject_p, expr);
        };
        auto record_suppressed_uam_subobject_ptr = [&](const Expr* expr) {
            record_suppressed_uam_subobject_p(record_suppressed_uam_subobject_lv,
                                              record_suppressed_uam_subobject_p, expr);
        };
        auto defer_comma_out_param = [&](const FunctionDecl* callee, unsigned pidx,
                                         const Expr* arg) {
            if (!callee || !arg || !param_is_out_param(callee, pidx)) return;
            const ParmVarDecl* param =
                (pidx < callee->getNumParams()) ? callee->getParamDecl(pidx) : nullptr;
            if (param && param->getType().getCanonicalType()->isPointerType()) {
                record_suppressed_uam_subobject_ptr(arg);
                defer_comma_ptr(arg);
            } else {
                record_suppressed_uam_subobject(arg);
                defer_comma_lvalue(arg);
            }
        };
        auto record_suppressed_std_get_lv = [&](auto& self_lv, auto& self_ptr, const Expr* e,
                                                bool require_trackable) -> void {
            e = strip_place_casts(e);
            if (!e) return;
            if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
                self_lv(self_lv, self_ptr, cond->getTrueExpr(), require_trackable);
                self_lv(self_lv, self_ptr, cond->getFalseExpr(), require_trackable);
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    self_lv(self_lv, self_ptr, bo->getRHS(), require_trackable);
                }
                return;
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (is_std_identity_ref_call(call)) {
                    self_lv(self_lv, self_ptr, call->getArg(0), require_trackable);
                    return;
                }
                if (const Expr* iter_arg = extract_iter_move_arg(call)) {
                    self_ptr(self_lv, self_ptr, iter_arg);
                    return;
                }
                if (extract_std_get_index(call).has_value()) {
                    if (!require_trackable ||
                        can_hold_container_alias(call->getType().getNonReferenceType())) {
                        assign_lhs_std_get_calls.insert(call);
                    }
                }
            }
        };
        auto record_suppressed_std_get_p = [&](auto& self_lv, auto& self_ptr,
                                               const Expr* e) -> void {
            while (e) {
                e = strip_transparent(e);
                if (!e) return;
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
                            return;
                    }
                }
                break;
            }
            if (!e) return;
            if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
                self_ptr(self_lv, self_ptr, cond->getTrueExpr());
                self_ptr(self_lv, self_ptr, cond->getFalseExpr());
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    self_ptr(self_lv, self_ptr, bo->getRHS());
                }
                return;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
                if (uo->getOpcode() == UO_AddrOf) {
                    self_lv(self_lv, self_ptr, uo->getSubExpr(), /*require_trackable=*/true);
                }
                return;
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (call->getNumArgs() == 1) {
                    if (is_std_identity_ref_call(call) || is_std_pointer_identity_call(call)) {
                        self_ptr(self_lv, self_ptr, call->getArg(0));
                        return;
                    }
                    if (const FunctionDecl* callee = call->getDirectCallee()) {
                        const bool is_addressof =
                            (callee->isInStdNamespace() && callee->getIdentifier() &&
                             callee->getName() == "addressof") ||
                            callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                        if (is_addressof) {
                            self_lv(self_lv, self_ptr, call->getArg(0),
                                    /*require_trackable=*/true);
                        }
                    }
                }
            }
        };
        auto record_suppressed_std_get = [&](const Expr* expr, bool require_trackable) {
            record_suppressed_std_get_lv(record_suppressed_std_get_lv, record_suppressed_std_get_p,
                                         expr, require_trackable);
        };
        auto record_suppressed_std_get_ptr = [&](const Expr* expr) {
            record_suppressed_std_get_p(record_suppressed_std_get_lv, record_suppressed_std_get_p,
                                        expr);
        };
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            for (const CFGElement& elem : *b) {
                if (const auto cfg_tdtor = elem.getAs<CFGTemporaryDtor>()) {
                    if (const CXXBindTemporaryExpr* bte = cfg_tdtor->getBindTemporaryExpr()) {
                        cfg_temp_dtor_exprs.insert(bte);
                        if (const Expr* raw_sub = bte->getSubExpr()) {
                            cfg_temp_dtor_subexprs.insert(raw_sub);
                            if (const Expr* stripped_sub =
                                    strip_smart_ptr_value_wrappers(raw_sub)) {
                                cfg_temp_dtor_subexprs.insert(stripped_sub);
                            }
                        }
                    }
                    continue;
                }
                if (const auto cfg_stmt = elem.getAs<CFGStmt>()) {
                    const Stmt* cs = cfg_stmt->getStmt();
                    cfg_stmts.insert(cs);
                    if (const auto* bo = dyn_cast<BinaryOperator>(cs)) {
                        if (bo->getOpcode() == BO_Assign) {
                            record_suppressed_std_get(bo->getLHS(), /*require_trackable=*/false);
                            record_suppressed_uam_subobject(bo->getLHS());
                            defer_comma_lvalue(bo->getLHS());
                            const QualType lty =
                                bo->getLHS()->getType().getNonReferenceType().getCanonicalType();
                            if (lty->isPointerType() && !lty->isFunctionPointerType()) {
                                record_suppressed_std_get_ptr(bo->getRHS());
                                record_suppressed_uam_subobject_ptr(bo->getRHS());
                                defer_comma_ptr(bo->getRHS());
                            }
                        }
                    } else if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(cs)) {
                        const FunctionDecl* callee = ocall->getDirectCallee();
                        const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                        if (ocall->getOperator() == OO_Equal && ocall->getNumArgs() == 2) {
                            record_suppressed_std_get(ocall->getArg(0),
                                                      /*require_trackable=*/false);
                            record_suppressed_uam_subobject(ocall->getArg(0));
                            defer_comma_lvalue(ocall->getArg(0));
                        } else {
                            const std::optional<StdAlgorithmCall> ranges_alg =
                                decode_std_algorithm_call(ocall);
                            const bool is_ranges_swap =
                                ranges_alg && ranges_alg->is_ranges && ranges_alg->name == "swap" &&
                                ranges_alg->num_args == 2;
                            const bool is_ranges_iter_swap =
                                ranges_alg && ranges_alg->is_ranges &&
                                ranges_alg->name == "iter_swap" && ranges_alg->num_args == 2;
                            const unsigned arg_offset =
                                (md && !md->isExplicitObjectMemberFunction()) ? 1u : 0u;
                            const unsigned first_out_arg = md ? 1u : 0u;
                            for (unsigned i = 0; i < ocall->getNumArgs(); ++i) {
                                if (is_ranges_swap && i >= ranges_alg->first_arg) {
                                    record_suppressed_uam_subobject(ocall->getArg(i));
                                    defer_comma_lvalue(ocall->getArg(i));
                                } else if (is_ranges_iter_swap && i >= ranges_alg->first_arg) {
                                    record_suppressed_uam_subobject_ptr(ocall->getArg(i));
                                    defer_comma_ptr(ocall->getArg(i));
                                } else if (callee && i >= first_out_arg) {
                                    defer_comma_out_param(callee, i - arg_offset,
                                                          ocall->getArg(i));
                                }
                            }
                        }
                    } else if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(cs)) {
                        const CXXMethodDecl* md = mcall->getMethodDecl();
                        const Expr* obj = mcall->getImplicitObjectArgument();
                        const auto* me =
                            dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                        const bool is_arrow = me && me->isArrow();
                        if (md && md->getOverloadedOperator() == OO_Equal) {
                            record_suppressed_std_get(obj, /*require_trackable=*/false);
                            if (is_arrow) {
                                record_suppressed_uam_subobject_ptr(obj);
                                defer_comma_ptr(obj);
                            } else {
                                record_suppressed_uam_subobject(obj);
                                defer_comma_lvalue(obj);
                            }
                        } else if (md) {
                            const unsigned param_offset =
                                md->isExplicitObjectMemberFunction() ? 1u : 0u;
                            const bool is_member_swap =
                                md->getIdentifier() && md->getName() == "swap" && obj &&
                                mcall->getNumArgs() == 1 && param_offset < md->getNumParams() &&
                                md->getParamDecl(param_offset)->getType()->isLValueReferenceType() &&
                                !md->getParamDecl(param_offset)
                                     ->getType()
                                     .getNonReferenceType()
                                     .isConstQualified();
                            const bool is_resetting =
                                obj &&
                                ((md->getIdentifier() && is_resetting_method_name(md->getName())) ||
                                 std_array_fill_descendant_depth(md) > 0);
                            if (is_member_swap || is_resetting) {
                                if (is_arrow) {
                                    record_suppressed_uam_subobject_ptr(obj);
                                    defer_comma_ptr(obj);
                                } else {
                                    record_suppressed_uam_subobject(obj);
                                    defer_comma_lvalue(obj);
                                }
                            }
                            for (unsigned i = 0; i < mcall->getNumArgs(); ++i) {
                                if (is_member_swap && i == 0) {
                                    record_suppressed_uam_subobject(mcall->getArg(i));
                                    defer_comma_lvalue(mcall->getArg(i));
                                } else {
                                    defer_comma_out_param(md, i + param_offset, mcall->getArg(i));
                                }
                            }
                        }
                    } else if (const auto* ds = dyn_cast<DeclStmt>(cs)) {
                        for (const Decl* d : ds->decls()) {
                            const auto* vd = dyn_cast<VarDecl>(d);
                            if (!vd || !vd->getInit()) continue;
                            const QualType vty = vd->getType();
                            if (vty->isReferenceType()) {
                                record_suppressed_std_get(vd->getInit(),
                                                          /*require_trackable=*/true);
                                record_suppressed_uam_subobject(vd->getInit());
                                defer_comma_lvalue(vd->getInit());
                            } else if (vty->isPointerType() && !vty->isFunctionPointerType()) {
                                record_suppressed_std_get_ptr(vd->getInit());
                                record_suppressed_uam_subobject_ptr(vd->getInit());
                                defer_comma_ptr(vd->getInit());
                            }
                        }
                    } else if (const auto* uo = dyn_cast<UnaryOperator>(cs)) {
                        if (uo->getOpcode() == UO_AddrOf) {
                            record_suppressed_std_get(uo->getSubExpr(),
                                                      /*require_trackable=*/true);
                            record_suppressed_uam_subobject(uo->getSubExpr());
                        }
                    } else if (const auto* ctor = dyn_cast<CXXConstructExpr>(cs)) {
                        const CXXConstructorDecl* cd = ctor->getConstructor();
                        for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                            defer_comma_out_param(cd, i, ctor->getArg(i));
                        }
                    } else if (const auto* call = dyn_cast<CallExpr>(cs)) {
                        if (const FunctionDecl* callee = call->getDirectCallee()) {
                            if (call->getNumArgs() == 1) {
                                const bool is_addressof =
                                    (callee->isInStdNamespace() && callee->getIdentifier() &&
                                     callee->getName() == "addressof") ||
                                    callee->getBuiltinID() == Builtin::BI__builtin_addressof;
                                if (is_addressof) {
                                    record_suppressed_std_get(call->getArg(0),
                                                              /*require_trackable=*/true);
                                    record_suppressed_uam_subobject(call->getArg(0));
                                }
                            }
                            if (callee->isInStdNamespace() && callee->getIdentifier() &&
                                (callee->getName() == "tie" ||
                                 callee->getName() == "forward_as_tuple")) {
                                for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                                    if (call->getArg(i) && call->getArg(i)->isGLValue()) {
                                        record_suppressed_std_get(call->getArg(i),
                                                                  /*require_trackable=*/true);
                                        defer_comma_lvalue(call->getArg(i));
                                    }
                                }
                            }
                            const bool is_free_swap =
                                callee->getIdentifier() && callee->getName() == "swap" &&
                                call->getNumArgs() == 2 &&
                                (callee->isInStdNamespace() || is_in_std_ranges_namespace(callee) ||
                                 (callee->getNumParams() >= 2 &&
                                  callee->getParamDecl(0)->getType()->isLValueReferenceType() &&
                                  !callee->getParamDecl(0)
                                       ->getType()
                                       .getNonReferenceType()
                                       .isConstQualified() &&
                                  callee->getParamDecl(1)->getType()->isLValueReferenceType() &&
                                  !callee->getParamDecl(1)
                                       ->getType()
                                       .getNonReferenceType()
                                       .isConstQualified()));
                            const bool is_free_iter_swap = is_free_iter_swap_call(call);
                            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                                if (is_free_swap) {
                                    record_suppressed_uam_subobject(call->getArg(i));
                                    defer_comma_lvalue(call->getArg(i));
                                } else if (is_free_iter_swap) {
                                    record_suppressed_uam_subobject_ptr(call->getArg(i));
                                    defer_comma_ptr(call->getArg(i));
                                } else {
                                    defer_comma_out_param(callee, i, call->getArg(i));
                                }
                            }
                        }
                    }
                }
            }
        }
        for (const Stmt* s : deferred_comma_exprs) {
            cfg_stmts.erase(s);
        }

        std::vector<CfgState> in_states(num_blocks);
        const unsigned entry_bid = cfg->getEntry().getBlockID();
        in_states[entry_bid].initialized = true;

        // Initialize value parameters as Valid for Check (e), and pointer-to-record parameters
        // with their own storage origin so branch rebinds preserve both origins across joins.
        for (const ParmVarDecl* param : fn->parameters()) {
            if (!param) continue;
            const VarDecl* cparam = canonical_var_decl(param);
            if (is_trackable_movable_decl(cparam)) {
                in_states[entry_bid].move_states[cparam] = MoveState::Valid;
            }
            const QualType pty = cparam->getType().getNonReferenceType().getCanonicalType();
            if (const CXXRecordDecl* prd = pty->getAsCXXRecordDecl();
                is_std_owning_smart_ptr_record(prd)) {
                ContainerKey pk{cparam, {}};
                set_smart_ptr_pointee_exact(
                    pk,
                    SmartPtrPointeeState::make_single(make_default_smart_ptr_pointee_key(pk),
                                                      is_std_shared_ptr_record(prd)),
                    in_states[entry_bid]);
            } else if (is_std_weak_ptr_record(prd)) {
                ContainerKey pk{cparam, {}};
                SmartPtrPointeeState wp_state = SmartPtrPointeeState::make_single(
                    make_default_smart_ptr_pointee_key(pk), /*shared=*/true);
                wp_state.may_be_empty = true;
                set_weak_ptr_pointee_exact(pk, wp_state, in_states[entry_bid]);
            }
            if (const auto* pt = pty->getAs<PointerType>()) {
                const QualType pointee = pt->getPointeeType().getCanonicalType();
                if (pointee->isRecordType() && !is_non_owning_view_type(pointee) &&
                    !is_non_owning_element_proxy_type(pointee) &&
                    !is_iterator_like_type(pointee)) {
                    add_unique_container_key(in_states[entry_bid].ptr_aliases[cparam].keys,
                                             ContainerKey{cparam, {}});
                }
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

            const bool b_is_try_dispatch = isa_and_nonnull<CXXTryStmt>(b->getTerminatorStmt());
            bool has_eh_succ = false;
            if (!b_is_try_dispatch) {
                for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                    const CFGBlock* s = succ.getReachableBlock();
                    if (s && reachable.test(s->getBlockID()) &&
                        isa_and_nonnull<CXXTryStmt>(s->getTerminatorStmt()) &&
                        !is_spurious_nothrow_eh_edge(b, s)) {
                        has_eh_succ = true;
                        break;
                    }
                }
            }

            CfgState pre_last;
            CfgState eh_pre;
            if (has_eh_succ) {
                pre_last = cur;
                process_block_elements(b, cur, false, fn, cfg_stmts, unevaluated_stmts, &pre_last,
                                       &eh_pre);
            } else {
                process_block_elements(b, cur, false, fn, cfg_stmts, unevaluated_stmts);
            }

            // On an implicit exceptional edge from a potentially-throwing call/statement to a
            // try-dispatch block, the call may have thrown before completing its post-call
            // state restoration (e.g., SAFECPP_OUT_PARAM, resetting method, or operator=),
            // or partway through after mutating/consuming arguments. Join the pre-call state
            // (and any pre-states before potentially-throwing constructors in the same block)
            // with the post-call state along the EH edge while keeping the normal successor
            // edge at the post-call state `cur`.
            std::optional<CfgState> eh_cur;
            if (has_eh_succ && !cur.threw) {
                eh_cur = cur;
                eh_cur->join_from(pre_last);
                if (eh_pre.initialized) {
                    eh_cur->join_from(eh_pre);
                }
            }

            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                const CFGBlock* s = succ.getReachableBlock();
                if (!s || !reachable.test(s->getBlockID())) continue;
                if (!cur.threw && is_spurious_nothrow_eh_edge(b, s)) continue;
                if (cur.threw || cur.terminated) {
                    if (s == &cfg->getExit()) continue;
                    const bool is_exception_target =
                        isa_and_nonnull<CXXTryStmt>(s->getTerminatorStmt()) ||
                        isa_and_nonnull<CXXCatchStmt>(s->getLabel());
                    if (!is_exception_target) continue;
                }

                const bool is_eh_dispatch =
                    !b_is_try_dispatch && isa_and_nonnull<CXXTryStmt>(s->getTerminatorStmt());
                const CfgState& edge_state = (is_eh_dispatch && eh_cur) ? *eh_cur : cur;
                const unsigned sid = s->getBlockID();
                if (in_states[sid].join_from(edge_state)) {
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
