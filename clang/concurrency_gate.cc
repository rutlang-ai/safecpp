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
#include "clang/AST/Type.h"
#include "clang/Analysis/CFG.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"

#include <algorithm>
#include <cstdint>
#include <deque>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace {

using namespace clang;

constexpr llvm::StringLiteral kAnnNotSend = "safecpp.not_send";
constexpr llvm::StringLiteral kAnnNotSync = "safecpp.not_sync";
constexpr llvm::StringLiteral kAnnSignalHandler = "safecpp.signal_handler";
constexpr llvm::StringLiteral kAnnSpawnThread = "safecpp.spawn_thread";

constexpr llvm::StringLiteral kDiagNotSend =
    "non-Send type transferred across thread boundary";
constexpr llvm::StringLiteral kDiagNotSync =
    "non-Sync type shared across thread boundary";
constexpr llvm::StringLiteral kDiagStackAddr =
    "stack address or local reference passed across thread boundary";
constexpr llvm::StringLiteral kDiagAtomicLoad =
    "invalid memory_order for atomic load";
constexpr llvm::StringLiteral kDiagAtomicStore =
    "invalid memory_order for atomic store";
constexpr llvm::StringLiteral kDiagAtomicCmpXchg =
    "invalid failure memory_order for atomic compare_exchange";
constexpr llvm::StringLiteral kDiagRelaxedFence =
    "relaxed atomic_thread_fence has no synchronization effect";
constexpr llvm::StringLiteral kDiagSignalUnsafe =
    "call to non-async-signal-safe operation inside signal handler";
constexpr llvm::StringLiteral kDiagTempLockGuard =
    "unnamed temporary lock guard is immediately destroyed";
constexpr llvm::StringLiteral kDiagMutexLeak =
    "mutex locked without matching unlock on exit path";
constexpr llvm::StringLiteral kDiagDoubleLock =
    "double lock of non-recursive mutex on same path";

enum class DiagKind : unsigned {
    NotSend = 1,
    NotSync = 2,
    StackAddr = 3,
    AtomicLoad = 4,
    AtomicStore = 5,
    AtomicCmpXchg = 6,
    RelaxedFence = 7,
    SignalUnsafe = 8,
    TempLockGuard = 9,
    MutexLeak = 10,
    DoubleLock = 11,
};

// ---------------------------------------------------------------------------
// Namespace and annotation helpers
// ---------------------------------------------------------------------------

bool is_in_std_namespace(const DeclContext* dc) {
    while (dc) {
        if (const auto* ls = dyn_cast<LinkageSpecDecl>(dc)) {
            dc = ls->getParent();
            continue;
        }
        if (const auto* ns = dyn_cast<NamespaceDecl>(dc)) {
            if (ns->isStdNamespace()) return true;
            if (ns->isInline()) {
                dc = ns->getParent();
                continue;
            }
            return false;
        }
        return false;
    }
    return false;
}

bool is_global_or_std_context(const DeclContext* dc) {
    while (dc) {
        if (dc->isTranslationUnit()) return true;
        if (const auto* ls = dyn_cast<LinkageSpecDecl>(dc)) {
            dc = ls->getParent();
            continue;
        }
        if (const auto* ns = dyn_cast<NamespaceDecl>(dc)) {
            if (ns->isStdNamespace() || ns->isInline()) {
                dc = ns->getParent();
                continue;
            }
            return false;
        }
        return false;
    }
    return false;
}

bool has_any_annotation(const Decl* decl, llvm::StringRef tag) {
    if (!decl) return false;
    if (safecpp_plugin::has_annotation(decl, tag)) return true;
    for (const Decl* redecl : decl->redecls()) {
        if (safecpp_plugin::has_annotation(redecl, tag)) return true;
    }
    if (const auto* fn = dyn_cast<FunctionDecl>(decl)) {
        if (const FunctionDecl* pat = fn->getTemplateInstantiationPattern()) {
            if (has_any_annotation(pat, tag)) return true;
        }
        if (const FunctionTemplateDecl* ftd = fn->getPrimaryTemplate()) {
            if (has_any_annotation(ftd->getTemplatedDecl(), tag)) return true;
        }
    }
    if (const auto* ctsd = dyn_cast<ClassTemplateSpecializationDecl>(decl)) {
        if (const ClassTemplateDecl* ctd = ctsd->getSpecializedTemplate()) {
            if (has_any_annotation(ctd->getTemplatedDecl(), tag)) return true;
        }
    }
    return false;
}

bool is_std_record_named(const CXXRecordDecl* rd, llvm::StringRef name) {
    if (!rd || !rd->getIdentifier()) return false;
    return rd->getName() == name && is_in_std_namespace(rd->getDeclContext());
}

bool is_std_array_record(const CXXRecordDecl* rd) {
    return is_std_record_named(rd, "array");
}

bool is_std_lock_guard_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier()) return false;
    if (!is_in_std_namespace(rd->getDeclContext())) return false;
    const llvm::StringRef name = rd->getName();
    return name == "lock_guard" || name == "unique_lock" || name == "scoped_lock" ||
           name == "shared_lock";
}

bool is_std_mutex_record(const CXXRecordDecl* rd, bool& is_recursive) {
    if (!rd || !rd->getIdentifier()) return false;
    if (!is_in_std_namespace(rd->getDeclContext())) return false;
    const llvm::StringRef name = rd->getName();
    if (name == "recursive_mutex" || name == "recursive_timed_mutex") {
        is_recursive = true;
        return true;
    }
    if (name == "mutex" || name == "timed_mutex" || name == "shared_mutex" ||
        name == "shared_timed_mutex") {
        is_recursive = false;
        return true;
    }
    return false;
}

bool is_std_mutex_type(QualType ty, bool& is_recursive) {
    if (ty.isNull()) return false;
    const CXXRecordDecl* rd = ty.getNonReferenceType()->getAsCXXRecordDecl();
    return is_std_mutex_record(rd, is_recursive);
}

bool is_std_mutex_ptr_type(QualType ty, bool& is_recursive) {
    if (ty.isNull()) return false;
    ty = ty.getNonReferenceType();
    if (!ty->isPointerType()) return false;
    return is_std_mutex_type(ty->getPointeeType(), is_recursive);
}

bool is_std_atomic_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier()) return false;
    if (!is_in_std_namespace(rd->getDeclContext())) return false;
    const llvm::StringRef name = rd->getName();
    return name == "atomic" || name == "atomic_ref" || name == "__atomic_base" ||
           name == "__atomic_ref" || name == "__atomic_ref_base" || name == "__atomic_float";
}

bool is_lock_tag_type(QualType ty, bool& is_adopt, bool& is_defer, bool& is_try) {
    is_adopt = false;
    is_defer = false;
    is_try = false;
    if (ty.isNull()) return false;
    const CXXRecordDecl* rd = ty.getNonReferenceType()->getAsCXXRecordDecl();
    if (!rd || !rd->getIdentifier() || !is_in_std_namespace(rd->getDeclContext())) return false;
    if (rd->getName() == "adopt_lock_t") {
        is_adopt = true;
        return true;
    }
    if (rd->getName() == "defer_lock_t") {
        is_defer = true;
        return true;
    }
    if (rd->getName() == "try_to_lock_t") {
        is_try = true;
        return true;
    }
    return false;
}

bool is_adopt_or_defer_lock_tag(QualType ty, bool& is_adopt, bool& is_defer) {
    bool is_try = false;
    return is_lock_tag_type(ty, is_adopt, is_defer, is_try) && (is_adopt || is_defer);
}

const Expr* strip_wrappers_keep_mte(const Expr* e) {
    while (e) {
        if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
            e = ewc->getSubExpr();
        } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
            e = bte->getSubExpr();
        } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
            e = p->getSubExpr();
        } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
            e = ice->getSubExpr();
        } else {
            break;
        }
    }
    return e;
}

const Expr* strip_wrappers(const Expr* e) {
    while (e) {
        e = strip_wrappers_keep_mte(e);
        if (const auto* mte = dyn_cast_or_null<MaterializeTemporaryExpr>(e)) {
            e = mte->getSubExpr();
        } else {
            break;
        }
    }
    return e;
}

// Strip wrappers plus explicit casts to void* / const void* (used for pthread_create).
const Expr* strip_void_ptr_casts_keep_mte(const Expr* e) {
    while (e) {
        e = strip_wrappers_keep_mte(e);
        if (!e) break;
        if (const auto* ce = dyn_cast<ExplicitCastExpr>(e)) {
            QualType dst = ce->getType().getCanonicalType();
            if (dst->isVoidPointerType()) {
                e = ce->getSubExpr();
                continue;
            }
        }
        break;
    }
    return e;
}

const Expr* strip_void_ptr_casts(const Expr* e) {
    while (e) {
        e = strip_wrappers(e);
        if (!e) break;
        if (const auto* ce = dyn_cast<ExplicitCastExpr>(e)) {
            QualType dst = ce->getType().getCanonicalType();
            if (dst->isVoidPointerType()) {
                e = ce->getSubExpr();
                continue;
            }
        }
        break;
    }
    return e;
}

bool is_local_materialized_temporary(const MaterializeTemporaryExpr* mte) {
    if (!mte) return false;
    const StorageDuration sd = mte->getStorageDuration();
    return sd == SD_FullExpression || sd == SD_Automatic;
}

const CXXRecordDecl* get_member_call_receiver_record(const CXXMemberCallExpr* mce) {
    if (!mce) return nullptr;
    const Expr* obj = strip_wrappers(mce->getImplicitObjectArgument());
    if (!obj) return nullptr;
    QualType ty = obj->getType().getNonReferenceType();
    if (ty->isPointerType()) {
        ty = ty->getPointeeType();
    }
    return ty->getAsCXXRecordDecl();
}

bool is_provably_deferred_launch(const ASTContext& ctx,
                                 const Expr* expr,
                                 unsigned depth = 0) {
    if (!expr || depth > 8) return false;
    if (expr->isTypeDependent() || expr->isValueDependent()) return false;

    QualType ty = expr->getType().getCanonicalType();
    const auto* et = ty->getAs<EnumType>();
    if (!et) return false;
    const EnumDecl* ed = et->getDecl();
    if (!ed || !ed->getIdentifier() || ed->getName() != "launch" ||
        !is_in_std_namespace(ed->getDeclContext())) {
        return false;
    }

    std::optional<llvm::APSInt> deferred_val;
    for (const EnumConstantDecl* ecd : ed->enumerators()) {
        if (ecd->getIdentifier() && ecd->getName() == "deferred") {
            deferred_val = ecd->getInitVal();
            break;
        }
    }
    if (!deferred_val) return false;

    Expr::EvalResult eval;
    if (expr->EvaluateAsRValue(eval, ctx) && !eval.HasSideEffects && eval.Val.isInt()) {
        return llvm::APSInt::isSameValue(eval.Val.getInt(), *deferred_val);
    }

    const Expr* e = strip_wrappers(expr);
    if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(e)) {
        if (const auto* var = dyn_cast<VarDecl>(dre->getDecl());
            var && !isa<ParmVarDecl>(var) &&
            (var->isConstexpr() || var->getType().isConstQualified())) {
            if (const Expr* init = var->getAnyInitializer()) {
                return is_provably_deferred_launch(ctx, init, depth + 1);
            }
        }
    }
    return false;
}

// ---------------------------------------------------------------------------
// Check (a): Send / Sync / stack-pointer boundary analysis helpers
// ---------------------------------------------------------------------------

QualType unwrap_array_type(const ASTContext& ctx, QualType ty) {
    while (!ty.isNull()) {
        ty = ty.getCanonicalType();
        if (const auto* at = ctx.getAsArrayType(ty)) {
            ty = at->getElementType();
            continue;
        }
        break;
    }
    return ty;
}

std::optional<QualType> get_std_template_type_arg(QualType ty,
                                                  llvm::StringRef name,
                                                  unsigned idx) {
    if (ty.isNull()) return std::nullopt;
    const CXXRecordDecl* rd = ty.getNonReferenceType()->getAsCXXRecordDecl();
    if (!rd || !is_std_record_named(rd, name)) return std::nullopt;
    const auto* ctsd = dyn_cast<ClassTemplateSpecializationDecl>(rd);
    if (!ctsd) return std::nullopt;
    const TemplateArgumentList& args = ctsd->getTemplateArgs();
    if (idx >= args.size() || args[idx].getKind() != TemplateArgument::Type) return std::nullopt;
    return args[idx].getAsType();
}

std::optional<QualType> get_std_template_first_type_arg(QualType ty, llvm::StringRef name) {
    return get_std_template_type_arg(ty, name, 0);
}

void append_template_type_args(const TemplateArgument& arg,
                               llvm::SmallVectorImpl<QualType>& out) {
    if (arg.getKind() == TemplateArgument::Type) {
        out.push_back(arg.getAsType());
    } else if (arg.getKind() == TemplateArgument::Pack) {
        for (const TemplateArgument& elem : arg.pack_elements()) {
            append_template_type_args(elem, out);
        }
    }
}

bool is_std_allocator_type(QualType ty) {
    if (ty.isNull()) return false;
    const CXXRecordDecl* rd = ty.getNonReferenceType()->getAsCXXRecordDecl();
    return is_std_record_named(rd, "allocator");
}

enum class StdSharedHandleKind {
    None,
    NonOwningBorrow,  // reference_wrapper, span, basic_string_view
    SharedOwnership,  // shared_ptr, weak_ptr
};

StdSharedHandleKind classify_std_shared_handle(const CXXRecordDecl* rd, QualType& elem_out) {
    if (!rd || !rd->getIdentifier() || !is_in_std_namespace(rd->getDeclContext())) {
        return StdSharedHandleKind::None;
    }
    const llvm::StringRef name = rd->getName();
    StdSharedHandleKind kind = StdSharedHandleKind::None;
    if (name == "reference_wrapper" || name == "span" || name == "basic_string_view") {
        kind = StdSharedHandleKind::NonOwningBorrow;
    } else if (name == "shared_ptr" || name == "weak_ptr") {
        kind = StdSharedHandleKind::SharedOwnership;
    } else {
        return StdSharedHandleKind::None;
    }
    const auto* ctsd = dyn_cast<ClassTemplateSpecializationDecl>(rd);
    if (!ctsd) return StdSharedHandleKind::None;
    const TemplateArgumentList& args = ctsd->getTemplateArgs();
    if (args.size() < 1 || args[0].getKind() != TemplateArgument::Type) {
        return StdSharedHandleKind::None;
    }
    elem_out = args[0].getAsType();
    return kind;
}

// Returns true if `rd` is an exclusive-ownership std:: container or value
// wrapper whose internal implementation fields (e.g. libstdc++ _M_start,
// _M_node) must NOT be inspected directly as shared pointers. Populates `out`
// with its logical element/value (and custom non-allocator policy) type args.
bool collect_std_owning_type_args(const CXXRecordDecl* rd,
                                  llvm::SmallVectorImpl<QualType>& out) {
    if (!rd || !rd->getIdentifier() || !is_in_std_namespace(rd->getDeclContext())) {
        return false;
    }
    const auto* ctsd = dyn_cast<ClassTemplateSpecializationDecl>(rd);
    if (!ctsd) return false;
    const TemplateArgumentList& args = ctsd->getTemplateArgs();
    const llvm::StringRef name = rd->getName();

    auto push_arg = [&](unsigned idx, bool skip_std_allocator = false) {
        if (idx >= args.size()) return;
        if (args[idx].getKind() == TemplateArgument::Type) {
            QualType arg_ty = args[idx].getAsType();
            if (skip_std_allocator && is_std_allocator_type(arg_ty)) return;
            out.push_back(arg_ty);
        } else if (args[idx].getKind() == TemplateArgument::Pack) {
            append_template_type_args(args[idx], out);
        }
    };

    if (name == "unique_ptr") {
        push_arg(0);
        push_arg(1);
        return true;
    }
    if (name == "vector" || name == "deque" || name == "list" || name == "forward_list") {
        push_arg(0);
        push_arg(1, /*skip_std_allocator=*/true);
        return true;
    }
    if (name == "basic_string") {
        push_arg(0);
        push_arg(2, /*skip_std_allocator=*/true);
        return true;
    }
    if (name == "array") {
        push_arg(0);
        return true;
    }
    if (name == "set" || name == "multiset" || name == "flat_set" || name == "flat_multiset") {
        push_arg(0);
        push_arg(1);
        push_arg(2, /*skip_std_allocator=*/true);
        return true;
    }
    if (name == "unordered_set" || name == "unordered_multiset") {
        push_arg(0);
        push_arg(1);
        push_arg(2);
        push_arg(3, /*skip_std_allocator=*/true);
        return true;
    }
    if (name == "map" || name == "multimap") {
        push_arg(0);
        push_arg(1);
        push_arg(2);
        push_arg(3, /*skip_std_allocator=*/true);
        return true;
    }
    if (name == "flat_map" || name == "flat_multimap") {
        push_arg(0);
        push_arg(1);
        push_arg(2);
        push_arg(3);
        push_arg(4);
        return true;
    }
    if (name == "unordered_map" || name == "unordered_multimap") {
        push_arg(0);
        push_arg(1);
        push_arg(2);
        push_arg(3);
        push_arg(4, /*skip_std_allocator=*/true);
        return true;
    }
    if (name == "stack" || name == "queue") {
        push_arg(0);
        push_arg(1);
        return true;
    }
    if (name == "priority_queue") {
        push_arg(0);
        push_arg(1);
        push_arg(2);
        return true;
    }
    if (name == "optional") {
        push_arg(0);
        return true;
    }
    if (name == "expected" || name == "pair") {
        push_arg(0);
        push_arg(1);
        return true;
    }
    if (name == "variant" || name == "tuple") {
        for (unsigned i = 0; i < args.size(); ++i) {
            push_arg(i);
        }
        return true;
    }
    return false;
}

bool type_is_not_send_impl(const ASTContext& ctx,
                           QualType ty,
                           llvm::SmallPtrSetImpl<const RecordDecl*>& visited) {
    if (ty.isNull() || ty->isDependentType()) return false;
    ty = unwrap_array_type(ctx, ty.getNonReferenceType());
    if (ty->isPointerType() || ty->isReferenceType()) return false;

    const RecordDecl* rd = ty->getAsRecordDecl();
    if (!rd) return false;
    const RecordDecl* def = rd->getDefinition();
    const RecordDecl* key = def ? def : cast<RecordDecl>(rd->getCanonicalDecl());
    if (!visited.insert(key).second) return false;

    if (has_any_annotation(rd, kAnnNotSend)) return true;
    if (def && def != rd && has_any_annotation(def, kAnnNotSend)) return true;

    if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
        QualType handle_elem;
        const StdSharedHandleKind handle_kind = classify_std_shared_handle(cxx, handle_elem);
        if (handle_kind == StdSharedHandleKind::NonOwningBorrow) {
            return false;
        }
        if (handle_kind == StdSharedHandleKind::SharedOwnership) {
            return !handle_elem->isPointerType() && !handle_elem->isReferenceType() &&
                   type_is_not_send_impl(ctx, handle_elem, visited);
        }
        llvm::SmallVector<QualType, 4> owning_args;
        if (collect_std_owning_type_args(cxx, owning_args)) {
            for (QualType elem : owning_args) {
                if (!elem->isPointerType() && !elem->isReferenceType() &&
                    type_is_not_send_impl(ctx, elem, visited)) {
                    return true;
                }
            }
            return false;
        }
    }

    if (!def) return false;

    if (const auto* cxx = dyn_cast<CXXRecordDecl>(def)) {
        for (const CXXBaseSpecifier& base : cxx->bases()) {
            if (type_is_not_send_impl(ctx, base.getType(), visited)) return true;
        }
    }
    for (const FieldDecl* field : def->fields()) {
        if (has_any_annotation(field, kAnnNotSend)) return true;
        QualType fty = field->getType();
        if (!fty->isPointerType() && !fty->isReferenceType()) {
            if (type_is_not_send_impl(ctx, fty, visited)) return true;
        }
    }
    return false;
}

bool type_is_not_send(const ASTContext& ctx, QualType ty) {
    llvm::SmallPtrSet<const RecordDecl*, 16> visited;
    return type_is_not_send_impl(ctx, ty, visited);
}

bool type_is_not_sync_impl(const ASTContext& ctx,
                           QualType ty,
                           llvm::SmallPtrSetImpl<const RecordDecl*>& visited) {
    if (ty.isNull() || ty->isDependentType()) return false;
    ty = unwrap_array_type(ctx, ty.getNonReferenceType());
    if (ty->isPointerType() || ty->isReferenceType()) return false;

    const RecordDecl* rd = ty->getAsRecordDecl();
    if (!rd) return false;
    const RecordDecl* def = rd->getDefinition();
    const RecordDecl* key = def ? def : cast<RecordDecl>(rd->getCanonicalDecl());
    if (!visited.insert(key).second) return false;

    if (has_any_annotation(rd, kAnnNotSync)) return true;
    if (def && def != rd && has_any_annotation(def, kAnnNotSync)) return true;

    if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
        QualType handle_elem;
        if (classify_std_shared_handle(cxx, handle_elem) != StdSharedHandleKind::None) {
            return !handle_elem->isPointerType() && !handle_elem->isReferenceType() &&
                   type_is_not_sync_impl(ctx, handle_elem, visited);
        }
        llvm::SmallVector<QualType, 4> owning_args;
        if (collect_std_owning_type_args(cxx, owning_args)) {
            for (QualType elem : owning_args) {
                if (!elem->isPointerType() && !elem->isReferenceType() &&
                    type_is_not_sync_impl(ctx, elem, visited)) {
                    return true;
                }
            }
            return false;
        }
    }

    if (!def) return false;

    if (const auto* cxx = dyn_cast<CXXRecordDecl>(def)) {
        for (const CXXBaseSpecifier& base : cxx->bases()) {
            if (type_is_not_sync_impl(ctx, base.getType(), visited)) return true;
        }
    }
    for (const FieldDecl* field : def->fields()) {
        if (has_any_annotation(field, kAnnNotSync)) return true;
        QualType fty = field->getType();
        if (!fty->isPointerType() && !fty->isReferenceType()) {
            if (type_is_not_sync_impl(ctx, fty, visited)) return true;
        }
    }
    return false;
}

bool type_is_not_sync(const ASTContext& ctx, QualType ty) {
    llvm::SmallPtrSet<const RecordDecl*, 16> visited;
    return type_is_not_sync_impl(ctx, ty, visited);
}

bool record_shares_not_sync_impl(const ASTContext& ctx,
                                 QualType ty,
                                 llvm::SmallPtrSetImpl<const RecordDecl*>& visited);

bool type_shares_not_sync_arg(const ASTContext& ctx,
                              QualType ty,
                              bool treat_value_as_shared,
                              llvm::SmallPtrSetImpl<const RecordDecl*>& visited) {
    if (ty.isNull() || ty->isDependentType()) return false;
    if (ty->isReferenceType()) {
        return type_shares_not_sync_arg(ctx, ty.getNonReferenceType(),
                                        /*treat_value_as_shared=*/true, visited);
    }
    ty = unwrap_array_type(ctx, ty);
    if (ty->isPointerType()) {
        return type_shares_not_sync_arg(ctx, ty->getPointeeType(),
                                        /*treat_value_as_shared=*/true, visited);
    }
    if (treat_value_as_shared && type_is_not_sync(ctx, ty)) {
        return true;
    }
    return record_shares_not_sync_impl(ctx, ty, visited);
}

// Check if a record passed by value (e.g. a functor struct) embeds a pointer,
// reference, reference_wrapper, shared_ptr, weak_ptr, span, or string_view to
// a non-Sync type.
bool record_shares_not_sync_impl(const ASTContext& ctx,
                                 QualType ty,
                                 llvm::SmallPtrSetImpl<const RecordDecl*>& visited) {
    if (ty.isNull() || ty->isDependentType()) return false;
    ty = unwrap_array_type(ctx, ty.getNonReferenceType());
    const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
    if (!rd) return false;

    const CXXRecordDecl* def = rd->getDefinition();
    const RecordDecl* key = def ? def : cast<RecordDecl>(rd->getCanonicalDecl());
    if (!visited.insert(key).second) return false;

    QualType handle_elem;
    if (classify_std_shared_handle(rd, handle_elem) != StdSharedHandleKind::None) {
        return type_shares_not_sync_arg(ctx, handle_elem, /*treat_value_as_shared=*/true, visited);
    }

    llvm::SmallVector<QualType, 4> owning_args;
    if (collect_std_owning_type_args(rd, owning_args)) {
        // Exclusive-ownership std:: containers and value wrappers transfer
        // ownership of their elements rather than sharing them across threads.
        // Do not inspect internal library storage pointers (e.g. _M_start,
        // _M_node); inspect only their logical element/value type arguments.
        for (QualType elem : owning_args) {
            if (type_shares_not_sync_arg(ctx, elem, /*treat_value_as_shared=*/false, visited)) {
                return true;
            }
        }
        return false;
    }

    if (!def) return false;

    for (const CXXBaseSpecifier& base : def->bases()) {
        if (record_shares_not_sync_impl(ctx, base.getType(), visited)) return true;
    }
    for (const FieldDecl* field : def->fields()) {
        if (type_shares_not_sync_arg(ctx, field->getType(), /*treat_value_as_shared=*/false,
                                     visited)) {
            return true;
        }
    }
    return false;
}

bool record_shares_not_sync(const ASTContext& ctx, QualType ty) {
    llvm::SmallPtrSet<const RecordDecl*, 16> visited;
    return record_shares_not_sync_impl(ctx, ty, visited);
}

bool type_shares_not_sync(const ASTContext& ctx, QualType ty) {
    llvm::SmallPtrSet<const RecordDecl*, 16> visited;
    return type_shares_not_sync_arg(ctx, ty, /*treat_value_as_shared=*/true, visited);
}

bool is_local_stack_var(const ValueDecl* decl) {
    const auto* vd = dyn_cast_or_null<VarDecl>(decl);
    if (!vd) return false;
    if (!vd->hasLocalStorage()) return false;
    if (vd->getType()->isReferenceType()) return false;
    return true;
}

bool is_tracked_ptr_type(QualType ty) {
    return !ty.isNull() && ty.getNonReferenceType()->isPointerType();
}

bool is_tracked_rw_type(QualType ty) {
    return !ty.isNull() &&
           get_std_template_first_type_arg(ty.getNonReferenceType(), "reference_wrapper")
               .has_value();
}

bool is_tracked_view_type(QualType ty) {
    if (ty.isNull()) return false;
    const CXXRecordDecl* rd = ty.getNonReferenceType()->getAsCXXRecordDecl();
    return is_std_record_named(rd, "span") || is_std_record_named(rd, "basic_string_view");
}

bool is_std_thread_record(const CXXRecordDecl* rd);

bool type_can_hold_stack_prov_impl(const ASTContext& ctx,
                                   QualType ty,
                                   llvm::SmallPtrSetImpl<const RecordDecl*>& visited) {
    if (ty.isNull() || ty->isDependentType()) return false;
    if (ty->isReferenceType()) return true;
    ty = unwrap_array_type(ctx, ty);
    if (ty.isNull()) return false;
    if (ty->isPointerType()) return true;

    const RecordDecl* rd = ty->getAsRecordDecl();
    if (!rd) return false;
    const RecordDecl* def = rd->getDefinition();
    const RecordDecl* key = def ? def : cast<RecordDecl>(rd->getCanonicalDecl());
    if (!visited.insert(key).second) return false;

    if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
        if (cxx->isLambda()) return false;
        bool is_rec_mutex = false;
        if (is_std_thread_record(cxx) || is_std_lock_guard_record(cxx) ||
            is_std_atomic_record(cxx) || is_std_mutex_record(cxx, is_rec_mutex)) {
            return false;
        }
        QualType handle_elem;
        const StdSharedHandleKind hk = classify_std_shared_handle(cxx, handle_elem);
        if (hk == StdSharedHandleKind::NonOwningBorrow) {
            return true;
        }
        if (hk == StdSharedHandleKind::SharedOwnership) {
            return false;
        }
        llvm::SmallVector<QualType, 4> owning_args;
        if (collect_std_owning_type_args(cxx, owning_args)) {
            for (QualType elem : owning_args) {
                if (type_can_hold_stack_prov_impl(ctx, elem, visited)) {
                    return true;
                }
            }
            return false;
        }
    }

    if (!def) return false;
    if (const auto* cxx = dyn_cast<CXXRecordDecl>(def)) {
        for (const CXXBaseSpecifier& base : cxx->bases()) {
            if (type_can_hold_stack_prov_impl(ctx, base.getType(), visited)) return true;
        }
    }
    for (const FieldDecl* fd : def->fields()) {
        if (fd->isUnnamedBitField()) continue;
        if (type_can_hold_stack_prov_impl(ctx, fd->getType(), visited)) return true;
    }
    return false;
}

bool type_can_hold_stack_prov(const ASTContext& ctx, QualType ty) {
    llvm::SmallPtrSet<const RecordDecl*, 16> visited;
    return type_can_hold_stack_prov_impl(ctx, ty, visited);
}

bool record_has_reference_field_impl(const ASTContext& ctx,
                                     QualType ty,
                                     llvm::SmallPtrSetImpl<const RecordDecl*>& visited) {
    if (ty.isNull() || ty->isDependentType()) return false;
    if (ty->isReferenceType()) return true;
    ty = unwrap_array_type(ctx, ty);
    const RecordDecl* rd = ty->getAsRecordDecl();
    if (!rd) return false;
    const RecordDecl* def = rd->getDefinition();
    const RecordDecl* key = def ? def : cast<RecordDecl>(rd->getCanonicalDecl());
    if (!visited.insert(key).second) return false;
    if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
        if (cxx->isLambda()) return false;
        QualType handle_elem;
        if (classify_std_shared_handle(cxx, handle_elem) != StdSharedHandleKind::None) {
            return false;
        }
        llvm::SmallVector<QualType, 4> owning_args;
        if (collect_std_owning_type_args(cxx, owning_args)) {
            for (QualType elem : owning_args) {
                if (elem->isReferenceType() ||
                    record_has_reference_field_impl(ctx, elem, visited)) {
                    return true;
                }
            }
            return false;
        }
    }
    if (!def) return false;
    if (const auto* cxx = dyn_cast<CXXRecordDecl>(def)) {
        for (const CXXBaseSpecifier& base : cxx->bases()) {
            if (record_has_reference_field_impl(ctx, base.getType(), visited)) return true;
        }
    }
    for (const FieldDecl* fd : def->fields()) {
        if (fd->isUnnamedBitField()) continue;
        if (fd->getType()->isReferenceType() ||
            record_has_reference_field_impl(ctx, fd->getType(), visited)) {
            return true;
        }
    }
    return false;
}

bool record_has_reference_field(const ASTContext& ctx, QualType ty) {
    llvm::SmallPtrSet<const RecordDecl*, 16> visited;
    return record_has_reference_field_impl(ctx, ty, visited);
}

using FieldPath = llvm::SmallVector<const FieldDecl*, 4>;
using AggTaintSet = std::set<FieldPath>;

bool is_field_path_prefix(const FieldPath& prefix, const FieldPath& full) {
    if (prefix.size() > full.size()) return false;
    for (size_t i = 0; i < prefix.size(); ++i) {
        if (prefix[i] != full[i]) return false;
    }
    return true;
}

FieldPath concat_field_paths(const FieldPath& prefix, const FieldPath& suffix) {
    FieldPath out = prefix;
    for (const FieldDecl* fd : suffix) {
        if (out.size() >= 4) break;
        out.push_back(fd);
    }
    return out;
}

void collect_trackable_leaf_paths_impl(const ASTContext& ctx,
                                       QualType ty,
                                       FieldPath& cur,
                                       AggTaintSet& out,
                                       llvm::SmallPtrSetImpl<const RecordDecl*>& visited) {
    if (ty.isNull() || ty->isDependentType()) return;
    ty = ty.getNonReferenceType();
    if (ty->isPointerType() || is_tracked_rw_type(ty) || is_tracked_view_type(ty)) {
        out.insert(cur);
        return;
    }
    if (ty->isArrayType()) {
        if (type_can_hold_stack_prov(ctx, ty)) {
            out.insert(cur);
        }
        return;
    }
    const RecordDecl* rd = ty->getAsRecordDecl();
    if (!rd) return;
    if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
        if (cxx->isLambda()) return;
        QualType handle_elem;
        const StdSharedHandleKind hk = classify_std_shared_handle(cxx, handle_elem);
        if (hk == StdSharedHandleKind::NonOwningBorrow) {
            out.insert(cur);
            return;
        }
        if (hk == StdSharedHandleKind::SharedOwnership) return;
        llvm::SmallVector<QualType, 4> owning_args;
        if (collect_std_owning_type_args(cxx, owning_args)) {
            if (!is_std_record_named(cxx, "pair")) {
                if (type_can_hold_stack_prov(ctx, ty)) {
                    out.insert(cur);
                }
                return;
            }
        }
    }
    const RecordDecl* def = rd->getDefinition();
    if (!def) return;
    if (def->isUnion()) {
        if (type_can_hold_stack_prov(ctx, ty)) {
            out.insert(cur);
        }
        return;
    }
    if (!visited.insert(def).second) {
        out.insert(cur);
        return;
    }
    if (const auto* cxx = dyn_cast<CXXRecordDecl>(def)) {
        for (const CXXBaseSpecifier& base : cxx->bases()) {
            collect_trackable_leaf_paths_impl(ctx, base.getType(), cur, out, visited);
        }
    }
    for (const FieldDecl* fd : def->fields()) {
        if (fd->isUnnamedBitField()) continue;
        QualType fty = fd->getType();
        const FieldDecl* fcanon = fd->getCanonicalDecl();
        if (fty->isReferenceType() || fty->isPointerType() || is_tracked_rw_type(fty) ||
            is_tracked_view_type(fty)) {
            if (cur.size() < 4) {
                cur.push_back(fcanon);
                out.insert(cur);
                cur.pop_back();
            } else {
                out.insert(cur);
            }
        } else if (type_can_hold_stack_prov(ctx, fty)) {
            if (cur.size() < 4) {
                cur.push_back(fcanon);
                collect_trackable_leaf_paths_impl(ctx, fty, cur, out, visited);
                cur.pop_back();
            } else {
                out.insert(cur);
            }
        }
    }
    visited.erase(def);
}

AggTaintSet collect_trackable_leaf_paths(const ASTContext& ctx, QualType ty) {
    AggTaintSet out;
    FieldPath cur;
    llvm::SmallPtrSet<const RecordDecl*, 16> visited;
    collect_trackable_leaf_paths_impl(ctx, ty, cur, out, visited);
    if (out.empty() && type_can_hold_stack_prov(ctx, ty)) {
        out.insert(FieldPath{});
    }
    return out;
}

struct TrackedSlot {
    const VarDecl* var = nullptr;
    FieldPath fields;
    bool is_weak = false;

    bool valid() const { return var != nullptr; }
    bool operator==(const TrackedSlot& o) const {
        return var == o.var && fields == o.fields && is_weak == o.is_weak;
    }
    bool operator!=(const TrackedSlot& o) const { return !(*this == o); }
};

struct StackProvState {
    bool initialized = false;
    llvm::DenseMap<const VarDecl*, bool> ptr_prov;
    llvm::DenseMap<const VarDecl*, bool> rw_prov;
    llvm::DenseMap<const VarDecl*, bool> ref_prov;
    std::map<const VarDecl*, TrackedSlot> ref_alias;
    std::map<const VarDecl*, TrackedSlot> ptr_to_var;
    llvm::DenseSet<const VarDecl*> addr_taken;
    llvm::DenseMap<const Expr*, bool> expr_prov;
    std::map<const VarDecl*, AggTaintSet> agg_prov;
    std::map<const Expr*, AggTaintSet> expr_agg_prov;

    bool slot_is_tainted(const TrackedSlot& slot) const {
        if (!slot.valid()) return false;
        auto it = agg_prov.find(slot.var);
        if (it == agg_prov.end() || it->second.empty()) return false;
        for (const FieldPath& fp : it->second) {
            if (is_field_path_prefix(fp, slot.fields) ||
                is_field_path_prefix(slot.fields, fp)) {
                return true;
            }
        }
        return false;
    }

    AggTaintSet extract_slot_taint(const TrackedSlot& slot,
                                   const ASTContext& ctx,
                                   QualType slot_ty) const {
        AggTaintSet out;
        if (!slot.valid()) return out;
        auto it = agg_prov.find(slot.var);
        if (it == agg_prov.end() || it->second.empty()) return out;
        for (const FieldPath& fp : it->second) {
            if (is_field_path_prefix(fp, slot.fields)) {
                return collect_trackable_leaf_paths(ctx, slot_ty);
            }
            if (is_field_path_prefix(slot.fields, fp)) {
                FieldPath rel(fp.begin() + slot.fields.size(), fp.end());
                out.insert(std::move(rel));
            }
        }
        return out;
    }

    void update_agg_field_bool(const TrackedSlot& slot, bool tainted) {
        if (!slot.valid()) return;
        if (tainted) {
            agg_prov[slot.var].insert(slot.fields);
            return;
        }
        if (slot.is_weak) return;
        auto it = agg_prov.find(slot.var);
        if (it == agg_prov.end()) return;
        for (auto pit = it->second.begin(); pit != it->second.end();) {
            if (is_field_path_prefix(slot.fields, *pit)) {
                pit = it->second.erase(pit);
            } else {
                ++pit;
            }
        }
        if (it->second.empty()) {
            agg_prov.erase(it);
        }
    }

    void update_agg_slot(const TrackedSlot& slot, const AggTaintSet& rhs_taint) {
        if (!slot.valid()) return;
        if (!slot.is_weak) {
            auto it = agg_prov.find(slot.var);
            if (it != agg_prov.end()) {
                for (auto pit = it->second.begin(); pit != it->second.end();) {
                    if (is_field_path_prefix(slot.fields, *pit)) {
                        pit = it->second.erase(pit);
                    } else {
                        ++pit;
                    }
                }
                if (it->second.empty()) {
                    agg_prov.erase(it);
                }
            }
        }
        if (rhs_taint.empty()) return;
        auto& dst = agg_prov[slot.var];
        for (const FieldPath& fp : rhs_taint) {
            dst.insert(concat_field_paths(slot.fields, fp));
        }
    }

    void weak_taint_agg_slot(const TrackedSlot& slot, const ASTContext& ctx, QualType slot_ty) {
        if (!slot.valid()) return;
        AggTaintSet leaves = collect_trackable_leaf_paths(ctx, slot_ty);
        if (leaves.empty()) return;
        auto& dst = agg_prov[slot.var];
        for (const FieldPath& fp : leaves) {
            dst.insert(concat_field_paths(slot.fields, fp));
        }
    }

    bool join_from(const StackProvState& other) {
        if (!other.initialized) return false;
        if (!initialized) {
            *this = other;
            return true;
        }
        bool changed = false;
        auto join_bool_map = [&](auto& dst, const auto& src) {
            for (const auto& [k, v] : src) {
                if (!v) continue;
                auto it = dst.find(k);
                if (it == dst.end() || !it->second) {
                    dst[k] = true;
                    changed = true;
                }
            }
        };
        join_bool_map(ptr_prov, other.ptr_prov);
        join_bool_map(rw_prov, other.rw_prov);
        join_bool_map(ref_prov, other.ref_prov);
        join_bool_map(expr_prov, other.expr_prov);

        auto join_agg_map = [&](auto& dst, const auto& src) {
            for (const auto& [k, paths] : src) {
                if (paths.empty()) continue;
                auto& dst_paths = dst[k];
                for (const FieldPath& fp : paths) {
                    if (dst_paths.insert(fp).second) {
                        changed = true;
                    }
                }
            }
        };
        join_agg_map(agg_prov, other.agg_prov);
        join_agg_map(expr_agg_prov, other.expr_agg_prov);

        for (const VarDecl* v : other.addr_taken) {
            if (addr_taken.insert(v).second) {
                changed = true;
            }
        }

        auto intersect_alias_map = [&](auto& dst, const auto& src) {
            llvm::SmallVector<const VarDecl*, 4> drop;
            for (const auto& [k, v] : dst) {
                auto it = src.find(k);
                if (it == src.end() || it->second != v) {
                    drop.push_back(k);
                }
            }
            for (const VarDecl* k : drop) {
                dst.erase(k);
                changed = true;
            }
        };
        intersect_alias_map(ref_alias, other.ref_alias);
        intersect_alias_map(ptr_to_var, other.ptr_to_var);
        return changed;
    }
};

struct StackProvContext {
    const FunctionDecl* current_fn = nullptr;
    const StackProvState* state = nullptr;
};

bool expr_is_local_stack_lvalue(const Expr* e,
                                const ASTContext& ctx,
                                unsigned depth = 0,
                                const StackProvContext* prov = nullptr);
bool expr_points_to_local_stack(const Expr* e,
                                const ASTContext& ctx,
                                unsigned depth = 0,
                                const StackProvContext* prov = nullptr);
bool expr_ref_wrapper_targets_local_stack(const Expr* e,
                                          const ASTContext& ctx,
                                          unsigned depth = 0,
                                          const StackProvContext* prov = nullptr);
AggTaintSet eval_agg_taint(const Expr* e,
                           const ASTContext& ctx,
                           unsigned depth = 0,
                           const StackProvContext* prov = nullptr);
TrackedSlot resolve_tracked_slot(const Expr* e,
                                 const StackProvState& state,
                                 bool& via_unknown_deref,
                                 unsigned depth = 0);
TrackedSlot resolve_addr_of_tracked_slot(const Expr* e,
                                         const StackProvState& state,
                                         unsigned depth = 0);

// Syntactically resolve the lvalue target of a pointer expression (`*ptr` ->
// target) when CFG state is unavailable or refers to an outer-scope variable.
// When CFG state (`prov->state`) is active, never fall back to `vd->getInit()`
// for local variables in `prov->current_fn` or non-local variables, since the
// flow-sensitive CFG state is authoritative for them.
const Expr* resolve_syntactic_deref_target(const Expr* ptr_expr,
                                           const StackProvContext* prov,
                                           unsigned depth = 0) {
    if (!ptr_expr || depth > 16) return nullptr;
    ptr_expr = strip_void_ptr_casts_keep_mte(ptr_expr);
    if (!ptr_expr) return nullptr;
    if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(ptr_expr)) {
        if (mte->getType()->isArrayType()) return mte;
        return resolve_syntactic_deref_target(mte->getSubExpr(), prov, depth + 1);
    }
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(ptr_expr)) {
        return resolve_syntactic_deref_target(die->getExpr(), prov, depth + 1);
    }
    if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(ptr_expr)) {
        return resolve_syntactic_deref_target(dae->getExpr(), prov, depth + 1);
    }
    if (ptr_expr->getType()->isArrayType()) {
        return ptr_expr;
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(ptr_expr)) {
        if (uo->getOpcode() == UO_AddrOf) {
            return uo->getSubExpr();
        }
        if (uo->getOpcode() == UO_Deref) {
            if (const Expr* inner =
                    resolve_syntactic_deref_target(uo->getSubExpr(), prov, depth + 1)) {
                if (inner->getType()->isArrayType()) return nullptr;
                return resolve_syntactic_deref_target(inner, prov, depth + 1);
            }
        }
        return nullptr;
    }
    if (const auto* call = dyn_cast<CallExpr>(ptr_expr)) {
        if (const FunctionDecl* fn = call->getDirectCallee();
            fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
            call->getNumArgs() == 1) {
            const llvm::StringRef name = fn->getName();
            if (name == "addressof") {
                return call->getArg(0);
            }
            if (name == "move" || name == "forward") {
                return resolve_syntactic_deref_target(call->getArg(0), prov, depth + 1);
            }
        }
        return nullptr;
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(ptr_expr)) {
        if (bo->getOpcode() == BO_Comma || bo->getOpcode() == BO_Assign) {
            return resolve_syntactic_deref_target(bo->getRHS(), prov, depth + 1);
        }
        if (bo->getOpcode() == BO_Add && ptr_expr->getType()->isPointerType()) {
            const Expr* lhs = strip_wrappers_keep_mte(bo->getLHS());
            const Expr* rhs = strip_wrappers_keep_mte(bo->getRHS());
            if (lhs && (lhs->getType()->isPointerType() || lhs->getType()->isArrayType())) {
                return resolve_syntactic_deref_target(lhs, prov, depth + 1);
            }
            if (rhs && (rhs->getType()->isPointerType() || rhs->getType()->isArrayType())) {
                return resolve_syntactic_deref_target(rhs, prov, depth + 1);
            }
        } else if (bo->getOpcode() == BO_Sub && ptr_expr->getType()->isPointerType()) {
            const Expr* lhs = strip_wrappers_keep_mte(bo->getLHS());
            if (lhs && (lhs->getType()->isPointerType() || lhs->getType()->isArrayType())) {
                return resolve_syntactic_deref_target(lhs, prov, depth + 1);
            }
        }
        return nullptr;
    }
    if (const auto* ase = dyn_cast<ArraySubscriptExpr>(ptr_expr)) {
        const Expr* base = strip_wrappers_keep_mte(ase->getBase());
        if (!base) return nullptr;
        if (base->getType()->isPointerType()) {
            if (const Expr* inner = resolve_syntactic_deref_target(base, prov, depth + 1)) {
                if (inner->getType()->isArrayType()) return nullptr;
                return resolve_syntactic_deref_target(inner, prov, depth + 1);
            }
        }
        return nullptr;
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(ptr_expr)) {
        const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
        if (!vd || isa<ParmVarDecl>(vd)) return nullptr;
        if (prov && prov->state &&
            (!vd->hasLocalStorage() || vd->getDeclContext() == prov->current_fn)) {
            return nullptr;
        }
        if ((vd->isInitCapture() || vd->hasLocalStorage()) && vd->hasInit() &&
            (is_tracked_ptr_type(vd->getType()) || vd->getType()->isReferenceType())) {
            return resolve_syntactic_deref_target(vd->getInit(), prov, depth + 1);
        }
    }
    return nullptr;
}

bool is_std_array_or_view_ptr_accessor_name(llvm::StringRef name) {
    return name == "data" || name == "begin" || name == "end" || name == "cbegin" ||
           name == "cend";
}

bool is_std_array_or_view_elem_accessor_method(const CXXMethodDecl* md, unsigned num_args) {
    if (!md) return false;
    if (md->getOverloadedOperator() == OO_Subscript && num_args == 1) return true;
    if (!md->getIdentifier()) return false;
    const llvm::StringRef name = md->getName();
    if ((name == "front" || name == "back") && num_args == 0) return true;
    if (name == "at" && num_args == 1) return true;
    return false;
}

const Expr* get_std_array_elem_accessor_receiver(const Expr* e) {
    if (!e) return nullptr;
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(e)) {
        if (op->getOperator() == OO_Subscript && op->getNumArgs() == 2) {
            const CXXRecordDecl* rd =
                op->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
            if (is_std_array_record(rd)) return op->getArg(0);
        }
        return nullptr;
    }
    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
        const CXXMethodDecl* md = mce->getMethodDecl();
        if (md && is_std_array_record(md->getParent()) &&
            is_std_array_or_view_elem_accessor_method(md, mce->getNumArgs())) {
            return mce->getImplicitObjectArgument();
        }
        return nullptr;
    }
    if (const auto* call = dyn_cast<CallExpr>(e)) {
        if (const FunctionDecl* fn = call->getDirectCallee();
            fn && fn->getIdentifier() && fn->getName() == "get" &&
            is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
            const CXXRecordDecl* rd =
                call->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
            if (is_std_array_record(rd)) return call->getArg(0);
        }
    }
    return nullptr;
}

const Expr* get_tracked_view_elem_accessor_receiver(const Expr* e) {
    if (!e) return nullptr;
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(e)) {
        if (op->getOperator() == OO_Subscript && op->getNumArgs() == 2 &&
            is_tracked_view_type(op->getArg(0)->getType())) {
            return op->getArg(0);
        }
        return nullptr;
    }
    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
        const CXXMethodDecl* md = mce->getMethodDecl();
        if (md && md->getParent() &&
            (is_std_record_named(md->getParent(), "span") ||
             is_std_record_named(md->getParent(), "basic_string_view")) &&
            is_std_array_or_view_elem_accessor_method(md, mce->getNumArgs())) {
            return mce->getImplicitObjectArgument();
        }
    }
    return nullptr;
}

struct ResolvedAssignCall {
    const CallExpr* call = nullptr;
    const CXXMethodDecl* method = nullptr;
    const Expr* lhs = nullptr;
    const Expr* rhs = nullptr;
    const CXXRecordDecl* lhs_record = nullptr;
    bool is_member_call = false;
    bool is_invoke = false;
};

ResolvedAssignCall resolve_overloaded_assign_call(const ASTContext* ctx, const Stmt* s);

bool receiver_is_local_stack_storage(const Expr* obj,
                                     const ASTContext& ctx,
                                     unsigned depth,
                                     const StackProvContext* prov) {
    if (!obj || depth > 8) return false;
    const Expr* raw = strip_wrappers_keep_mte(obj);
    if (!raw) return false;
    if (raw->getType()->isPointerType()) {
        return expr_points_to_local_stack(obj, ctx, depth + 1, prov);
    }
    return expr_is_local_stack_lvalue(obj, ctx, depth + 1, prov);
}

bool agg_receiver_carries_local_stack(const Expr* obj,
                                      const ASTContext& ctx,
                                      unsigned depth,
                                      const StackProvContext* prov) {
    if (!obj || depth > 8) return false;
    const Expr* stripped = strip_wrappers(obj);
    if (!stripped) return false;
    if (stripped->getType()->isPointerType()) {
        if (prov && prov->state) {
            if (TrackedSlot slot = resolve_addr_of_tracked_slot(obj, *prov->state);
                slot.valid()) {
                if (prov->state->slot_is_tainted(slot)) return true;
                if (!slot.var->hasLocalStorage() ||
                    slot.var->getDeclContext() == prov->current_fn) {
                    return false;
                }
            }
        }
        if (const Expr* target = resolve_syntactic_deref_target(obj, prov, depth + 1)) {
            return !eval_agg_taint(target, ctx, depth + 1, prov).empty();
        }
        return false;
    }
    return !eval_agg_taint(obj, ctx, depth + 1, prov).empty();
}

// Recognize `std::array` and tracked view (`std::span` / `std::basic_string_view`)
// storage-pointer/iterator accessors (`data`, `begin`, `end`, `cbegin`, `cend`)
// and their free `std::` helper counterparts, deriving stack provenance from the
// receiver/argument.
bool eval_std_storage_accessor_call(const CallExpr* call,
                                    const ASTContext& ctx,
                                    unsigned depth,
                                    const StackProvContext* prov,
                                    bool& matched) {
    matched = false;
    if (!call || depth > 8) return false;
    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(call)) {
        const CXXMethodDecl* md = mce->getMethodDecl();
        if (md && md->getParent() && md->getIdentifier() && mce->getNumArgs() == 0 &&
            is_std_array_or_view_ptr_accessor_name(md->getName())) {
            if (is_std_array_record(md->getParent())) {
                matched = true;
                return receiver_is_local_stack_storage(mce->getImplicitObjectArgument(), ctx,
                                                       depth + 1, prov);
            }
            if (is_std_record_named(md->getParent(), "span") ||
                is_std_record_named(md->getParent(), "basic_string_view")) {
                matched = true;
                return agg_receiver_carries_local_stack(mce->getImplicitObjectArgument(), ctx,
                                                        depth + 1, prov);
            }
        }
        return false;
    }
    if (const FunctionDecl* fn = call->getDirectCallee();
        fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
        call->getNumArgs() == 1 && is_std_array_or_view_ptr_accessor_name(fn->getName())) {
        const Expr* arg0 = call->getArg(0);
        const Expr* raw0 = strip_wrappers_keep_mte(arg0);
        if (!raw0) return false;
        const QualType aty = raw0->getType().getNonReferenceType();
        if (aty->isArrayType() || is_std_array_record(aty->getAsCXXRecordDecl())) {
            matched = true;
            return expr_is_local_stack_lvalue(arg0, ctx, depth + 1, prov);
        }
        if (is_tracked_view_type(aty)) {
            matched = true;
            return !eval_agg_taint(arg0, ctx, depth + 1, prov).empty();
        }
    }
    return false;
}

// Check if an expression refers to an lvalue residing in local stack storage.
bool expr_is_local_stack_lvalue(const Expr* e,
                                const ASTContext& ctx,
                                unsigned depth,
                                const StackProvContext* prov) {
    if (!e || depth > 8) return false;
    e = strip_wrappers_keep_mte(e);
    if (!e) return false;
    if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
        return is_local_materialized_temporary(mte);
    }
    if (const auto* ece = dyn_cast<ExplicitCastExpr>(e)) {
        if (ece->isGLValue()) {
            return expr_is_local_stack_lvalue(ece->getSubExpr(), ctx, depth + 1, prov);
        }
        return false;
    }
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
        return expr_is_local_stack_lvalue(die->getExpr(), ctx, depth + 1, prov);
    }
    if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(e)) {
        return expr_is_local_stack_lvalue(dae->getExpr(), ctx, depth + 1, prov);
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        if (is_local_stack_var(dre->getDecl())) return true;
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
            vd && vd->getType()->isReferenceType()) {
            const VarDecl* canon = vd->getCanonicalDecl();
            if (prov && prov->state) {
                if (auto it = prov->state->ref_prov.find(canon);
                    it != prov->state->ref_prov.end()) {
                    return it->second;
                }
                if (vd->getDeclContext() == prov->current_fn) {
                    return false;
                }
            }
            if (!isa<ParmVarDecl>(vd) && (vd->isInitCapture() || vd->hasLocalStorage()) &&
                vd->hasInit()) {
                return expr_is_local_stack_lvalue(vd->getInit(), ctx, depth + 1, prov);
            }
        }
        return false;
    }
    if (const Expr* arr_recv = get_std_array_elem_accessor_receiver(e)) {
        return receiver_is_local_stack_storage(arr_recv, ctx, depth + 1, prov);
    }
    if (const Expr* view_recv = get_tracked_view_elem_accessor_receiver(e)) {
        return agg_receiver_carries_local_stack(view_recv, ctx, depth + 1, prov);
    }
    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
        const CXXMethodDecl* md = mce->getMethodDecl();
        if (md && is_std_record_named(md->getParent(), "reference_wrapper")) {
            if ((md->getIdentifier() && md->getName() == "get") || isa<CXXConversionDecl>(md)) {
                return expr_ref_wrapper_targets_local_stack(mce->getImplicitObjectArgument(), ctx,
                                                            depth + 1, prov);
            }
        }
        return false;
    }
    if (const auto* call = dyn_cast<CallExpr>(e)) {
        if (const FunctionDecl* fn = call->getDirectCallee();
            fn && fn->getIdentifier() &&
            (fn->getName() == "move" || fn->getName() == "forward" ||
             fn->getName() == "as_const") &&
            is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
            return expr_is_local_stack_lvalue(call->getArg(0), ctx, depth + 1, prov);
        }
        return false;
    }
    if (const auto* me = dyn_cast<MemberExpr>(e)) {
        const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
        if (!fd) return false;
        if (fd->getType()->isReferenceType()) {
            if (prov && prov->state) {
                bool unknown_deref = false;
                TrackedSlot base_slot =
                    me->isArrow() ? resolve_addr_of_tracked_slot(me->getBase(), *prov->state)
                                  : resolve_tracked_slot(me->getBase(), *prov->state,
                                                         unknown_deref);
                if (base_slot.valid()) {
                    if (base_slot.fields.size() < 4) {
                        base_slot.fields.push_back(fd->getCanonicalDecl());
                    }
                    return prov->state->slot_is_tainted(base_slot);
                }
            }
            return false;
        }
        if (!me->isArrow()) {
            return expr_is_local_stack_lvalue(me->getBase(), ctx, depth + 1, prov);
        }
        return expr_points_to_local_stack(me->getBase(), ctx, depth + 1, prov);
    }
    if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
        const Expr* base = strip_wrappers_keep_mte(ase->getBase());
        if (!base) return false;
        if (base->getType()->isArrayType()) {
            return expr_is_local_stack_lvalue(base, ctx, depth + 1, prov);
        }
        return expr_points_to_local_stack(base, ctx, depth + 1, prov);
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
        if (uo->getOpcode() == UO_Deref) {
            return expr_points_to_local_stack(uo->getSubExpr(), ctx, depth + 1, prov);
        }
        return false;
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
        if (bo->getOpcode() == BO_Comma) {
            return expr_is_local_stack_lvalue(bo->getRHS(), ctx, depth + 1, prov);
        }
        return false;
    }
    if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
        return expr_is_local_stack_lvalue(co->getTrueExpr(), ctx, depth + 1, prov) ||
               expr_is_local_stack_lvalue(co->getFalseExpr(), ctx, depth + 1, prov);
    }
    return false;
}

// Check if a pointer expression points to a local stack variable (e.g. &local,
// decayed local array, or a pointer holding a local stack address).
bool expr_points_to_local_stack(const Expr* e,
                                const ASTContext& ctx,
                                unsigned depth,
                                const StackProvContext* prov) {
    if (!e || depth > 8) return false;
    e = strip_void_ptr_casts_keep_mte(e);
    if (!e) return false;
    if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
        if (mte->getType()->isArrayType()) {
            return is_local_materialized_temporary(mte);
        }
        return expr_points_to_local_stack(mte->getSubExpr(), ctx, depth + 1, prov);
    }
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
        return expr_points_to_local_stack(die->getExpr(), ctx, depth + 1, prov);
    }
    if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(e)) {
        return expr_points_to_local_stack(dae->getExpr(), ctx, depth + 1, prov);
    }

    if (prov && prov->state) {
        if (auto it = prov->state->expr_prov.find(e); it != prov->state->expr_prov.end()) {
            return it->second;
        }
    }

    // An array expression (before array-to-pointer decay) points to local stack
    // storage iff the array lvalue itself resides on the local stack.
    if (e->getType()->isArrayType()) {
        return expr_is_local_stack_lvalue(e, ctx, depth + 1, prov);
    }

    if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
        if (uo->getOpcode() == UO_AddrOf) {
            return expr_is_local_stack_lvalue(uo->getSubExpr(), ctx, depth + 1, prov);
        }
        if ((uo->getOpcode() == UO_PreInc || uo->getOpcode() == UO_PreDec ||
             uo->getOpcode() == UO_PostInc || uo->getOpcode() == UO_PostDec) &&
            e->getType()->isPointerType()) {
            return expr_points_to_local_stack(uo->getSubExpr(), ctx, depth + 1, prov);
        }
        if (uo->getOpcode() == UO_Deref) {
            if (prov && prov->state) {
                bool unknown_deref = false;
                const TrackedSlot slot = resolve_tracked_slot(e, *prov->state, unknown_deref);
                if (slot.valid()) {
                    if (slot.fields.empty() && is_tracked_ptr_type(slot.var->getType())) {
                        if (auto pit = prov->state->ptr_prov.find(slot.var);
                            pit != prov->state->ptr_prov.end()) {
                            return pit->second;
                        }
                        if (!slot.var->hasLocalStorage() ||
                            slot.var->getDeclContext() == prov->current_fn) {
                            return false;
                        }
                    } else {
                        if (prov->state->slot_is_tainted(slot)) return true;
                        if (!slot.var->hasLocalStorage() ||
                            slot.var->getDeclContext() == prov->current_fn) {
                            return false;
                        }
                    }
                }
            }
            if (const Expr* target =
                    resolve_syntactic_deref_target(uo->getSubExpr(), prov, depth + 1)) {
                if (target->getType()->isArrayType()) {
                    return !eval_agg_taint(target, ctx, depth + 1, prov).empty();
                }
                return expr_points_to_local_stack(target, ctx, depth + 1, prov);
            }
            return false;
        }
        return false;
    }
    if (const auto* call = dyn_cast<CallExpr>(e)) {
        bool matched_accessor = false;
        const bool accessor_local =
            eval_std_storage_accessor_call(call, ctx, depth, prov, matched_accessor);
        if (matched_accessor) {
            return accessor_local;
        }
        if (const Expr* arr_recv = get_std_array_elem_accessor_receiver(call)) {
            return agg_receiver_carries_local_stack(arr_recv, ctx, depth + 1, prov);
        }
        if (const FunctionDecl* fn = call->getDirectCallee()) {
            if (fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
                call->getNumArgs() == 1) {
                const llvm::StringRef name = fn->getName();
                if (name == "addressof") {
                    return expr_is_local_stack_lvalue(call->getArg(0), ctx, depth + 1, prov);
                }
                if (name == "move" || name == "forward") {
                    return expr_points_to_local_stack(call->getArg(0), ctx, depth + 1, prov);
                }
            }
        }
        return false;
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
        if (bo->getOpcode() == BO_Add && e->getType()->isPointerType()) {
            const Expr* lhs = strip_wrappers_keep_mte(bo->getLHS());
            const Expr* rhs = strip_wrappers_keep_mte(bo->getRHS());
            if (lhs && (lhs->getType()->isPointerType() || lhs->getType()->isArrayType())) {
                return expr_points_to_local_stack(lhs, ctx, depth + 1, prov);
            }
            if (rhs && (rhs->getType()->isPointerType() || rhs->getType()->isArrayType())) {
                return expr_points_to_local_stack(rhs, ctx, depth + 1, prov);
            }
        } else if (bo->getOpcode() == BO_Sub && e->getType()->isPointerType()) {
            const Expr* lhs = strip_wrappers_keep_mte(bo->getLHS());
            if (lhs && (lhs->getType()->isPointerType() || lhs->getType()->isArrayType())) {
                return expr_points_to_local_stack(lhs, ctx, depth + 1, prov);
            }
        } else if ((bo->getOpcode() == BO_AddAssign || bo->getOpcode() == BO_SubAssign) &&
                   e->getType()->isPointerType()) {
            return expr_points_to_local_stack(bo->getLHS(), ctx, depth + 1, prov);
        } else if (bo->getOpcode() == BO_Assign && e->getType()->isPointerType()) {
            return expr_points_to_local_stack(bo->getRHS(), ctx, depth + 1, prov);
        } else if (bo->getOpcode() == BO_Comma) {
            return expr_points_to_local_stack(bo->getRHS(), ctx, depth + 1, prov);
        }
        return false;
    }
    if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
        return expr_points_to_local_stack(co->getTrueExpr(), ctx, depth + 1, prov) ||
               expr_points_to_local_stack(co->getFalseExpr(), ctx, depth + 1, prov);
    }
    if (isa<MemberExpr>(e) || isa<ArraySubscriptExpr>(e)) {
        if (prov && prov->state) {
            bool unknown_deref = false;
            const TrackedSlot slot = resolve_tracked_slot(e, *prov->state, unknown_deref);
            if (slot.valid()) {
                if (slot.fields.empty() && is_tracked_ptr_type(slot.var->getType())) {
                    if (auto pit = prov->state->ptr_prov.find(slot.var);
                        pit != prov->state->ptr_prov.end()) {
                        return pit->second;
                    }
                    if (!slot.var->hasLocalStorage() ||
                        slot.var->getDeclContext() == prov->current_fn) {
                        return false;
                    }
                } else {
                    if (prov->state->slot_is_tainted(slot)) return true;
                    if (!slot.var->hasLocalStorage() ||
                        slot.var->getDeclContext() == prov->current_fn) {
                        return false;
                    }
                }
            }
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            const Expr* base = strip_wrappers_keep_mte(ase->getBase());
            if (!base) return false;
            if (base->getType()->isArrayType()) {
                return !eval_agg_taint(base, ctx, depth + 1, prov).empty();
            }
            if (const Expr* target = resolve_syntactic_deref_target(base, prov, depth + 1)) {
                if (target->getType()->isArrayType()) {
                    return !eval_agg_taint(target, ctx, depth + 1, prov).empty();
                }
                return expr_points_to_local_stack(target, ctx, depth + 1, prov);
            }
            return false;
        }
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
            if (!fd) return false;
            const Expr* base_obj =
                me->isArrow() ? resolve_syntactic_deref_target(me->getBase(), prov, depth + 1)
                              : me->getBase();
            if (!base_obj) return false;
            const FieldPath fpath{fd->getCanonicalDecl()};
            AggTaintSet base_taint = eval_agg_taint(base_obj, ctx, depth + 1, prov);
            for (const FieldPath& fp : base_taint) {
                if (is_field_path_prefix(fp, fpath) || is_field_path_prefix(fpath, fp)) {
                    return true;
                }
            }
        }
        return false;
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
        if (!vd) return false;
        const VarDecl* canon = vd->getCanonicalDecl();
        if (prov && prov->state) {
            if (auto rit = prov->state->ref_alias.find(canon);
                rit != prov->state->ref_alias.end()) {
                const TrackedSlot& target = rit->second;
                if (target.fields.empty() && is_tracked_ptr_type(target.var->getType())) {
                    return prov->state->ptr_prov.lookup(target.var);
                }
                return prov->state->slot_is_tainted(target);
            }
            if (auto pit = prov->state->ptr_prov.find(canon); pit != prov->state->ptr_prov.end()) {
                return pit->second;
            }
            if (!vd->hasLocalStorage() || vd->getDeclContext() == prov->current_fn) {
                return false;
            }
        }
        if (isa<ParmVarDecl>(vd)) return false;
        // Fallback when CFG provenance is unavailable (e.g. outer-scope captures).
        if ((vd->isInitCapture() || vd->hasLocalStorage()) &&
            is_tracked_ptr_type(vd->getType())) {
            if (const Expr* init = vd->getInit()) {
                return expr_points_to_local_stack(init, ctx, depth + 1, prov);
            }
        }
        return false;
    }
    return false;
}

bool is_std_ref_or_cref_call(const Expr* e, const Expr*& inner_arg) {
    e = strip_wrappers(e);
    const auto* call = dyn_cast_or_null<CallExpr>(e);
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* fn = call->getDirectCallee();
    if (!fn || !fn->getIdentifier()) return false;
    if (!is_in_std_namespace(fn->getDeclContext())) return false;
    if (fn->getName() == "ref" || fn->getName() == "cref") {
        inner_arg = call->getArg(0);
        return true;
    }
    return false;
}

// Check if a std::reference_wrapper<T> expression targets a local stack lvalue.
bool expr_ref_wrapper_targets_local_stack(const Expr* e,
                                          const ASTContext& ctx,
                                          unsigned depth,
                                          const StackProvContext* prov) {
    if (!e || depth > 8) return false;
    e = strip_wrappers(e);
    if (!e) return false;
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
        return expr_ref_wrapper_targets_local_stack(die->getExpr(), ctx, depth + 1, prov);
    }
    if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(e)) {
        return expr_ref_wrapper_targets_local_stack(dae->getExpr(), ctx, depth + 1, prov);
    }

    if (prov && prov->state) {
        if (auto it = prov->state->expr_prov.find(e); it != prov->state->expr_prov.end()) {
            return it->second;
        }
    }

    const Expr* ref_inner = nullptr;
    if (is_std_ref_or_cref_call(e, ref_inner)) {
        if (!ref_inner || ref_inner->isTypeDependent()) return false;
        if (get_std_template_first_type_arg(ref_inner->getType(), "reference_wrapper")) {
            return expr_ref_wrapper_targets_local_stack(ref_inner, ctx, depth + 1, prov);
        }
        return expr_is_local_stack_lvalue(ref_inner, ctx, depth + 1, prov);
    }
    if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
        return expr_ref_wrapper_targets_local_stack(fce->getSubExpr(), ctx, depth + 1, prov);
    }
    if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
        const CXXConstructorDecl* cd = ctor->getConstructor();
        if (!cd || !is_std_record_named(cd->getParent(), "reference_wrapper") ||
            ctor->getNumArgs() < 1) {
            return false;
        }
        const Expr* arg0 = ctor->getArg(0);
        if (!arg0 || arg0->isTypeDependent()) return false;
        if (get_std_template_first_type_arg(arg0->getType(), "reference_wrapper")) {
            return expr_ref_wrapper_targets_local_stack(arg0, ctx, depth + 1, prov);
        }
        return expr_is_local_stack_lvalue(arg0, ctx, depth + 1, prov);
    }
    if (const auto* ile = dyn_cast<InitListExpr>(e)) {
        if (get_std_template_first_type_arg(ile->getType(), "reference_wrapper") &&
            ile->getNumInits() == 1) {
            const Expr* arg0 = ile->getInit(0);
            if (!arg0 || arg0->isTypeDependent()) return false;
            if (get_std_template_first_type_arg(arg0->getType(), "reference_wrapper")) {
                return expr_ref_wrapper_targets_local_stack(arg0, ctx, depth + 1, prov);
            }
            return expr_is_local_stack_lvalue(arg0, ctx, depth + 1, prov);
        }
        return false;
    }
    if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, e);
        assign.call && is_std_record_named(assign.lhs_record, "reference_wrapper")) {
        return expr_ref_wrapper_targets_local_stack(assign.rhs, ctx, depth + 1, prov);
    }
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(e)) {
        if (const Expr* arr_recv = get_std_array_elem_accessor_receiver(op)) {
            return agg_receiver_carries_local_stack(arr_recv, ctx, depth + 1, prov);
        }
        return false;
    }
    if (const auto* call = dyn_cast<CallExpr>(e)) {
        if (const Expr* arr_recv = get_std_array_elem_accessor_receiver(call)) {
            return agg_receiver_carries_local_stack(arr_recv, ctx, depth + 1, prov);
        }
        if (const FunctionDecl* fn = call->getDirectCallee();
            fn && fn->getIdentifier() &&
            (fn->getName() == "move" || fn->getName() == "forward") &&
            is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
            return expr_ref_wrapper_targets_local_stack(call->getArg(0), ctx, depth + 1, prov);
        }
        return false;
    }
    if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
        return expr_ref_wrapper_targets_local_stack(co->getTrueExpr(), ctx, depth + 1, prov) ||
               expr_ref_wrapper_targets_local_stack(co->getFalseExpr(), ctx, depth + 1, prov);
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
        if (bo->getOpcode() == BO_Comma) {
            return expr_ref_wrapper_targets_local_stack(bo->getRHS(), ctx, depth + 1, prov);
        }
        return false;
    }
    if (isa<MemberExpr>(e) || isa<ArraySubscriptExpr>(e) ||
        (isa<UnaryOperator>(e) && cast<UnaryOperator>(e)->getOpcode() == UO_Deref)) {
        if (prov && prov->state) {
            bool unknown_deref = false;
            const TrackedSlot slot = resolve_tracked_slot(e, *prov->state, unknown_deref);
            if (slot.valid()) {
                if (slot.fields.empty() && is_tracked_rw_type(slot.var->getType())) {
                    if (auto wit = prov->state->rw_prov.find(slot.var);
                        wit != prov->state->rw_prov.end()) {
                        return wit->second;
                    }
                    if (!slot.var->hasLocalStorage() ||
                        slot.var->getDeclContext() == prov->current_fn) {
                        return false;
                    }
                } else {
                    if (prov->state->slot_is_tainted(slot)) return true;
                    if (!slot.var->hasLocalStorage() ||
                        slot.var->getDeclContext() == prov->current_fn) {
                        return false;
                    }
                }
            }
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (const Expr* target =
                    resolve_syntactic_deref_target(uo->getSubExpr(), prov, depth + 1)) {
                if (target->getType()->isArrayType()) {
                    return !eval_agg_taint(target, ctx, depth + 1, prov).empty();
                }
                return expr_ref_wrapper_targets_local_stack(target, ctx, depth + 1, prov);
            }
            return false;
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            const Expr* base = strip_wrappers_keep_mte(ase->getBase());
            if (!base) return false;
            if (base->getType()->isArrayType()) {
                return !eval_agg_taint(base, ctx, depth + 1, prov).empty();
            }
            if (const Expr* target = resolve_syntactic_deref_target(base, prov, depth + 1)) {
                if (target->getType()->isArrayType()) {
                    return !eval_agg_taint(target, ctx, depth + 1, prov).empty();
                }
                return expr_ref_wrapper_targets_local_stack(target, ctx, depth + 1, prov);
            }
            return false;
        }
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
            if (!fd) return false;
            const Expr* base_obj =
                me->isArrow() ? resolve_syntactic_deref_target(me->getBase(), prov, depth + 1)
                              : me->getBase();
            if (!base_obj) return false;
            const FieldPath fpath{fd->getCanonicalDecl()};
            AggTaintSet base_taint = eval_agg_taint(base_obj, ctx, depth + 1, prov);
            for (const FieldPath& fp : base_taint) {
                if (is_field_path_prefix(fp, fpath) || is_field_path_prefix(fpath, fp)) {
                    return true;
                }
            }
        }
        return false;
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
        if (!vd) return false;
        const VarDecl* canon = vd->getCanonicalDecl();
        if (prov && prov->state) {
            if (auto rit = prov->state->ref_alias.find(canon);
                rit != prov->state->ref_alias.end()) {
                const TrackedSlot& target = rit->second;
                if (target.fields.empty() && is_tracked_rw_type(target.var->getType())) {
                    return prov->state->rw_prov.lookup(target.var);
                }
                return prov->state->slot_is_tainted(target);
            }
            if (auto wit = prov->state->rw_prov.find(canon); wit != prov->state->rw_prov.end()) {
                return wit->second;
            }
            if (!vd->hasLocalStorage() || vd->getDeclContext() == prov->current_fn) {
                return false;
            }
        }
        if (isa<ParmVarDecl>(vd)) return false;
        if ((vd->isInitCapture() || vd->hasLocalStorage()) &&
            is_tracked_rw_type(vd->getType())) {
            if (const Expr* init = vd->getInit()) {
                return expr_ref_wrapper_targets_local_stack(init, ctx, depth + 1, prov);
            }
        }
        return false;
    }
    return false;
}

// Compute the set of FieldPaths within an aggregate/view/array expression that
// may carry local-stack provenance.
AggTaintSet eval_agg_taint(const Expr* e,
                           const ASTContext& ctx,
                           unsigned depth,
                           const StackProvContext* prov) {
    AggTaintSet result;
    if (!e || depth > 8 || e->isTypeDependent() || e->isValueDependent()) return result;
    e = strip_wrappers(e);
    if (!e) return result;
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
        return eval_agg_taint(die->getExpr(), ctx, depth + 1, prov);
    }
    if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(e)) {
        return eval_agg_taint(dae->getExpr(), ctx, depth + 1, prov);
    }

    if (prov && prov->state) {
        if (auto it = prov->state->expr_agg_prov.find(e);
            it != prov->state->expr_agg_prov.end()) {
            return it->second;
        }
    }

    const QualType ty = e->getType().getNonReferenceType();
    if (!type_can_hold_stack_prov(ctx, ty)) return result;

    if (ty->isPointerType()) {
        if (expr_points_to_local_stack(e, ctx, depth + 1, prov)) {
            result.insert(FieldPath{});
        }
        return result;
    }
    if (is_tracked_rw_type(ty)) {
        if (expr_ref_wrapper_targets_local_stack(e, ctx, depth + 1, prov)) {
            result.insert(FieldPath{});
        }
        return result;
    }
    if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
        return eval_agg_taint(fce->getSubExpr(), ctx, depth + 1, prov);
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
        if (bo->getOpcode() == BO_Comma || bo->getOpcode() == BO_Assign) {
            return eval_agg_taint(bo->getRHS(), ctx, depth + 1, prov);
        }
        return result;
    }
    if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
        result = eval_agg_taint(co->getTrueExpr(), ctx, depth + 1, prov);
        AggTaintSet f = eval_agg_taint(co->getFalseExpr(), ctx, depth + 1, prov);
        result.insert(f.begin(), f.end());
        return result;
    }
    if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, e); assign.call) {
        return eval_agg_taint(assign.rhs, ctx, depth + 1, prov);
    }
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(e)) {
        if (const Expr* arr_recv = get_std_array_elem_accessor_receiver(op)) {
            if (agg_receiver_carries_local_stack(arr_recv, ctx, depth + 1, prov)) {
                return collect_trackable_leaf_paths(ctx, ty);
            }
            return result;
        }
        return result;
    }
    if (const auto* call = dyn_cast<CallExpr>(e)) {
        if (const FunctionDecl* fn = call->getDirectCallee();
            fn && fn->getIdentifier() &&
            (fn->getName() == "move" || fn->getName() == "forward") &&
            is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
            return eval_agg_taint(call->getArg(0), ctx, depth + 1, prov);
        }
        bool matched_accessor = false;
        const bool accessor_local =
            eval_std_storage_accessor_call(call, ctx, depth, prov, matched_accessor);
        if (matched_accessor) {
            if (accessor_local) {
                return collect_trackable_leaf_paths(ctx, ty);
            }
            return result;
        }
        if (const Expr* arr_recv = get_std_array_elem_accessor_receiver(call)) {
            if (agg_receiver_carries_local_stack(arr_recv, ctx, depth + 1, prov)) {
                return collect_trackable_leaf_paths(ctx, ty);
            }
            return result;
        }
        if (is_tracked_view_type(ty)) {
            if (const auto* mce = dyn_cast<CXXMemberCallExpr>(call)) {
                const Expr* raw_obj = mce->getImplicitObjectArgument();
                const Expr* obj = strip_wrappers(raw_obj);
                if (obj) {
                    QualType obj_ty = obj->getType().getNonReferenceType();
                    const bool is_ptr = obj_ty->isPointerType();
                    if (is_ptr) obj_ty = obj_ty->getPointeeType().getNonReferenceType();
                    if (is_tracked_view_type(obj_ty)) {
                        if (agg_receiver_carries_local_stack(raw_obj, ctx, depth + 1, prov)) {
                            result.insert(FieldPath{});
                        }
                    } else if (obj_ty->isRecordType() &&
                               receiver_is_local_stack_storage(raw_obj, ctx, depth + 1, prov)) {
                        result.insert(FieldPath{});
                    }
                }
            }
        }
        return result;
    }
    auto eval_agg_init_list = [&](llvm::ArrayRef<const Expr*> inits,
                                  const FieldDecl* union_field,
                                  const Expr* array_filler) -> AggTaintSet {
        AggTaintSet out;
        if (is_tracked_view_type(ty)) {
            for (const Expr* elem : inits) {
                if (!elem || elem->isTypeDependent()) continue;
                const Expr* se = strip_wrappers(elem);
                if (!se) continue;
                const QualType ety = se->getType().getNonReferenceType();
                if ((ety->isPointerType() || ety->isArrayType()) &&
                    expr_points_to_local_stack(elem, ctx, depth + 1, prov)) {
                    out.insert(FieldPath{});
                    return out;
                }
                if (is_tracked_rw_type(ety) &&
                    expr_ref_wrapper_targets_local_stack(elem, ctx, depth + 1, prov)) {
                    out.insert(FieldPath{});
                    return out;
                }
                if (type_can_hold_stack_prov(ctx, ety) &&
                    !eval_agg_taint(elem, ctx, depth + 1, prov).empty()) {
                    out.insert(FieldPath{});
                    return out;
                }
            }
            return out;
        }
        const RecordDecl* rd = ty->getAsRecordDecl();
        if (rd && !rd->isUnion()) {
            unsigned idx = 0;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                for (unsigned b = 0; b < cxx_rd->getNumBases() && idx < inits.size(); ++b, ++idx) {
                    AggTaintSet sub = eval_agg_taint(inits[idx], ctx, depth + 1, prov);
                    out.insert(sub.begin(), sub.end());
                }
            }
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isUnnamedBitField()) continue;
                if (idx >= inits.size()) break;
                const Expr* elem = inits[idx++];
                if (!elem || elem->isTypeDependent()) continue;
                const QualType fty = fd->getType();
                const FieldDecl* fcanon = fd->getCanonicalDecl();
                if (fty->isReferenceType()) {
                    const QualType inner_ty = fty.getNonReferenceType();
                    bool tainted = expr_is_local_stack_lvalue(elem, ctx, depth + 1, prov);
                    if (!tainted && inner_ty->isPointerType()) {
                        tainted = expr_points_to_local_stack(elem, ctx, depth + 1, prov);
                    } else if (!tainted && is_tracked_rw_type(inner_ty)) {
                        tainted = expr_ref_wrapper_targets_local_stack(elem, ctx, depth + 1, prov);
                    } else if (!tainted && type_can_hold_stack_prov(ctx, inner_ty)) {
                        tainted = !eval_agg_taint(elem, ctx, depth + 1, prov).empty();
                    }
                    if (tainted) {
                        out.insert(FieldPath{fcanon});
                    }
                } else if (fty->isPointerType()) {
                    if (expr_points_to_local_stack(elem, ctx, depth + 1, prov)) {
                        out.insert(FieldPath{fcanon});
                    }
                } else if (is_tracked_rw_type(fty)) {
                    if (expr_ref_wrapper_targets_local_stack(elem, ctx, depth + 1, prov)) {
                        out.insert(FieldPath{fcanon});
                    }
                } else if (is_tracked_view_type(fty)) {
                    if (!eval_agg_taint(elem, ctx, depth + 1, prov).empty()) {
                        out.insert(FieldPath{fcanon});
                    }
                } else if (type_can_hold_stack_prov(ctx, fty)) {
                    AggTaintSet sub = eval_agg_taint(elem, ctx, depth + 1, prov);
                    for (const FieldPath& fp : sub) {
                        out.insert(concat_field_paths(FieldPath{fcanon}, fp));
                    }
                }
            }
            return out;
        }
        // Union or array initializer.
        const bool union_ref = union_field && union_field->getType()->isReferenceType();
        auto check_elem = [&](const Expr* elem) -> bool {
            if (!elem || elem->isTypeDependent()) return false;
            if (union_ref && expr_is_local_stack_lvalue(elem, ctx, depth + 1, prov)) return true;
            const Expr* se = strip_wrappers(elem);
            if (!se) return false;
            const QualType ety = se->getType().getNonReferenceType();
            if ((ety->isPointerType() || ety->isArrayType()) &&
                expr_points_to_local_stack(elem, ctx, depth + 1, prov)) {
                return true;
            }
            if (is_tracked_rw_type(ety) &&
                expr_ref_wrapper_targets_local_stack(elem, ctx, depth + 1, prov)) {
                return true;
            }
            if (type_can_hold_stack_prov(ctx, ety) &&
                !eval_agg_taint(elem, ctx, depth + 1, prov).empty()) {
                return true;
            }
            return false;
        };
        for (const Expr* elem : inits) {
            if (check_elem(elem)) {
                out.insert(FieldPath{});
                return out;
            }
        }
        if (check_elem(array_filler)) {
            out.insert(FieldPath{});
        }
        return out;
    };
    if (const auto* ile = dyn_cast<InitListExpr>(e)) {
        const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
        if (!sem) return result;
        llvm::SmallVector<const Expr*, 8> inits(sem->inits().begin(), sem->inits().end());
        const RecordDecl* rd = ty->getAsRecordDecl();
        const FieldDecl* ufd = (rd && rd->isUnion()) ? sem->getInitializedFieldInUnion() : nullptr;
        return eval_agg_init_list(inits, ufd, sem->getArrayFiller());
    }
    if (const auto* plie = dyn_cast<CXXParenListInitExpr>(e)) {
        llvm::SmallVector<const Expr*, 8> inits(plie->getInitExprs().begin(),
                                                plie->getInitExprs().end());
        const RecordDecl* rd = ty->getAsRecordDecl();
        const FieldDecl* ufd = (rd && rd->isUnion()) ? plie->getInitializedFieldInUnion() : nullptr;
        return eval_agg_init_list(inits, ufd, plie->getArrayFiller());
    }
    if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
        const CXXConstructorDecl* cd = ctor->getConstructor();
        if (cd && cd->isCopyOrMoveConstructor() && ctor->getNumArgs() >= 1) {
            return eval_agg_taint(ctor->getArg(0), ctx, depth + 1, prov);
        }
        if (ctor->getNumArgs() == 0) return result;

        const bool is_view = is_tracked_view_type(ty);
        const bool has_ref_field = !is_view && record_has_reference_field(ctx, ty);
        bool any_arg_local = false;
        for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
            const Expr* a = ctor->getArg(i);
            if (!a || a->isTypeDependent() || a->isValueDependent()) continue;
            const Expr* sa = strip_wrappers(a);
            if (!sa || sa->isTypeDependent()) continue;
            const QualType aty = sa->getType().getNonReferenceType();
            if (aty->isPointerType() || aty->isArrayType()) {
                if (expr_points_to_local_stack(a, ctx, depth + 1, prov)) {
                    any_arg_local = true;
                    break;
                }
            } else if (is_tracked_rw_type(aty)) {
                if (expr_ref_wrapper_targets_local_stack(a, ctx, depth + 1, prov)) {
                    any_arg_local = true;
                    break;
                }
            } else if (type_can_hold_stack_prov(ctx, aty)) {
                if (!eval_agg_taint(a, ctx, depth + 1, prov).empty()) {
                    any_arg_local = true;
                    break;
                }
                if (is_view && aty->isRecordType() && !is_tracked_view_type(aty) &&
                    expr_is_local_stack_lvalue(a, ctx, depth + 1, prov)) {
                    any_arg_local = true;
                    break;
                }
            } else if (is_view && aty->isRecordType()) {
                if (expr_is_local_stack_lvalue(a, ctx, depth + 1, prov)) {
                    any_arg_local = true;
                    break;
                }
            } else if (has_ref_field && cd && i < cd->getNumParams() &&
                       cd->getParamDecl(i)->getType()->isLValueReferenceType()) {
                if (expr_is_local_stack_lvalue(a, ctx, depth + 1, prov)) {
                    any_arg_local = true;
                    break;
                }
            }
        }
        if (any_arg_local) {
            return collect_trackable_leaf_paths(ctx, ty);
        }
        return result;
    }

    if (prov && prov->state) {
        bool unknown_deref = false;
        const TrackedSlot slot = resolve_tracked_slot(e, *prov->state, unknown_deref);
        if (slot.valid()) {
            AggTaintSet from_cfg = prov->state->extract_slot_taint(slot, ctx, ty);
            if (!from_cfg.empty()) return from_cfg;
            if (!slot.var->hasLocalStorage() || slot.var->getDeclContext() == prov->current_fn) {
                return result;
            }
        }
    }

    // Fallback when CFG provenance is unavailable (e.g. outer-scope captures).
    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
        if (!vd || isa<ParmVarDecl>(vd)) return result;
        if (prov && prov->state &&
            (!vd->hasLocalStorage() || vd->getDeclContext() == prov->current_fn)) {
            return result;
        }
        if ((vd->isInitCapture() || vd->hasLocalStorage()) && vd->hasInit()) {
            return eval_agg_taint(vd->getInit(), ctx, depth + 1, prov);
        }
    } else if (const auto* uo = dyn_cast<UnaryOperator>(e); uo && uo->getOpcode() == UO_Deref) {
        if (const Expr* target =
                resolve_syntactic_deref_target(uo->getSubExpr(), prov, depth + 1)) {
            if (target->getType()->isArrayType()) {
                if (!eval_agg_taint(target, ctx, depth + 1, prov).empty()) {
                    return collect_trackable_leaf_paths(ctx, ty);
                }
                return result;
            }
            return eval_agg_taint(target, ctx, depth + 1, prov);
        }
    } else if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
        const Expr* base = strip_wrappers_keep_mte(ase->getBase());
        if (!base) return result;
        if (base->getType()->isArrayType()) {
            if (!eval_agg_taint(base, ctx, depth + 1, prov).empty()) {
                return collect_trackable_leaf_paths(ctx, ty);
            }
            return result;
        }
        if (const Expr* target = resolve_syntactic_deref_target(base, prov, depth + 1)) {
            if (target->getType()->isArrayType()) {
                if (!eval_agg_taint(target, ctx, depth + 1, prov).empty()) {
                    return collect_trackable_leaf_paths(ctx, ty);
                }
                return result;
            }
            return eval_agg_taint(target, ctx, depth + 1, prov);
        }
    } else if (const auto* me = dyn_cast<MemberExpr>(e)) {
        if (const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl())) {
            const Expr* base_obj =
                me->isArrow() ? resolve_syntactic_deref_target(me->getBase(), prov, depth + 1)
                              : me->getBase();
            if (!base_obj) return result;
            const FieldPath fpath{fd->getCanonicalDecl()};
            AggTaintSet base_taint = eval_agg_taint(base_obj, ctx, depth + 1, prov);
            for (const FieldPath& fp : base_taint) {
                if (is_field_path_prefix(fp, fpath)) {
                    return collect_trackable_leaf_paths(ctx, ty);
                }
                if (is_field_path_prefix(fpath, fp)) {
                    FieldPath rel(fp.begin() + 1, fp.end());
                    result.insert(std::move(rel));
                }
            }
        }
    }
    return result;
}

bool expr_agg_carries_local_stack(const Expr* e,
                                  const ASTContext& ctx,
                                  unsigned depth = 0,
                                  const StackProvContext* prov = nullptr) {
    return !eval_agg_taint(e, ctx, depth, prov).empty();
}

TrackedSlot resolve_tracked_slot(const Expr* e,
                                 const StackProvState& state,
                                 bool& via_unknown_deref,
                                 unsigned depth) {
    if (!e || depth > 16) return {};
    e = strip_wrappers(e);
    if (!e) return {};
    if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
        if (bo->getOpcode() == BO_Comma) {
            return resolve_tracked_slot(bo->getRHS(), state, via_unknown_deref, depth + 1);
        }
        if (bo->getOpcode() == BO_Assign) {
            return resolve_tracked_slot(bo->getLHS(), state, via_unknown_deref, depth + 1);
        }
        return {};
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
        if (uo->getOpcode() == UO_Deref) {
            TrackedSlot target =
                resolve_addr_of_tracked_slot(uo->getSubExpr(), state, depth + 1);
            if (target.valid()) return target;
            via_unknown_deref = true;
            return {};
        }
        return {};
    }
    if (const auto* me = dyn_cast<MemberExpr>(e)) {
        const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
        if (!fd || fd->getType()->isReferenceType()) return {};
        TrackedSlot base;
        if (!me->isArrow()) {
            base = resolve_tracked_slot(me->getBase(), state, via_unknown_deref, depth + 1);
        } else {
            base = resolve_addr_of_tracked_slot(me->getBase(), state, depth + 1);
            if (!base.valid()) {
                via_unknown_deref = true;
                return {};
            }
        }
        if (!base.valid()) return {};
        if (base.fields.size() < 4) {
            base.fields.push_back(fd->getCanonicalDecl());
        } else {
            base.is_weak = true;
        }
        return base;
    }
    if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
        const Expr* base_expr = strip_wrappers(ase->getBase());
        if (!base_expr) return {};
        if (base_expr->getType()->isArrayType()) {
            TrackedSlot base =
                resolve_tracked_slot(base_expr, state, via_unknown_deref, depth + 1);
            if (base.valid()) {
                base.is_weak = true;
                return base;
            }
            return {};
        }
        if (base_expr->getType()->isPointerType()) {
            TrackedSlot base = resolve_addr_of_tracked_slot(base_expr, state, depth + 1);
            if (base.valid()) {
                const Expr* idx_expr = strip_wrappers(ase->getIdx());
                const auto* il = dyn_cast_or_null<IntegerLiteral>(idx_expr);
                if (!il || il->getValue() != 0) {
                    base.is_weak = true;
                }
                return base;
            }
        }
        via_unknown_deref = true;
        return {};
    }
    if (const Expr* arr_recv = get_std_array_elem_accessor_receiver(e)) {
        const Expr* raw = strip_wrappers(arr_recv);
        if (!raw) return {};
        TrackedSlot base =
            raw->getType()->isPointerType()
                ? resolve_addr_of_tracked_slot(arr_recv, state, depth + 1)
                : resolve_tracked_slot(arr_recv, state, via_unknown_deref, depth + 1);
        if (base.valid()) {
            base.is_weak = true;
            return base;
        }
        if (raw->getType()->isPointerType()) {
            via_unknown_deref = true;
        }
        return {};
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
        if (!vd) return {};
        const VarDecl* canon = vd->getCanonicalDecl();
        if (auto rit = state.ref_alias.find(canon); rit != state.ref_alias.end()) {
            return rit->second;
        }
        if (vd->getType()->isReferenceType()) {
            if (isa<ParmVarDecl>(vd)) return TrackedSlot{canon, {}, false};
            return {};
        }
        return TrackedSlot{canon, {}, false};
    }
    return {};
}

TrackedSlot resolve_addr_of_tracked_slot(const Expr* e,
                                         const StackProvState& state,
                                         unsigned depth) {
    if (!e || depth > 16) return {};
    e = strip_void_ptr_casts(e);
    if (!e) return {};
    if (e->getType()->isArrayType()) {
        bool unknown_deref = false;
        TrackedSlot base = resolve_tracked_slot(e, state, unknown_deref, depth + 1);
        if (base.valid()) {
            base.is_weak = true;
            return base;
        }
        return {};
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
        if (uo->getOpcode() == UO_AddrOf) {
            bool unknown_deref = false;
            return resolve_tracked_slot(uo->getSubExpr(), state, unknown_deref, depth + 1);
        }
        if (uo->getOpcode() == UO_Deref) {
            bool unknown_deref = false;
            TrackedSlot slot = resolve_tracked_slot(e, state, unknown_deref, depth + 1);
            if (slot.valid() && slot.fields.empty() && !slot.is_weak) {
                if (auto pit = state.ptr_to_var.find(slot.var); pit != state.ptr_to_var.end()) {
                    return pit->second;
                }
            }
        }
        return {};
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
        if (bo->getOpcode() == BO_Comma || bo->getOpcode() == BO_Assign) {
            return resolve_addr_of_tracked_slot(bo->getRHS(), state, depth + 1);
        }
        if ((bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) &&
            e->getType()->isPointerType()) {
            const Expr* ptr_side = nullptr;
            const Expr* int_side = nullptr;
            const Expr* lhs = strip_wrappers(bo->getLHS());
            const Expr* rhs = strip_wrappers(bo->getRHS());
            if (lhs && (lhs->getType()->isPointerType() || lhs->getType()->isArrayType())) {
                ptr_side = bo->getLHS();
                int_side = rhs;
            } else if (bo->getOpcode() == BO_Add && rhs &&
                       (rhs->getType()->isPointerType() || rhs->getType()->isArrayType())) {
                ptr_side = bo->getRHS();
                int_side = lhs;
            }
            if (ptr_side) {
                TrackedSlot base = resolve_addr_of_tracked_slot(ptr_side, state, depth + 1);
                if (base.valid()) {
                    const auto* il = dyn_cast_or_null<IntegerLiteral>(int_side);
                    if (!il || il->getValue() != 0) {
                        base.is_weak = true;
                    }
                    return base;
                }
            }
        }
        return {};
    }
    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
        const CXXMethodDecl* md = mce->getMethodDecl();
        if (md && is_std_array_record(md->getParent()) && md->getIdentifier() &&
            mce->getNumArgs() == 0 && is_std_array_or_view_ptr_accessor_name(md->getName())) {
            const Expr* obj = mce->getImplicitObjectArgument();
            const Expr* raw = strip_wrappers(obj);
            if (!raw) return {};
            bool unknown_deref = false;
            TrackedSlot base =
                raw->getType()->isPointerType()
                    ? resolve_addr_of_tracked_slot(obj, state, depth + 1)
                    : resolve_tracked_slot(obj, state, unknown_deref, depth + 1);
            if (base.valid()) {
                base.is_weak = true;
                return base;
            }
        }
        return {};
    }
    if (const auto* call = dyn_cast<CallExpr>(e)) {
        if (const FunctionDecl* fn = call->getDirectCallee();
            fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
            call->getNumArgs() == 1) {
            const llvm::StringRef name = fn->getName();
            if (name == "addressof") {
                bool unknown_deref = false;
                return resolve_tracked_slot(call->getArg(0), state, unknown_deref, depth + 1);
            }
            if (name == "move" || name == "forward") {
                return resolve_addr_of_tracked_slot(call->getArg(0), state, depth + 1);
            }
            if (is_std_array_or_view_ptr_accessor_name(name)) {
                const Expr* arg0 = call->getArg(0);
                const Expr* raw0 = strip_wrappers(arg0);
                if (raw0) {
                    const QualType aty = raw0->getType().getNonReferenceType();
                    if (aty->isArrayType() || is_std_array_record(aty->getAsCXXRecordDecl())) {
                        bool unknown_deref = false;
                        TrackedSlot base =
                            resolve_tracked_slot(arg0, state, unknown_deref, depth + 1);
                        if (base.valid()) {
                            base.is_weak = true;
                            return base;
                        }
                    }
                }
            }
        }
        return {};
    }
    if (isa<DeclRefExpr>(e) || isa<ArraySubscriptExpr>(e)) {
        bool unknown_deref = false;
        TrackedSlot slot = resolve_tracked_slot(e, state, unknown_deref, depth + 1);
        if (slot.valid() && slot.fields.empty() && !slot.is_weak) {
            if (auto pit = state.ptr_to_var.find(slot.var); pit != state.ptr_to_var.end()) {
                return pit->second;
            }
        }
    }
    return {};
}

// Return the index of the first explicit argument in `call` corresponding to
// `callee->getParamDecl(0)`. For `CXXOperatorCallExpr` invoking a member
// operator without an explicit object parameter (both implicit-object and
// C++23 `static` member operators), Clang stores the receiver/object operand
// as `getArg(0)`, so explicit parameters start at argument index 1.
unsigned call_expr_param_arg_offset(const CallExpr* call, const FunctionDecl* callee) {
    if (!call || !callee) return 0;
    if (isa<CXXOperatorCallExpr>(call)) {
        if (const auto* md = dyn_cast<CXXMethodDecl>(callee);
            md && !md->isExplicitObjectMemberFunction()) {
            return 1;
        }
    }
    return 0;
}

// Check whether parameter `idx` of `fn` is a deduced forwarding reference
// (`T&&` or `Args&&...` where `T`/`Args` is a cv-unqualified template type
// parameter of `fn`'s own function template).
bool param_is_forwarding_ref(const FunctionDecl* fn, unsigned idx) {
    if (!fn || idx >= fn->getNumParams()) return false;
    const FunctionTemplateDecl* ftd = fn->getPrimaryTemplate();
    if (!ftd) return false;
    const FunctionDecl* pat = ftd->getTemplatedDecl();
    const TemplateParameterList* tpl = ftd->getTemplateParameters();
    if (!pat || !tpl || pat->getNumParams() == 0) return false;

    const unsigned pat_n = pat->getNumParams();
    unsigned pack_count = 0;
    unsigned pack_pos = pat_n;
    for (unsigned p = 0; p < pat_n; ++p) {
        if (pat->getParamDecl(p)->isParameterPack()) {
            ++pack_count;
            pack_pos = p;
        }
    }

    unsigned pat_idx = idx;
    if (pack_count == 1) {
        const unsigned fixed = pat_n - 1;
        if (fn->getNumParams() < fixed) return false;
        const unsigned pack_len = fn->getNumParams() - fixed;
        if (idx < pack_pos) {
            pat_idx = idx;
        } else if (idx < pack_pos + pack_len) {
            pat_idx = pack_pos;
        } else {
            pat_idx = idx - pack_len + 1;
        }
    } else if (pat_idx >= pat_n) {
        const ParmVarDecl* last = pat->getParamDecl(pat_n - 1);
        if (!last || !last->isParameterPack()) return false;
        pat_idx = pat_n - 1;
    }
    if (pat_idx >= pat_n) return false;

    QualType pat_ty = pat->getParamDecl(pat_idx)->getType();
    if (const auto* pet = pat_ty->getAs<PackExpansionType>()) {
        pat_ty = pet->getPattern();
    }
    const auto* rref = pat_ty->getAs<RValueReferenceType>();
    if (!rref) return false;
    const QualType inner = rref->getPointeeType();
    if (inner.hasQualifiers() || inner.getCanonicalType().hasQualifiers()) return false;
    if (const auto* ttpt = inner->getAs<TemplateTypeParmType>()) {
        return ttpt->getDepth() == tpl->getDepth();
    }
    if (const auto* at = inner->getAs<AutoType>()) {
        if (!at->isDeduced()) return true;
        if (const auto* ttpt = at->getDeducedType()->getAs<TemplateTypeParmType>()) {
            return ttpt->getDepth() == tpl->getDepth();
        }
    }
    return false;
}

// Check whether parameter `idx` of `fn` is an explicit lvalue reference (not a
// deduced forwarding reference T&& or forwarding parameter pack Args&&...).
bool param_is_explicit_lvalue_ref(const FunctionDecl* fn, unsigned idx) {
    if (!fn || idx >= fn->getNumParams()) return false;
    const ParmVarDecl* param = fn->getParamDecl(idx);
    if (!param || !param->getType()->isLValueReferenceType()) return false;
    return !param_is_forwarding_ref(fn, idx);
}

// Check whether parameter `idx` of `fn` is an explicit borrowed reference
// (either an explicit lvalue reference T& / const T& or an explicit
// non-forwarding rvalue reference T&&).
bool param_is_explicit_ref(const FunctionDecl* fn, unsigned idx) {
    if (!fn || idx >= fn->getNumParams()) return false;
    const ParmVarDecl* param = fn->getParamDecl(idx);
    if (!param || !param->getType()->isReferenceType()) return false;
    return !param_is_forwarding_ref(fn, idx);
}

bool is_std_thread_record(const CXXRecordDecl* rd) {
    return is_std_record_named(rd, "thread") || is_std_record_named(rd, "jthread");
}

bool is_std_thread_type(QualType ty) {
    if (ty.isNull()) return false;
    const CXXRecordDecl* rd = ty.getNonReferenceType()->getAsCXXRecordDecl();
    return is_std_thread_record(rd);
}

struct ResolvedThreadMemberCall {
    const CXXMethodDecl* method = nullptr;
    const Expr* receiver = nullptr;
    const Expr* swap_arg = nullptr;
};

ResolvedThreadMemberCall resolve_std_thread_member_call(const ASTContext& ctx,
                                                        const CallExpr* call);

// Fast pre-check to skip CFG construction when a function never calls
// std::thread::detach() or std::jthread::detach().
class ThreadDetachDetector : public RecursiveASTVisitor<ThreadDetachDetector> {
    const ASTContext& ctx;
    bool found = false;
    llvm::SmallPtrSet<const FieldDecl*, 8> active_default_inits;
    llvm::SmallPtrSet<const VarDecl*, 8> active_default_args;

public:
    explicit ThreadDetachDetector(const ASTContext& ctx) : ctx(ctx) {}

    // Do not cross into nested lambda bodies or local classes; they are scanned as
    // separate FunctionDecls. Capture initializers execute in the enclosing function.
    bool TraverseLambdaExpr(LambdaExpr* le) {
        if (!le) return true;
        for (Expr* init : le->capture_inits()) {
            if (init && !TraverseStmt(init)) return false;
        }
        return true;
    }
    bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
    bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
        if (!die || !die->getExpr()) return true;
        const FieldDecl* fd = die->getField();
        if (fd && !active_default_inits.insert(fd->getCanonicalDecl()).second) return true;
        const bool cont = TraverseStmt(const_cast<Expr*>(die->getExpr()));
        if (fd) active_default_inits.erase(fd->getCanonicalDecl());
        return cont;
    }
    bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* dae) {
        if (!dae || !dae->getExpr()) return true;
        const ParmVarDecl* param = dae->getParam();
        if (param && !active_default_args.insert(param->getCanonicalDecl()).second) return true;
        const bool cont = TraverseStmt(const_cast<Expr*>(dae->getExpr()));
        if (param) active_default_args.erase(param->getCanonicalDecl());
        return cont;
    }

    // Skip unevaluated operands (sizeof, alignof, noexcept, decltype, typeof,
    // requires-expressions, static_assert, and non-polymorphic typeid).
    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
    bool TraverseCXXTypeidExpr(CXXTypeidExpr* te) {
        if (!te || !te->isPotentiallyEvaluated() || te->isTypeOperand()) return true;
        return TraverseStmt(te->getExprOperand());
    }
    bool TraverseRequiresExpr(RequiresExpr*) { return true; }
    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
    bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
    bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
    bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }
    bool TraverseStaticAssertDecl(StaticAssertDecl*) { return true; }

    // Skip discarded `if constexpr` branches and compile-time-only `if consteval` branches.
    bool TraverseIfStmt(IfStmt* s) {
        if (!s) return true;
        if (s->isConsteval()) {
            Stmt* active_branch = s->isNegatedConsteval() ? s->getThen() : s->getElse();
            return active_branch ? TraverseStmt(active_branch) : true;
        }
        if (s->isConstexpr()) {
            if (std::optional<Stmt*> non_discarded = s->getNondiscardedCase(ctx)) {
                if (Stmt* init = s->getInit()) {
                    if (!TraverseStmt(init)) return false;
                }
                if (DeclStmt* cond_var = s->getConditionVariableDeclStmt()) {
                    if (!TraverseStmt(cond_var)) return false;
                }
                if (*non_discarded) {
                    if (!TraverseStmt(*non_discarded)) return false;
                }
                return true;
            }
        }
        return RecursiveASTVisitor<ThreadDetachDetector>::TraverseIfStmt(s);
    }

    bool VisitCallExpr(const CallExpr* call) {
        const ResolvedThreadMemberCall resolved = resolve_std_thread_member_call(ctx, call);
        if (resolved.method && resolved.method->getName() == "detach") {
            found = true;
            return false;
        }
        return true;
    }

    bool has_thread_detach() const { return found; }
};

// Resolve provably constant function targets of a CallExpr (direct callee or
// constant function pointer / reference / member-pointer expressions).
llvm::SmallVector<const FunctionDecl*, 2> resolve_constant_callees(const ASTContext& ctx,
                                                                   const CallExpr* call);

struct ResolvedCallTarget {
    const FunctionDecl* callee = nullptr;
    unsigned arg_offset = 0;
    const Expr* receiver = nullptr;
    bool via_std_invoke = false;
};

llvm::SmallVector<ResolvedCallTarget, 2> resolve_call_targets(const ASTContext& ctx,
                                                              const CallExpr* call);

// Fast pre-check to skip stack-provenance CFG construction when a function has
// no stack-checked thread spawn boundary (SAFECPP_SPAWN_THREAD, pthread_create,
// or a detached std::thread / std::jthread constructor).
class StackEscapeBoundaryDetector : public RecursiveASTVisitor<StackEscapeBoundaryDetector> {
    const ASTContext& ctx;
    const llvm::SmallPtrSetImpl<const CXXConstructExpr*>& detached_ctors;
    bool found = false;
    llvm::SmallPtrSet<const FieldDecl*, 8> active_default_inits;
    llvm::SmallPtrSet<const VarDecl*, 8> active_default_args;

public:
    StackEscapeBoundaryDetector(
        const ASTContext& ctx,
        const llvm::SmallPtrSetImpl<const CXXConstructExpr*>& detached_ctors)
        : ctx(ctx), detached_ctors(detached_ctors) {}

    bool TraverseLambdaExpr(LambdaExpr* le) {
        if (!le) return true;
        for (Expr* init : le->capture_inits()) {
            if (init && !TraverseStmt(init)) return false;
        }
        return true;
    }
    bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
    bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
        if (!die || !die->getExpr()) return true;
        const FieldDecl* fd = die->getField();
        if (fd && !active_default_inits.insert(fd->getCanonicalDecl()).second) return true;
        const bool cont = TraverseStmt(const_cast<Expr*>(die->getExpr()));
        if (fd) active_default_inits.erase(fd->getCanonicalDecl());
        return cont;
    }
    bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* dae) {
        if (!dae || !dae->getExpr()) return true;
        const ParmVarDecl* param = dae->getParam();
        if (param && !active_default_args.insert(param->getCanonicalDecl()).second) return true;
        const bool cont = TraverseStmt(const_cast<Expr*>(dae->getExpr()));
        if (param) active_default_args.erase(param->getCanonicalDecl());
        return cont;
    }

    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
    bool TraverseCXXTypeidExpr(CXXTypeidExpr* te) {
        if (!te || !te->isPotentiallyEvaluated() || te->isTypeOperand()) return true;
        return TraverseStmt(te->getExprOperand());
    }
    bool TraverseRequiresExpr(RequiresExpr*) { return true; }
    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
    bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
    bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
    bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }
    bool TraverseStaticAssertDecl(StaticAssertDecl*) { return true; }

    bool TraverseIfStmt(IfStmt* s) {
        if (!s) return true;
        if (s->isConsteval()) {
            Stmt* active_branch = s->isNegatedConsteval() ? s->getThen() : s->getElse();
            return active_branch ? TraverseStmt(active_branch) : true;
        }
        if (s->isConstexpr()) {
            if (std::optional<Stmt*> non_discarded = s->getNondiscardedCase(ctx)) {
                if (Stmt* init = s->getInit()) {
                    if (!TraverseStmt(init)) return false;
                }
                if (DeclStmt* cond_var = s->getConditionVariableDeclStmt()) {
                    if (!TraverseStmt(cond_var)) return false;
                }
                if (*non_discarded) {
                    if (!TraverseStmt(*non_discarded)) return false;
                }
                return true;
            }
        }
        return RecursiveASTVisitor<StackEscapeBoundaryDetector>::TraverseIfStmt(s);
    }

    bool VisitCXXConstructExpr(const CXXConstructExpr* ctor) {
        if (!ctor) return true;
        const CXXConstructorDecl* cd = ctor->getConstructor();
        if (!cd || cd->isCopyOrMoveConstructor() || ctor->getNumArgs() == 0) return true;
        if (has_any_annotation(cd, kAnnSpawnThread) ||
            (is_std_thread_record(cd->getParent()) && detached_ctors.count(ctor))) {
            found = true;
            return false;
        }
        return true;
    }

    bool VisitCallExpr(const CallExpr* call) {
        if (!call) return true;
        for (const ResolvedCallTarget& target : resolve_call_targets(ctx, call)) {
            const FunctionDecl* fn = target.callee;
            if (!fn) continue;
            if (has_any_annotation(fn, kAnnSpawnThread)) {
                found = true;
                return false;
            }
            if (fn->getIdentifier() && fn->getName() == "pthread_create" &&
                is_global_or_std_context(fn->getDeclContext()) &&
                call->getNumArgs() >= target.arg_offset + 4) {
                found = true;
                return false;
            }
        }
        return true;
    }

    bool has_boundary() const { return found; }
};

bool get_std_array_extent(QualType ty, int64_t& out) {
    if (ty.isNull()) return false;
    ty = ty.getNonReferenceType();
    if (ty->isPointerType()) ty = ty->getPointeeType();
    const auto* ctsd = dyn_cast_or_null<ClassTemplateSpecializationDecl>(ty->getAsCXXRecordDecl());
    if (!ctsd || !is_std_array_record(ctsd)) return false;
    const TemplateArgumentList& args = ctsd->getTemplateArgs();
    if (args.size() < 2 || args[1].getKind() != TemplateArgument::Integral) return false;
    const llvm::APSInt val = args[1].getAsIntegral();
    if (val.isNegative() || !val.isIntN(63)) return false;
    out = static_cast<int64_t>(val.getZExtValue());
    return true;
}

bool extract_constant_index(const ASTContext& ctx, const Expr* e, int64_t& out) {
    if (!e || e->isTypeDependent() || e->isValueDependent()) return false;
    std::optional<llvm::APSInt> val = e->getIntegerConstantExpr(ctx);
    if (!val) return false;
    if (val->isSigned()) {
        if (!val->isSignedIntN(64)) return false;
        out = val->getExtValue();
        return true;
    }
    if (!val->isIntN(63)) return false;
    out = static_cast<int64_t>(val->getZExtValue());
    return true;
}

struct ThreadSlotKey {
    struct PathStep {
        const FieldDecl* field = nullptr;
        int64_t index = 0;
        bool is_wildcard = false;

        static PathStep make_field(const FieldDecl* fd) { return PathStep{fd, 0, false}; }
        static PathStep make_index(int64_t idx) { return PathStep{nullptr, idx, false}; }
        static PathStep make_wildcard() { return PathStep{nullptr, 0, true}; }

        bool operator==(const PathStep& o) const {
            return field == o.field && index == o.index && is_wildcard == o.is_wildcard;
        }
        bool operator!=(const PathStep& o) const { return !(*this == o); }
        bool operator<(const PathStep& o) const {
            if (field != o.field) return field < o.field;
            if (is_wildcard != o.is_wildcard) return is_wildcard < o.is_wildcard;
            return index < o.index;
        }
    };

    const VarDecl* base_var = nullptr;
    bool base_this = false;
    llvm::SmallVector<PathStep, 4> path;  // leaf-first (outermost access at index 0)
    bool has_wildcard = false;

    bool is_valid() const { return base_var != nullptr || base_this; }
    bool is_exact() const { return is_valid() && !has_wildcard; }

    bool unifies_with(const ThreadSlotKey& other) const {
        if (base_var != other.base_var || base_this != other.base_this) return false;
        if (path.size() != other.path.size()) return false;
        for (size_t i = 0; i < path.size(); ++i) {
            const PathStep& a = path[i];
            const PathStep& b = other.path[i];
            if (a.field != nullptr || b.field != nullptr) {
                if (a.field != b.field) return false;
            } else if (!a.is_wildcard && !b.is_wildcard && a.index != b.index) {
                return false;
            }
        }
        return true;
    }

    bool operator==(const ThreadSlotKey& other) const {
        return base_var == other.base_var && base_this == other.base_this &&
               has_wildcard == other.has_wildcard && path == other.path;
    }
    bool operator!=(const ThreadSlotKey& other) const { return !(*this == other); }
    bool operator<(const ThreadSlotKey& other) const {
        if (base_this != other.base_this) return base_this < other.base_this;
        if (base_var != other.base_var) return base_var < other.base_var;
        if (has_wildcard != other.has_wildcard) return has_wildcard < other.has_wildcard;
        return path < other.path;
    }
};

template <typename Fn>
void for_each_thread_subobject_init(const Expr* init,
                                    llvm::SmallVectorImpl<ThreadSlotKey::PathStep>& root_path,
                                    const Fn& callback,
                                    unsigned depth = 0) {
    if (!init || depth > 16 || init->isTypeDependent() || init->isValueDependent()) return;
    const Expr* stripped = strip_wrappers(init);
    if (!stripped) return;
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(stripped)) {
        for_each_thread_subobject_init(die->getExpr(), root_path, callback, depth + 1);
        return;
    }
    const QualType ty = stripped->getType().getNonReferenceType();
    if (is_std_thread_type(ty)) {
        callback(root_path, init);
        return;
    }
    if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(stripped)) {
        for_each_thread_subobject_init(fce->getSubExpr(), root_path, callback, depth + 1);
        return;
    }
    if (const auto* ctor = dyn_cast<CXXConstructExpr>(stripped)) {
        const CXXConstructorDecl* cd = ctor->getConstructor();
        if (cd && cd->isCopyOrMoveConstructor() && ctor->getNumArgs() == 1) {
            for_each_thread_subobject_init(ctor->getArg(0), root_path, callback, depth + 1);
        }
        return;
    }
    llvm::ArrayRef<const Expr*> inits;
    QualType init_ty;
    if (const auto* ile = dyn_cast<InitListExpr>(stripped)) {
        const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
        if (!sem) return;
        inits = sem->inits();
        init_ty = sem->getType().getNonReferenceType();
    } else if (const auto* plie = dyn_cast<CXXParenListInitExpr>(stripped)) {
        inits = plie->getInitExprs();
        init_ty = plie->getType().getNonReferenceType();
    } else {
        return;
    }

    if (init_ty->isArrayType()) {
        for (size_t i = 0; i < inits.size(); ++i) {
            root_path.push_back(ThreadSlotKey::PathStep::make_index(static_cast<int64_t>(i)));
            for_each_thread_subobject_init(inits[i], root_path, callback, depth + 1);
            root_path.pop_back();
        }
        return;
    }
    if (is_std_array_record(init_ty->getAsCXXRecordDecl())) {
        // Unwrap std::array's single internal C-array member (_M_elems / __elems_)
        // without pushing a field step so paths match operator[]/at/front/back/std::get.
        if (inits.size() == 1 && inits[0]) {
            const Expr* s0 = strip_wrappers(inits[0]);
            if (s0 && s0->getType().getNonReferenceType()->isArrayType()) {
                for_each_thread_subobject_init(inits[0], root_path, callback, depth + 1);
                return;
            }
        }
        for (size_t i = 0; i < inits.size(); ++i) {
            root_path.push_back(ThreadSlotKey::PathStep::make_index(static_cast<int64_t>(i)));
            for_each_thread_subobject_init(inits[i], root_path, callback, depth + 1);
            root_path.pop_back();
        }
        return;
    }
    if (const RecordDecl* rd = init_ty->getAsRecordDecl(); rd && !rd->isUnion()) {
        size_t idx = 0;
        if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
            for (unsigned b = 0; b < cxx_rd->getNumBases() && idx < inits.size(); ++b, ++idx) {
                for_each_thread_subobject_init(inits[idx], root_path, callback, depth + 1);
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            if (fd->isUnnamedBitField()) continue;
            if (idx >= inits.size()) break;
            const Expr* elem = inits[idx++];
            if (!fd->getType()->isReferenceType()) {
                root_path.push_back(ThreadSlotKey::PathStep::make_field(fd->getCanonicalDecl()));
                for_each_thread_subobject_init(elem, root_path, callback, depth + 1);
                root_path.pop_back();
            }
        }
    }
}

ThreadSlotKey extract_thread_key_impl(const ASTContext& ctx,
                                      const Expr* expr,
                                      llvm::SmallPtrSetImpl<const VarDecl*>& visited,
                                      unsigned depth) {
    ThreadSlotKey key;
    if (!expr || depth > 16) return key;

    auto unwrap_keep_decay = [&ctx](const Expr* e) -> const Expr* {
        while (e) {
            const Expr* ref_inner = nullptr;
            if (is_std_ref_or_cref_call(e, ref_inner) && ref_inner) {
                e = ref_inner;
                continue;
            }
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
                continue;
            }
            if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                e = bte->getSubExpr();
                continue;
            }
            if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
                continue;
            }
            if (const auto* p = dyn_cast<ParenExpr>(e)) {
                e = p->getSubExpr();
                continue;
            }
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
                if (ice->getCastKind() == CK_ArrayToPointerDecay) break;
                e = ice->getSubExpr();
                continue;
            }
            if (const auto* cc = dyn_cast<CXXConstCastExpr>(e)) {
                e = cc->getSubExpr();
                continue;
            }
            if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
                e = fce->getSubExpr();
                continue;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
                if (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref) {
                    e = uo->getSubExpr();
                    continue;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma ||
                    (bo->getOpcode() == BO_Assign && bo->getType()->isPointerType())) {
                    e = bo->getRHS();
                    continue;
                }
            }
            if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, e);
                assign.call && assign.lhs && is_std_thread_record(assign.lhs_record)) {
                e = assign.lhs;
                continue;
            }
            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(e)) {
                if (op->getOperator() == OO_Star && op->getNumArgs() == 1) {
                    e = op->getArg(0);
                    continue;
                }
            }
            if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
                const CXXMethodDecl* md = mce->getMethodDecl();
                if (md && is_std_record_named(md->getParent(), "reference_wrapper") &&
                    ((md->getIdentifier() && md->getName() == "get") ||
                     isa<CXXConversionDecl>(md))) {
                    e = mce->getImplicitObjectArgument();
                    continue;
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->getIdentifier() &&
                    (fn->getName() == "addressof" || fn->getName() == "move" ||
                     fn->getName() == "forward") &&
                    is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                    e = call->getArg(0);
                    continue;
                }
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
                const CXXConstructorDecl* cd = ctor->getConstructor();
                if (cd && is_std_record_named(cd->getParent(), "reference_wrapper") &&
                    ctor->getNumArgs() >= 1) {
                    e = ctor->getArg(0);
                    continue;
                }
            }
            if (const auto* ile = dyn_cast<InitListExpr>(e)) {
                const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                if (sem && is_tracked_rw_type(sem->getType()) && sem->getNumInits() == 1) {
                    e = sem->getInit(0);
                    continue;
                }
            }
            break;
        }
        return e;
    };

    int64_t ptr_offset = 0;
    bool has_unknown_ptr_offset = false;
    auto push_index_or_wildcard = [&](int64_t idx, bool unknown) {
        if (unknown || has_unknown_ptr_offset) {
            key.path.push_back(ThreadSlotKey::PathStep::make_wildcard());
            key.has_wildcard = true;
        } else {
            key.path.push_back(ThreadSlotKey::PathStep::make_index(idx));
        }
        ptr_offset = 0;
        has_unknown_ptr_offset = false;
    };
    auto flush_ptr_offset = [&]() {
        if (has_unknown_ptr_offset) {
            key.path.push_back(ThreadSlotKey::PathStep::make_wildcard());
            key.has_wildcard = true;
            ptr_offset = 0;
            has_unknown_ptr_offset = false;
        } else if (ptr_offset != 0) {
            key.path.push_back(ThreadSlotKey::PathStep::make_index(ptr_offset));
            ptr_offset = 0;
        }
    };
    auto merge_resolved = [&](ThreadSlotKey resolved) -> bool {
        if (!resolved.is_valid()) return false;
        if (has_unknown_ptr_offset) {
            if (!resolved.path.empty() && resolved.path.front().field == nullptr) {
                resolved.path.front() = ThreadSlotKey::PathStep::make_wildcard();
                resolved.has_wildcard = true;
            } else {
                key.path.push_back(ThreadSlotKey::PathStep::make_wildcard());
                key.has_wildcard = true;
            }
            ptr_offset = 0;
            has_unknown_ptr_offset = false;
        } else if (ptr_offset != 0) {
            if (!resolved.path.empty() && resolved.path.front().field == nullptr) {
                if (!resolved.path.front().is_wildcard) {
                    int64_t sum = 0;
                    if (__builtin_add_overflow(resolved.path.front().index, ptr_offset, &sum)) {
                        return false;
                    }
                    resolved.path.front().index = sum;
                    if (sum == 0 && resolved.path.size() == 1 && resolved.base_var &&
                        resolved.base_var->getType()->isPointerType()) {
                        resolved.path.clear();
                    }
                }
            } else {
                key.path.push_back(ThreadSlotKey::PathStep::make_index(ptr_offset));
            }
            ptr_offset = 0;
        }
        for (const ThreadSlotKey::PathStep& step : resolved.path) {
            key.path.push_back(step);
        }
        key.has_wildcard |= resolved.has_wildcard;
        key.base_var = resolved.base_var;
        key.base_this = resolved.base_this;
        return true;
    };

    while (expr) {
        expr = unwrap_keep_decay(expr);
        if (!expr) return {};

        if (const auto* ice = dyn_cast<ImplicitCastExpr>(expr);
            ice && ice->getCastKind() == CK_ArrayToPointerDecay) {
            push_index_or_wildcard(ptr_offset, /*unknown=*/false);
            expr = ice->getSubExpr();
            continue;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(expr)) {
            int64_t idx = 0;
            const bool is_const = extract_constant_index(ctx, ase->getIdx(), idx);
            const Expr* base = unwrap_keep_decay(ase->getBase());
            if (!base) return {};
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(base);
                ice && ice->getCastKind() == CK_ArrayToPointerDecay) {
                if (is_const && !has_unknown_ptr_offset) {
                    int64_t total = 0;
                    if (__builtin_add_overflow(idx, ptr_offset, &total)) return {};
                    push_index_or_wildcard(total, /*unknown=*/false);
                } else {
                    push_index_or_wildcard(0, /*unknown=*/true);
                }
                expr = ice->getSubExpr();
                continue;
            }
            if (is_const && !has_unknown_ptr_offset) {
                int64_t next_off = 0;
                if (__builtin_add_overflow(ptr_offset, idx, &next_off)) return {};
                ptr_offset = next_off;
            } else {
                has_unknown_ptr_offset = true;
                ptr_offset = 0;
            }
            expr = base;
            continue;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(expr);
            bo && bo->getType()->isPointerType()) {
            if (bo->getOpcode() == BO_Add) {
                const Expr* ptr_side = nullptr;
                const Expr* int_side = nullptr;
                if (bo->getLHS()->getType()->isPointerType() &&
                    bo->getRHS()->getType()->isIntegerType()) {
                    ptr_side = bo->getLHS();
                    int_side = bo->getRHS();
                } else if (bo->getRHS()->getType()->isPointerType() &&
                           bo->getLHS()->getType()->isIntegerType()) {
                    ptr_side = bo->getRHS();
                    int_side = bo->getLHS();
                }
                if (ptr_side && int_side) {
                    int64_t delta = 0;
                    if (!has_unknown_ptr_offset && extract_constant_index(ctx, int_side, delta)) {
                        int64_t next_off = 0;
                        if (__builtin_add_overflow(ptr_offset, delta, &next_off)) return {};
                        ptr_offset = next_off;
                    } else {
                        has_unknown_ptr_offset = true;
                        ptr_offset = 0;
                    }
                    expr = ptr_side;
                    continue;
                }
            } else if (bo->getOpcode() == BO_Sub &&
                       bo->getLHS()->getType()->isPointerType() &&
                       bo->getRHS()->getType()->isIntegerType()) {
                int64_t delta = 0;
                if (!has_unknown_ptr_offset && extract_constant_index(ctx, bo->getRHS(), delta)) {
                    int64_t next_off = 0;
                    if (__builtin_sub_overflow(ptr_offset, delta, &next_off)) return {};
                    ptr_offset = next_off;
                } else {
                    has_unknown_ptr_offset = true;
                    ptr_offset = 0;
                }
                expr = bo->getLHS();
                continue;
            }
        }

        if (const auto* me = dyn_cast<MemberExpr>(expr)) {
            const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
            if (!fd) return {};
            flush_ptr_offset();
            key.path.push_back(ThreadSlotKey::PathStep::make_field(fd->getCanonicalDecl()));
            expr = me->getBase();
            continue;
        }

        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Subscript && op->getNumArgs() == 2) {
            const CXXRecordDecl* rd =
                op->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
            if (is_std_array_record(rd)) {
                int64_t idx = 0;
                if (!has_unknown_ptr_offset && extract_constant_index(ctx, op->getArg(1), idx)) {
                    int64_t total = 0;
                    if (__builtin_add_overflow(idx, ptr_offset, &total)) return {};
                    push_index_or_wildcard(total, /*unknown=*/false);
                } else {
                    push_index_or_wildcard(0, /*unknown=*/true);
                }
                expr = op->getArg(0);
                continue;
            }
        }

        if (const auto* mce = dyn_cast<CXXMemberCallExpr>(expr)) {
            const CXXMethodDecl* md = mce->getMethodDecl();
            if (md && is_std_array_record(md->getParent())) {
                const Expr* obj = mce->getImplicitObjectArgument();
                if ((md->getOverloadedOperator() == OO_Subscript ||
                     (md->getIdentifier() && md->getName() == "at")) &&
                    mce->getNumArgs() == 1) {
                    int64_t idx = 0;
                    if (!has_unknown_ptr_offset &&
                        extract_constant_index(ctx, mce->getArg(0), idx)) {
                        int64_t total = 0;
                        if (__builtin_add_overflow(idx, ptr_offset, &total)) return {};
                        push_index_or_wildcard(total, /*unknown=*/false);
                    } else {
                        push_index_or_wildcard(0, /*unknown=*/true);
                    }
                    expr = obj;
                    continue;
                }
                if (md->getIdentifier() &&
                    (md->getName() == "front" || md->getName() == "data" ||
                     md->getName() == "begin" || md->getName() == "cbegin") &&
                    mce->getNumArgs() == 0) {
                    push_index_or_wildcard(ptr_offset, /*unknown=*/false);
                    expr = obj;
                    continue;
                }
                if (md->getIdentifier() && md->getName() == "back" && mce->getNumArgs() == 0) {
                    int64_t extent = 0;
                    if (!obj || !get_std_array_extent(obj->getType(), extent) || extent <= 0) {
                        return {};
                    }
                    if (!has_unknown_ptr_offset) {
                        int64_t total = 0;
                        if (__builtin_add_overflow(extent - 1, ptr_offset, &total)) return {};
                        push_index_or_wildcard(total, /*unknown=*/false);
                    } else {
                        push_index_or_wildcard(0, /*unknown=*/true);
                    }
                    expr = obj;
                    continue;
                }
                if (md->getIdentifier() &&
                    (md->getName() == "end" || md->getName() == "cend") &&
                    mce->getNumArgs() == 0) {
                    push_index_or_wildcard(0, /*unknown=*/true);
                    expr = obj;
                    continue;
                }
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const FunctionDecl* fn = call->getDirectCallee();
                fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
                call->getNumArgs() == 1) {
                const llvm::StringRef name = fn->getName();
                if (name == "get") {
                    const CXXRecordDecl* rd =
                        call->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
                    if (is_std_array_record(rd)) {
                        const TemplateArgumentList* targs = fn->getTemplateSpecializationArgs();
                        if (!targs || targs->size() < 1 ||
                            (*targs)[0].getKind() != TemplateArgument::Integral) {
                            return {};
                        }
                        const llvm::APSInt val = (*targs)[0].getAsIntegral();
                        int64_t idx = 0;
                        if (val.isSigned()) {
                            if (!val.isSignedIntN(64)) return {};
                            idx = val.getExtValue();
                        } else {
                            if (!val.isIntN(63)) return {};
                            idx = static_cast<int64_t>(val.getZExtValue());
                        }
                        if (!has_unknown_ptr_offset) {
                            int64_t total = 0;
                            if (__builtin_add_overflow(idx, ptr_offset, &total)) return {};
                            push_index_or_wildcard(total, /*unknown=*/false);
                        } else {
                            push_index_or_wildcard(0, /*unknown=*/true);
                        }
                        expr = call->getArg(0);
                        continue;
                    }
                }
                if (name == "data" || name == "begin" || name == "cbegin") {
                    const QualType aty = call->getArg(0)->getType().getNonReferenceType();
                    if (aty->isArrayType() || is_std_array_record(aty->getAsCXXRecordDecl())) {
                        push_index_or_wildcard(ptr_offset, /*unknown=*/false);
                        expr = call->getArg(0);
                        continue;
                    }
                }
            }
        }

        break;
    }

    if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(expr)) {
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
            const VarDecl* canon = vd->getCanonicalDecl();
            if (!isa<ParmVarDecl>(vd)) {
                if (const Expr* init = vd->getAnyInitializer()) {
                    const QualType vty = vd->getType();
                    const bool is_ref_alias = vty->isReferenceType();
                    const bool is_const_ptr_alias =
                        vty->isPointerType() && vty.isConstQualified();
                    const bool is_const_rw_alias =
                        (vd->isConstexpr() || vty.isConstQualified()) &&
                        !vty.isVolatileQualified() && is_tracked_rw_type(vty);
                    const bool is_implicit_range_iter =
                        vd->isImplicit() && !is_ref_alias && !is_const_ptr_alias;
                    if ((is_ref_alias || is_const_ptr_alias || is_const_rw_alias ||
                         is_implicit_range_iter) &&
                        visited.insert(canon).second) {
                        if (is_implicit_range_iter) {
                            has_unknown_ptr_offset = true;
                            ptr_offset = 0;
                        }
                        ThreadSlotKey resolved =
                            extract_thread_key_impl(ctx, init, visited, depth + 1);
                        visited.erase(canon);
                        if (resolved.is_valid()) {
                            if (merge_resolved(std::move(resolved))) return key;
                            return {};
                        }
                    }
                }
            }
            flush_ptr_offset();
            key.base_var = canon;
            return key;
        }
        return {};
    }
    if (isa_and_nonnull<CXXThisExpr>(expr)) {
        flush_ptr_offset();
        key.base_this = true;
        return key;
    }
    return {};
}

ThreadSlotKey extract_thread_key(const ASTContext& ctx, const Expr* expr) {
    llvm::SmallPtrSet<const VarDecl*, 8> visited;
    return extract_thread_key_impl(ctx, expr, visited, /*depth=*/0);
}

// Fallback collector used only if CFG construction fails or exceeds the block cap.
class DetachedThreadFallbackCollector : public RecursiveASTVisitor<DetachedThreadFallbackCollector> {
    const ASTContext& ctx;
    std::set<ThreadSlotKey> detached_keys;
    llvm::SmallPtrSetImpl<const CXXConstructExpr*>& detached_ctors;
    std::map<ThreadSlotKey, llvm::SmallVector<const CXXConstructExpr*, 2>> var_ctors;
    llvm::SmallPtrSet<const FieldDecl*, 8> active_default_inits;
    llvm::SmallPtrSet<const VarDecl*, 8> active_default_args;

    static const CXXConstructExpr* find_thread_ctor(const Expr* e) {
        while (e) {
            e = strip_wrappers(e);
            if (!e) return nullptr;
            if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
                e = fce->getSubExpr();
                continue;
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
                const CXXConstructorDecl* cd = ctor->getConstructor();
                if (!cd || !is_std_thread_record(cd->getParent())) return nullptr;
                if (cd->isCopyOrMoveConstructor() && ctor->getNumArgs() == 1) {
                    e = ctor->getArg(0);
                    continue;
                }
                return ctor->getNumArgs() > 0 ? ctor : nullptr;
            }
            break;
        }
        return nullptr;
    }

public:
    DetachedThreadFallbackCollector(
        const ASTContext& ctx,
        llvm::SmallPtrSetImpl<const CXXConstructExpr*>& detached_ctors)
        : ctx(ctx), detached_ctors(detached_ctors) {}

    bool TraverseLambdaExpr(LambdaExpr* le) {
        if (!le) return true;
        for (Expr* init : le->capture_inits()) {
            if (init && !TraverseStmt(init)) return false;
        }
        return true;
    }
    bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
    bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
        if (!die || !die->getExpr()) return true;
        const FieldDecl* fd = die->getField();
        if (fd && !active_default_inits.insert(fd->getCanonicalDecl()).second) return true;
        const bool cont = TraverseStmt(const_cast<Expr*>(die->getExpr()));
        if (fd) active_default_inits.erase(fd->getCanonicalDecl());
        return cont;
    }
    bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* dae) {
        if (!dae || !dae->getExpr()) return true;
        const ParmVarDecl* param = dae->getParam();
        if (param && !active_default_args.insert(param->getCanonicalDecl()).second) return true;
        const bool cont = TraverseStmt(const_cast<Expr*>(dae->getExpr()));
        if (param) active_default_args.erase(param->getCanonicalDecl());
        return cont;
    }

    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
    bool TraverseCXXTypeidExpr(CXXTypeidExpr* te) {
        if (!te || !te->isPotentiallyEvaluated() || te->isTypeOperand()) return true;
        return TraverseStmt(te->getExprOperand());
    }
    bool TraverseRequiresExpr(RequiresExpr*) { return true; }
    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
    bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
    bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
    bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }
    bool TraverseStaticAssertDecl(StaticAssertDecl*) { return true; }

    // Skip discarded `if constexpr` branches and compile-time-only `if consteval` branches.
    bool TraverseIfStmt(IfStmt* s) {
        if (!s) return true;
        if (s->isConsteval()) {
            Stmt* active_branch = s->isNegatedConsteval() ? s->getThen() : s->getElse();
            return active_branch ? TraverseStmt(active_branch) : true;
        }
        if (s->isConstexpr()) {
            if (std::optional<Stmt*> non_discarded = s->getNondiscardedCase(ctx)) {
                if (Stmt* init = s->getInit()) {
                    if (!TraverseStmt(init)) return false;
                }
                if (DeclStmt* cond_var = s->getConditionVariableDeclStmt()) {
                    if (!TraverseStmt(cond_var)) return false;
                }
                if (*non_discarded) {
                    if (!TraverseStmt(*non_discarded)) return false;
                }
                return true;
            }
        }
        return RecursiveASTVisitor<DetachedThreadFallbackCollector>::TraverseIfStmt(s);
    }

    void record_member_init(const FieldDecl* fd, const Expr* init) {
        if (!fd || !init || fd->getType()->isReferenceType()) return;
        llvm::SmallVector<ThreadSlotKey::PathStep, 4> root_path;
        root_path.push_back(ThreadSlotKey::PathStep::make_field(fd->getCanonicalDecl()));
        for_each_thread_subobject_init(
            init, root_path,
            [&](const llvm::SmallVectorImpl<ThreadSlotKey::PathStep>& rpath,
                const Expr* elem_init) {
                if (const CXXConstructExpr* ctor = find_thread_ctor(elem_init)) {
                    ThreadSlotKey fkey;
                    fkey.base_this = true;
                    fkey.path.assign(rpath.rbegin(), rpath.rend());
                    var_ctors[fkey].push_back(ctor);
                }
            });
    }

    bool VisitVarDecl(const VarDecl* vd) {
        if (!vd || !vd->hasInit() || vd->getType()->isReferenceType()) return true;
        if (is_std_thread_type(vd->getType())) {
            if (const CXXConstructExpr* ctor = find_thread_ctor(vd->getInit())) {
                ThreadSlotKey key;
                key.base_var = vd->getCanonicalDecl();
                var_ctors[key].push_back(ctor);
            }
            return true;
        }
        llvm::SmallVector<ThreadSlotKey::PathStep, 4> root_path;
        for_each_thread_subobject_init(
            vd->getInit(), root_path,
            [&](const llvm::SmallVectorImpl<ThreadSlotKey::PathStep>& rpath,
                const Expr* elem_init) {
                if (const CXXConstructExpr* ctor = find_thread_ctor(elem_init)) {
                    ThreadSlotKey fkey;
                    fkey.base_var = vd->getCanonicalDecl();
                    fkey.path.assign(rpath.rbegin(), rpath.rend());
                    var_ctors[fkey].push_back(ctor);
                }
            });
        return true;
    }

    void mark_detached_receiver(const Expr* e,
                                llvm::SmallPtrSetImpl<const VarDecl*>& visited,
                                unsigned depth = 0) {
        if (!e || depth > 16) return;
        const Expr* orig_e = e;
        const Expr* ref_inner = nullptr;
        if (is_std_ref_or_cref_call(e, ref_inner) && ref_inner) {
            mark_detached_receiver(ref_inner, visited, depth + 1);
            return;
        }
        e = strip_wrappers(e);
        if (!e) return;
        if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
            mark_detached_receiver(fce->getSubExpr(), visited, depth + 1);
            return;
        }
        if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
            mark_detached_receiver(co->getTrueExpr(), visited, depth + 1);
            mark_detached_receiver(co->getFalseExpr(), visited, depth + 1);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e); bo && bo->getOpcode() == BO_Comma) {
            mark_detached_receiver(bo->getRHS(), visited, depth + 1);
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const FunctionDecl* fn = call->getDirectCallee();
                fn && fn->getIdentifier() &&
                is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1 &&
                (fn->getName() == "move" || fn->getName() == "forward" ||
                 fn->getName() == "addressof")) {
                mark_detached_receiver(call->getArg(0), visited, depth + 1);
                return;
            }
            if (const auto* mce = dyn_cast<CXXMemberCallExpr>(call)) {
                const CXXMethodDecl* md = mce->getMethodDecl();
                if (md && is_std_record_named(md->getParent(), "reference_wrapper") &&
                    ((md->getIdentifier() && md->getName() == "get") ||
                     isa<CXXConversionDecl>(md))) {
                    mark_detached_receiver(mce->getImplicitObjectArgument(), visited, depth + 1);
                    return;
                }
            }
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (cd && is_std_record_named(cd->getParent(), "reference_wrapper") &&
                ctor->getNumArgs() >= 1) {
                mark_detached_receiver(ctor->getArg(0), visited, depth + 1);
                return;
            }
        }
        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (sem && is_tracked_rw_type(sem->getType()) && sem->getNumInits() == 1) {
                mark_detached_receiver(sem->getInit(0), visited, depth + 1);
                return;
            }
        }
        if (ThreadSlotKey key = extract_thread_key(ctx, orig_e); key.is_valid()) {
            detached_keys.insert(std::move(key));
            return;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e);
            uo && (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref)) {
            mark_detached_receiver(uo->getSubExpr(), visited, depth + 1);
            return;
        }
        if (const CXXConstructExpr* ctor = find_thread_ctor(e)) {
            detached_ctors.insert(ctor);
        }
    }

    bool VisitCallExpr(const CallExpr* call) {
        if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, call);
            assign.call && is_std_thread_record(assign.lhs_record)) {
            ThreadSlotKey lhs_key = extract_thread_key(ctx, assign.lhs);
            if (lhs_key.is_valid()) {
                if (const CXXConstructExpr* ctor = find_thread_ctor(assign.rhs)) {
                    var_ctors[lhs_key].push_back(ctor);
                }
            }
            return true;
        }
        const ResolvedThreadMemberCall resolved = resolve_std_thread_member_call(ctx, call);
        if (!resolved.method || resolved.method->getName() != "detach" || !resolved.receiver) {
            return true;
        }
        llvm::SmallPtrSet<const VarDecl*, 8> visited;
        mark_detached_receiver(resolved.receiver, visited);
        return true;
    }

    void finalize() {
        for (const ThreadSlotKey& dk : detached_keys) {
            for (const auto& [k, ctors] : var_ctors) {
                if (dk.unifies_with(k)) {
                    for (const CXXConstructExpr* ctor : ctors) {
                        detached_ctors.insert(ctor);
                    }
                }
            }
        }
    }
};

// ---------------------------------------------------------------------------
// Check (b): std::atomic memory_order analysis helpers
// ---------------------------------------------------------------------------

enum class MemOrder : int {
    Relaxed = 0,
    Consume = 1,
    Acquire = 2,
    Release = 3,
    AcqRel = 4,
    SeqCst = 5,
};

std::optional<MemOrder> mem_order_from_name(llvm::StringRef name) {
    if (name == "relaxed" || name == "memory_order_relaxed") return MemOrder::Relaxed;
    if (name == "consume" || name == "memory_order_consume") return MemOrder::Consume;
    if (name == "acquire" || name == "memory_order_acquire") return MemOrder::Acquire;
    if (name == "release" || name == "memory_order_release") return MemOrder::Release;
    if (name == "acq_rel" || name == "memory_order_acq_rel") return MemOrder::AcqRel;
    if (name == "seq_cst" || name == "memory_order_seq_cst") return MemOrder::SeqCst;
    return std::nullopt;
}

std::optional<MemOrder> extract_memory_order(const ASTContext& ctx,
                                             const Expr* expr,
                                             unsigned depth = 0) {
    if (!expr || depth > 8) return std::nullopt;
    if (isa<CXXDefaultArgExpr>(expr)) return std::nullopt;
    if (expr->isTypeDependent() || expr->isValueDependent()) return std::nullopt;

    const Expr* e = expr;
    while (e) {
        if (const auto* p = dyn_cast<ParenExpr>(e)) {
            e = p->getSubExpr();
        } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
            e = ice->getSubExpr();
        } else if (const auto* ce = dyn_cast<ConstantExpr>(e)) {
            e = ce->getSubExpr();
        } else if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
            e = ewc->getSubExpr();
        } else {
            break;
        }
    }
    if (!e) return std::nullopt;

    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        const ValueDecl* vd = dre->getDecl();
        if (const auto* ecd = dyn_cast<EnumConstantDecl>(vd)) {
            if (auto mo = mem_order_from_name(ecd->getName())) return mo;
        }
        if (const auto* var = dyn_cast<VarDecl>(vd)) {
            if (var->isConstexpr() || var->getType().isConstQualified()) {
                if (const Expr* init = var->getAnyInitializer()) {
                    if (auto mo = extract_memory_order(ctx, init, depth + 1)) return mo;
                }
            }
        }
    }

    Expr::EvalResult eval;
    if (e->EvaluateAsRValue(eval, ctx) && !eval.HasSideEffects && eval.Val.isInt()) {
        const llvm::APSInt val = eval.Val.getInt();
        // Match against EnumConstantDecls of the expression's enum type first.
        QualType ty = e->getType().getCanonicalType();
        if (const auto* et = ty->getAs<EnumType>()) {
            if (const EnumDecl* ed = et->getDecl()) {
                for (const EnumConstantDecl* ecd : ed->enumerators()) {
                    if (llvm::APSInt::isSameValue(ecd->getInitVal(), val)) {
                        if (auto mo = mem_order_from_name(ecd->getName())) return mo;
                    }
                }
            }
        }
        const int64_t raw = val.getExtValue();
        if (raw >= 0 && raw <= 5) {
            return static_cast<MemOrder>(raw);
        }
    }
    return std::nullopt;
}

bool is_invalid_cmpxchg_failure_order(MemOrder success,
                                      MemOrder failure,
                                      bool is_cpp17_or_later) {
    if (failure == MemOrder::Release || failure == MemOrder::AcqRel) return true;
    // C++17 (P0418R2) allows compare_exchange failure order to be stronger than
    // success order (e.g. relaxed success with acquire failure).
    if (is_cpp17_or_later) return false;
    // Pre-C++17: failure must be no stronger than success in the C++ memory
    // order partial order (failure <= success):
    //   relaxed < consume < acquire < acq_rel < seq_cst
    //   relaxed < release < acq_rel < seq_cst
    // In particular, release has no consume/acquire semantics, so when success
    // is release only relaxed is valid as the failure order.
    switch (failure) {
        case MemOrder::Relaxed:
            return false;
        case MemOrder::Consume:
            return success == MemOrder::Relaxed || success == MemOrder::Release;
        case MemOrder::Acquire:
            return success == MemOrder::Relaxed || success == MemOrder::Consume ||
                   success == MemOrder::Release;
        case MemOrder::SeqCst:
            return success != MemOrder::SeqCst;
        case MemOrder::Release:
        case MemOrder::AcqRel:
            return true;
    }
    return false;
}

// ---------------------------------------------------------------------------
// Check (c): Signal handler async-signal-safety helpers
// ---------------------------------------------------------------------------

bool is_non_async_signal_safe_fn(llvm::StringRef name) {
    name.consume_front("__gthrw_");
    return name == "malloc" || name == "calloc" || name == "realloc" || name == "free" ||
           name == "__builtin_operator_new" || name == "__builtin_operator_delete" ||
           name == "printf" || name == "fprintf" || name == "sprintf" || name == "snprintf" ||
           name == "vprintf" || name == "vfprintf" || name == "puts" || name == "fputs" ||
           name == "fwrite" || name == "fread" || name == "fopen" || name == "fclose" ||
           name == "fflush" || name == "syslog" || name == "exit" ||
           name == "pthread_mutex_lock" || name == "pthread_mutex_trylock" ||
           name == "pthread_mutex_timedlock" || name == "pthread_mutex_clocklock" ||
           name == "pthread_mutex_unlock" || name == "pthread_mutex_init" ||
           name == "pthread_mutex_destroy" || name == "pthread_mutex_consistent" ||
           name == "pthread_rwlock_rdlock" || name == "pthread_rwlock_tryrdlock" ||
           name == "pthread_rwlock_timedrdlock" || name == "pthread_rwlock_clockrdlock" ||
           name == "pthread_rwlock_wrlock" || name == "pthread_rwlock_trywrlock" ||
           name == "pthread_rwlock_timedwrlock" || name == "pthread_rwlock_clockwrlock" ||
           name == "pthread_rwlock_unlock" || name == "pthread_rwlock_init" ||
           name == "pthread_rwlock_destroy" || name == "pthread_cond_wait" ||
           name == "pthread_cond_timedwait" || name == "pthread_cond_clockwait" ||
           name == "pthread_cond_signal" || name == "pthread_cond_broadcast" ||
           name == "pthread_cond_init" || name == "pthread_cond_destroy" ||
           name == "pthread_spin_lock" || name == "pthread_spin_trylock" ||
           name == "pthread_spin_unlock" || name == "pthread_spin_init" ||
           name == "pthread_spin_destroy" || name == "pthread_barrier_wait" ||
           name == "pthread_barrier_init" || name == "pthread_barrier_destroy" ||
           name == "pthread_once" || name == "localtime" || name == "gmtime" ||
           name == "strsignal" || name == "strerror";
}

bool is_allocation_or_deallocation_operator(const FunctionDecl* fn) {
    if (!fn) return false;
    const OverloadedOperatorKind op = fn->getOverloadedOperator();
    return op == OO_New || op == OO_Array_New || op == OO_Delete || op == OO_Array_Delete;
}

bool is_reserved_placement_operator(const FunctionDecl* fn) {
    if (!is_allocation_or_deallocation_operator(fn)) return false;
    if (fn->isFunctionTemplateSpecialization() || fn->getDescribedFunctionTemplate()) {
        return false;
    }
    return fn->isReservedGlobalPlacementOperator();
}

void extract_handler_functions_impl(
    const ASTContext& ctx,
    const Expr* e,
    llvm::SmallVectorImpl<const FunctionDecl*>& out,
    llvm::SmallPtrSetImpl<const VarDecl*>& visited,
    unsigned depth) {
    if (!e || depth > 16) return;

    auto add_fn = [&out](const FunctionDecl* fn) {
        if (!fn) return;
        if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
            if (const CXXRecordDecl* rd = md->getParent(); rd && rd->isLambda()) {
                if (const CXXMethodDecl* call_op = rd->getLambdaCallOperator()) {
                    fn = call_op;
                }
            }
        }
        const FunctionDecl* target =
            fn->getDefinition() ? fn->getDefinition() : fn->getCanonicalDecl();
        if (std::find(out.begin(), out.end(), target) == out.end()) {
            out.push_back(target);
        }
    };

    while (e) {
        e = strip_wrappers(e);
        if (!e) return;
        if (const auto* ce = dyn_cast<ConstantExpr>(e)) {
            e = ce->getSubExpr();
            continue;
        }
        if (const auto* snttp = dyn_cast<SubstNonTypeTemplateParmExpr>(e)) {
            e = snttp->getReplacement();
            continue;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref ||
                uo->getOpcode() == UO_Plus) {
                e = uo->getSubExpr();
                continue;
            }
        }
        if (const auto* ece = dyn_cast<ExplicitCastExpr>(e)) {
            e = ece->getSubExpr();
            continue;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma || bo->getOpcode() == BO_PtrMemD ||
                bo->getOpcode() == BO_PtrMemI) {
                e = bo->getRHS();
                continue;
            }
        }
        if (const auto* ile = dyn_cast<InitListExpr>(e); ile && ile->getNumInits() == 1) {
            e = ile->getInit(0);
            continue;
        }
        break;
    }
    if (!e) return;

    if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
        const Expr* cond = co->getCond();
        bool cond_val = false;
        if (cond && !cond->isTypeDependent() && !cond->isValueDependent() &&
            !cond->HasSideEffects(ctx) && cond->EvaluateAsBooleanCondition(cond_val, ctx)) {
            extract_handler_functions_impl(ctx, cond_val ? co->getTrueExpr() : co->getFalseExpr(),
                                           out, visited, depth + 1);
            return;
        }
        extract_handler_functions_impl(ctx, co->getTrueExpr(), out, visited, depth + 1);
        extract_handler_functions_impl(ctx, co->getFalseExpr(), out, visited, depth + 1);
        return;
    }
    if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
        extract_handler_functions_impl(ctx, bco->getCommon(), out, visited, depth + 1);
        extract_handler_functions_impl(ctx, bco->getFalseExpr(), out, visited, depth + 1);
        return;
    }

    auto follow_const_var = [&](const VarDecl* vd) -> bool {
        if (!vd || isa<ParmVarDecl>(vd)) return false;
        const QualType vty = vd->getType();
        if (vty.isVolatileQualified()) return false;
        const bool is_const_var = vd->isConstexpr() || vty.isConstQualified();
        const bool is_const_or_fn_ref =
            vty->isReferenceType() && !vty.getNonReferenceType().isVolatileQualified() &&
            (vty.getNonReferenceType().isConstQualified() ||
             vty.getNonReferenceType()->isFunctionType());
        if (!is_const_var && !is_const_or_fn_ref) return false;
        const Expr* init = vd->getAnyInitializer();
        if (!init) return false;
        const VarDecl* canon = vd->getCanonicalDecl();
        if (!visited.insert(canon).second) return true;
        extract_handler_functions_impl(ctx, init, out, visited, depth + 1);
        visited.erase(canon);
        return true;
    };

    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        if (const auto* fn = dyn_cast<FunctionDecl>(dre->getDecl())) {
            add_fn(fn);
            return;
        }
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
            if (follow_const_var(vd)) return;
        }
    } else if (const auto* me = dyn_cast<MemberExpr>(e)) {
        if (const auto* vd = dyn_cast<VarDecl>(me->getMemberDecl())) {
            if (follow_const_var(vd)) return;
        }
    } else if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
        // Non-capturing lambda implicitly or explicitly converted to function pointer.
        if (const auto* conv = dyn_cast_or_null<CXXConversionDecl>(mce->getMethodDecl())) {
            if (const CXXRecordDecl* rd = conv->getParent(); rd && rd->isLambda()) {
                add_fn(rd->getLambdaCallOperator());
                return;
            }
        }
    } else if (const auto* le = dyn_cast<LambdaExpr>(e)) {
        add_fn(le->getCallOperator());
        return;
    }

    // Fallback: evaluate constant expressions (e.g. constexpr helpers or tables)
    // that resolve to a function pointer or member function pointer.
    if (!e->isTypeDependent() && !e->isValueDependent()) {
        Expr::EvalResult eval;
        if (e->EvaluateAsRValue(eval, ctx) && !eval.HasSideEffects) {
            if (eval.Val.isLValue() && eval.Val.getLValueOffset().isZero()) {
                if (const auto* base = eval.Val.getLValueBase().dyn_cast<const ValueDecl*>()) {
                    if (const auto* fn = dyn_cast<FunctionDecl>(base)) {
                        add_fn(fn);
                    }
                }
            } else if (eval.Val.isMemberPointer()) {
                if (const auto* fn = dyn_cast_or_null<FunctionDecl>(
                        eval.Val.getMemberPointerDecl())) {
                    add_fn(fn);
                }
            }
        }
    }
}

llvm::SmallVector<const FunctionDecl*, 2> extract_handler_functions(const ASTContext& ctx,
                                                                    const Expr* e) {
    llvm::SmallVector<const FunctionDecl*, 2> out;
    llvm::SmallPtrSet<const VarDecl*, 8> visited;
    extract_handler_functions_impl(ctx, e, out, visited, /*depth=*/0);
    return out;
}

llvm::SmallVector<const FunctionDecl*, 2> resolve_constant_callees(const ASTContext& ctx,
                                                                   const CallExpr* call) {
    llvm::SmallVector<const FunctionDecl*, 2> out;
    if (!call) return out;
    if (const FunctionDecl* direct = call->getDirectCallee()) {
        out.push_back(direct);
        return out;
    }
    return extract_handler_functions(ctx, call->getCallee());
}

bool is_within_std_namespace(const DeclContext* dc) {
    while (dc) {
        if (const auto* ns = dyn_cast<NamespaceDecl>(dc)) {
            if (ns->isStdNamespace()) return true;
        }
        dc = dc->getParent();
    }
    return false;
}

const CXXRecordDecl* get_receiver_record(const Expr* recv) {
    if (!recv) return nullptr;
    const Expr* ref_inner = nullptr;
    if (is_std_ref_or_cref_call(recv, ref_inner) && ref_inner) {
        recv = ref_inner;
    }
    const Expr* obj = strip_wrappers(recv);
    if (!obj) return nullptr;
    QualType ty = obj->getType().getNonReferenceType();
    if (auto wrapped = get_std_template_first_type_arg(ty, "reference_wrapper")) {
        ty = *wrapped;
    }
    if (ty->isPointerType()) {
        ty = ty->getPointeeType();
    }
    return ty->getAsCXXRecordDecl();
}

// Resolve the exact `operator()` CXXMethodDecl invoked on `callable_rd` (e.g.,
// a generic lambda specialization or functor overload) by a `std::invoke` /
// `std::invoke_r` call expression.
const CXXMethodDecl* resolve_invoked_record_call_op(
    const ASTContext& ctx,
    const CallExpr* invoke_call,
    const CXXRecordDecl* callable_rd) {
    if (!callable_rd) return nullptr;
    if (callable_rd->isLambda() && !callable_rd->isGenericLambda()) {
        const CXXMethodDecl* md = callable_rd->getLambdaCallOperator();
        if (!md || md->isDependentContext()) return nullptr;
        if (const FunctionDecl* def = md->getDefinition()) {
            return cast<CXXMethodDecl>(def);
        }
        return cast<CXXMethodDecl>(md->getCanonicalDecl());
    }
    if (!invoke_call) return nullptr;
    const FunctionDecl* invoke_callee = invoke_call->getDirectCallee();
    if (!invoke_callee) return nullptr;

    const CXXRecordDecl* target_rd = callable_rd->getCanonicalDecl();

    struct InvokeOpFinder : public RecursiveASTVisitor<InvokeOpFinder> {
        const ASTContext& ctx;
        const CXXRecordDecl* target_rd;
        llvm::SmallPtrSet<const FunctionDecl*, 16> visited;
        const CXXMethodDecl* found = nullptr;
        bool ambiguous = false;
        unsigned depth = 0;

        InvokeOpFinder(const ASTContext& ctx, const CXXRecordDecl* target_rd)
            : ctx(ctx), target_rd(target_rd) {}

        bool TraverseLambdaExpr(LambdaExpr*) { return true; }
        bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseCXXTypeidExpr(CXXTypeidExpr* te) {
            if (!te || !te->isPotentiallyEvaluated() || te->isTypeOperand()) return true;
            return TraverseStmt(te->getExprOperand());
        }
        bool TraverseRequiresExpr(RequiresExpr*) { return true; }
        bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
        bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
        bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
        bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }
        bool TraverseStaticAssertDecl(StaticAssertDecl*) { return true; }

        bool TraverseIfStmt(IfStmt* s) {
            if (!s) return true;
            if (s->isConsteval()) {
                Stmt* active = s->isNegatedConsteval() ? s->getThen() : s->getElse();
                return active ? TraverseStmt(active) : true;
            }
            if (s->isConstexpr()) {
                if (std::optional<Stmt*> active = s->getNondiscardedCase(ctx)) {
                    if (Stmt* init = s->getInit()) {
                        if (!TraverseStmt(init)) return false;
                    }
                    if (DeclStmt* cond_var = s->getConditionVariableDeclStmt()) {
                        if (!TraverseStmt(cond_var)) return false;
                    }
                    return *active ? TraverseStmt(*active) : true;
                }
            }
            return RecursiveASTVisitor<InvokeOpFinder>::TraverseIfStmt(s);
        }

        bool matches_target_record(const CXXRecordDecl* parent) const {
            if (!parent) return false;
            const CXXRecordDecl* canon_parent = parent->getCanonicalDecl();
            if (canon_parent == target_rd) return true;
            if (const CXXRecordDecl* def = target_rd->getDefinition()) {
                if (const CXXRecordDecl* parent_def = parent->getDefinition()) {
                    return def->isDerivedFrom(parent_def);
                }
            }
            return false;
        }

        bool VisitCallExpr(const CallExpr* sub_call) {
            if (!sub_call || ambiguous) return !ambiguous;
            const FunctionDecl* fn = sub_call->getDirectCallee();
            if (!fn || fn->isDependentContext()) return true;
            if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
                if (md->getOverloadedOperator() == OO_Call &&
                    matches_target_record(md->getParent())) {
                    const CXXMethodDecl* resolved =
                        md->getDefinition() ? cast<CXXMethodDecl>(md->getDefinition())
                                            : cast<CXXMethodDecl>(md->getCanonicalDecl());
                    if (!found) {
                        found = resolved;
                    } else if (found->getCanonicalDecl() != resolved->getCanonicalDecl()) {
                        ambiguous = true;
                        return false;
                    }
                    return true;
                }
            }
            if (depth < 16 && is_within_std_namespace(fn->getDeclContext())) {
                const FunctionDecl* def = fn->getDefinition();
                if (def && def->hasBody() && !def->isDependentContext() &&
                    visited.insert(def->getCanonicalDecl()).second) {
                    ++depth;
                    const bool cont = TraverseStmt(def->getBody());
                    --depth;
                    return cont && !ambiguous;
                }
            }
            return true;
        }
    };

    if (const FunctionDecl* def = invoke_callee->getDefinition();
        def && def->hasBody() && !def->isDependentContext()) {
        InvokeOpFinder finder(ctx, target_rd);
        finder.visited.insert(def->getCanonicalDecl());
        finder.TraverseStmt(def->getBody());
        if (finder.ambiguous) return nullptr;
        if (finder.found) return finder.found;
    }

    // Fallback when std::invoke lacks a body: match instantiated generic
    // lambda call-operator specializations by forwarded argument count/types.
    if (callable_rd->isLambda() && callable_rd->isGenericLambda() &&
        invoke_call->getNumArgs() >= 1) {
        if (const FunctionTemplateDecl* ftd = callable_rd->getDependentLambdaCallOperator()) {
            const unsigned n_fwd = invoke_call->getNumArgs() - 1;
            llvm::SmallVector<const CXXMethodDecl*, 2> exact_matches;
            llvm::SmallVector<const CXXMethodDecl*, 2> compat_matches;
            for (const FunctionDecl* spec : ftd->specializations()) {
                const auto* md = dyn_cast_or_null<CXXMethodDecl>(spec);
                if (!md || md->isDependentContext()) continue;
                const FunctionDecl* sdef = md->getDefinition();
                if (!sdef || !sdef->hasBody()) continue;
                if (n_fwd < md->getMinRequiredArguments()) continue;
                if (!md->isVariadic() && n_fwd > md->getNumParams()) continue;
                const CXXMethodDecl* resolved = cast<CXXMethodDecl>(sdef);
                compat_matches.push_back(resolved);
                bool exact = true;
                for (unsigned i = 0; i < n_fwd && i < md->getNumParams(); ++i) {
                    const QualType pty = md->getParamDecl(i)
                                             ->getType()
                                             .getNonReferenceType()
                                             .getCanonicalType()
                                             .getUnqualifiedType();
                    const QualType aty = invoke_call->getArg(i + 1)
                                             ->getType()
                                             .getNonReferenceType()
                                             .getCanonicalType()
                                             .getUnqualifiedType();
                    if (pty != aty) {
                        exact = false;
                        break;
                    }
                }
                if (exact) {
                    exact_matches.push_back(resolved);
                }
            }
            if (exact_matches.size() == 1) return exact_matches[0];
            if (exact_matches.empty() && compat_matches.size() == 1) return compat_matches[0];
        }
    }
    return nullptr;
}

llvm::SmallVector<ResolvedCallTarget, 2> resolve_call_targets(const ASTContext& ctx,
                                                              const CallExpr* call) {
    llvm::SmallVector<ResolvedCallTarget, 2> out;
    if (!call) return out;

    const FunctionDecl* direct = call->getDirectCallee();
    const bool is_std_invoke =
        direct && direct->getIdentifier() &&
        (direct->getName() == "invoke" || direct->getName() == "invoke_r") &&
        is_in_std_namespace(direct->getDeclContext()) && call->getNumArgs() >= 1;
    if (!is_std_invoke) {
        for (const FunctionDecl* fn : resolve_constant_callees(ctx, call)) {
            if (!fn) continue;
            const unsigned arg_offset = call_expr_param_arg_offset(call, fn);
            const Expr* receiver = nullptr;
            if (const auto* mce = dyn_cast<CXXMemberCallExpr>(call)) {
                receiver = mce->getImplicitObjectArgument();
            } else if (isa<CXXOperatorCallExpr>(call) && arg_offset == 1 &&
                       call->getNumArgs() > 0) {
                receiver = call->getArg(0);
            }
            out.push_back(ResolvedCallTarget{fn, arg_offset, receiver});
        }
        return out;
    }

    const Expr* fn_arg = call->getArg(0);
    llvm::SmallPtrSet<const VarDecl*, 4> unwrapped_rws;
    for (unsigned step = 0; step < 16 && fn_arg; ++step) {
        const Expr* ref_inner = nullptr;
        if (is_std_ref_or_cref_call(fn_arg, ref_inner) && ref_inner) {
            fn_arg = ref_inner;
            continue;
        }
        const Expr* stripped = strip_wrappers(fn_arg);
        if (!stripped) break;
        if (const auto* c = dyn_cast<CallExpr>(stripped)) {
            if (const FunctionDecl* cfn = c->getDirectCallee();
                cfn && cfn->getIdentifier() && is_in_std_namespace(cfn->getDeclContext()) &&
                c->getNumArgs() == 1 &&
                (cfn->getName() == "move" || cfn->getName() == "forward")) {
                fn_arg = c->getArg(0);
                continue;
            }
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(stripped)) {
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
                vd && !isa<ParmVarDecl>(vd) && !vd->getType().isVolatileQualified()) {
                const QualType vty = vd->getType();
                const bool is_const_rw =
                    (vd->isConstexpr() || vty.isConstQualified() ||
                     (vty->isReferenceType() &&
                      !vty.getNonReferenceType().isVolatileQualified() &&
                      vty.getNonReferenceType().isConstQualified())) &&
                    get_std_template_first_type_arg(vty.getNonReferenceType(), "reference_wrapper")
                        .has_value();
                if (is_const_rw && vd->getAnyInitializer() &&
                    unwrapped_rws.insert(vd->getCanonicalDecl()).second) {
                    fn_arg = vd->getAnyInitializer();
                    continue;
                }
            }
        }
        break;
    }
    if (!fn_arg) return out;

    const Expr* stripped_fn = strip_wrappers(fn_arg);
    const bool is_pmf =
        stripped_fn && stripped_fn->getType().getNonReferenceType()->isMemberFunctionPointerType();

    const auto handlers = extract_handler_functions(ctx, fn_arg);
    if (!handlers.empty()) {
        for (const FunctionDecl* fn : handlers) {
            if (!fn) continue;
            if (is_pmf) {
                if (call->getNumArgs() < 2) continue;
                out.push_back(ResolvedCallTarget{fn, /*arg_offset=*/2, call->getArg(1),
                                                 /*via_std_invoke=*/true});
            } else {
                const auto* md = dyn_cast<CXXMethodDecl>(fn);
                const bool is_explicit_obj_lambda =
                    md && md->isExplicitObjectMemberFunction() &&
                    isa_and_nonnull<LambdaExpr>(stripped_fn);
                const unsigned arg_offset = is_explicit_obj_lambda ? 0u : 1u;
                const Expr* recv =
                    (md && !md->isStatic() && !md->isExplicitObjectMemberFunction())
                        ? call->getArg(0)
                        : nullptr;
                out.push_back(ResolvedCallTarget{fn, arg_offset, recv, /*via_std_invoke=*/true});
            }
        }
        return out;
    }

    if (!is_pmf && stripped_fn) {
        QualType rty = stripped_fn->getType().getNonReferenceType();
        if (auto wrapped = get_std_template_first_type_arg(rty, "reference_wrapper")) {
            rty = wrapped->getNonReferenceType();
        }
        if (const CXXRecordDecl* rd = rty->getAsCXXRecordDecl();
            rd && !is_within_std_namespace(rd->getDeclContext())) {
            if (const CXXMethodDecl* md = resolve_invoked_record_call_op(ctx, call, rd)) {
                const bool is_explicit_obj = md->isExplicitObjectMemberFunction();
                const unsigned arg_offset = is_explicit_obj ? 0u : 1u;
                const Expr* recv =
                    (!md->isStatic() && !is_explicit_obj) ? call->getArg(0) : nullptr;
                out.push_back(ResolvedCallTarget{md, arg_offset, recv, /*via_std_invoke=*/true});
            }
        }
    }
    return out;
}

const CXXMethodDecl* resolve_definite_const_method_impl(
    const ASTContext& ctx,
    const Expr* e,
    llvm::SmallPtrSetImpl<const VarDecl*>& visited,
    unsigned depth) {
    if (!e || depth > 16) return nullptr;
    while (e) {
        e = strip_wrappers(e);
        if (!e) return nullptr;
        if (const auto* ce = dyn_cast<ConstantExpr>(e)) {
            e = ce->getSubExpr();
            continue;
        }
        if (const auto* snttp = dyn_cast<SubstNonTypeTemplateParmExpr>(e)) {
            e = snttp->getReplacement();
            continue;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref ||
                uo->getOpcode() == UO_Plus) {
                e = uo->getSubExpr();
                continue;
            }
        }
        if (const auto* ece = dyn_cast<ExplicitCastExpr>(e)) {
            e = ece->getSubExpr();
            continue;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma || bo->getOpcode() == BO_PtrMemD ||
                bo->getOpcode() == BO_PtrMemI) {
                e = bo->getRHS();
                continue;
            }
        }
        if (const auto* ile = dyn_cast<InitListExpr>(e); ile && ile->getNumInits() == 1) {
            e = ile->getInit(0);
            continue;
        }
        break;
    }
    if (!e) return nullptr;

    auto canonical_method = [](const ValueDecl* d) -> const CXXMethodDecl* {
        const auto* md = dyn_cast_or_null<CXXMethodDecl>(d);
        if (!md) return nullptr;
        if (const FunctionDecl* def = md->getDefinition()) {
            return cast<CXXMethodDecl>(def);
        }
        return cast<CXXMethodDecl>(md->getCanonicalDecl());
    };

    if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
        const Expr* cond = co->getCond();
        bool cond_val = false;
        if (cond && !cond->isTypeDependent() && !cond->isValueDependent() &&
            !cond->HasSideEffects(ctx) && cond->EvaluateAsBooleanCondition(cond_val, ctx)) {
            return resolve_definite_const_method_impl(
                ctx, cond_val ? co->getTrueExpr() : co->getFalseExpr(), visited, depth + 1);
        }
        const CXXMethodDecl* t_md =
            resolve_definite_const_method_impl(ctx, co->getTrueExpr(), visited, depth + 1);
        const CXXMethodDecl* f_md =
            resolve_definite_const_method_impl(ctx, co->getFalseExpr(), visited, depth + 1);
        return (t_md && f_md && t_md->getCanonicalDecl() == f_md->getCanonicalDecl()) ? t_md
                                                                                      : nullptr;
    }

    auto follow_const_var = [&](const VarDecl* vd) -> const CXXMethodDecl* {
        if (!vd || isa<ParmVarDecl>(vd)) return nullptr;
        const QualType vty = vd->getType();
        if (vty.isVolatileQualified()) return nullptr;
        const bool is_const_var = vd->isConstexpr() || vty.isConstQualified();
        const bool is_const_ref =
            vty->isReferenceType() && !vty.getNonReferenceType().isVolatileQualified() &&
            vty.getNonReferenceType().isConstQualified();
        if (!is_const_var && !is_const_ref) return nullptr;
        const Expr* init = vd->getAnyInitializer();
        if (!init) return nullptr;
        const VarDecl* canon = vd->getCanonicalDecl();
        if (!visited.insert(canon).second) return nullptr;
        const CXXMethodDecl* res =
            resolve_definite_const_method_impl(ctx, init, visited, depth + 1);
        visited.erase(canon);
        return res;
    };

    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        if (const CXXMethodDecl* md = canonical_method(dre->getDecl())) {
            return md;
        }
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
            if (const CXXMethodDecl* md = follow_const_var(vd)) {
                return md;
            }
        }
    } else if (const auto* me = dyn_cast<MemberExpr>(e)) {
        if (const auto* vd = dyn_cast<VarDecl>(me->getMemberDecl())) {
            if (const CXXMethodDecl* md = follow_const_var(vd)) {
                return md;
            }
        }
    }

    if (!e->isTypeDependent() && !e->isValueDependent()) {
        Expr::EvalResult eval;
        if (e->EvaluateAsRValue(eval, ctx) && !eval.HasSideEffects &&
            eval.Val.isMemberPointer()) {
            return canonical_method(eval.Val.getMemberPointerDecl());
        }
    }
    return nullptr;
}

const CXXMethodDecl* resolve_definite_const_method(const ASTContext& ctx, const Expr* e) {
    llvm::SmallPtrSet<const VarDecl*, 8> visited;
    return resolve_definite_const_method_impl(ctx, e, visited, /*depth=*/0);
}

const Expr* get_member_call_receiver(const CXXMemberCallExpr* call) {
    if (!call) return nullptr;
    if (const Expr* obj = call->getImplicitObjectArgument()) return obj;
    const Expr* ce = strip_wrappers(call->getCallee());
    if (const auto* bo = dyn_cast_or_null<BinaryOperator>(ce);
        bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
        return bo->getLHS();
    }
    return nullptr;
}

const CXXMethodDecl* resolve_definite_member_call_method(const ASTContext& ctx,
                                                         const CXXMemberCallExpr* call) {
    if (!call) return nullptr;
    if (const CXXMethodDecl* direct = call->getMethodDecl()) return direct;
    return resolve_definite_const_method(ctx, call->getCallee());
}

const Expr* unwrap_invoke_raw_arg(const Expr* arg) {
    while (arg) {
        const Expr* stripped = strip_wrappers(arg);
        if (!stripped) return arg;
        if (const auto* call_arg = dyn_cast<CallExpr>(stripped)) {
            if (const FunctionDecl* fn = call_arg->getDirectCallee();
                fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
                call_arg->getNumArgs() == 1) {
                const llvm::StringRef n = fn->getName();
                if (n == "ref" || n == "move" || n == "forward") {
                    arg = call_arg->getArg(0);
                    continue;
                }
            }
        }
        break;
    }
    return arg;
}

ResolvedAssignCall resolve_overloaded_assign_call(const ASTContext* ctx, const Stmt* s) {
    if (!s) return {};
    auto resolve_lhs_record = [](const Expr* lhs, const CXXMethodDecl* md,
                                 bool allow_pointer) -> const CXXRecordDecl* {
        if (lhs) {
            QualType lhs_ty = lhs->getType().getNonReferenceType();
            if (allow_pointer && lhs_ty->isPointerType()) {
                lhs_ty = lhs_ty->getPointeeType().getNonReferenceType();
            }
            if (!lhs_ty.isNull()) {
                if (const CXXRecordDecl* rec = lhs_ty->getAsCXXRecordDecl()) {
                    if (!md || !md->getParent() || rec == md->getParent() ||
                        rec->isDerivedFrom(md->getParent())) {
                        return rec;
                    }
                }
            }
        }
        return md ? md->getParent() : nullptr;
    };
    if (const auto* op = dyn_cast<CXXOperatorCallExpr>(s)) {
        if (op->getOperator() != OO_Equal || op->getNumArgs() != 2) return {};
        const Expr* lhs = op->getArg(0);
        const Expr* rhs = op->getArg(1);
        const auto* md = dyn_cast_or_null<CXXMethodDecl>(op->getDirectCallee());
        const CXXRecordDecl* rd = resolve_lhs_record(lhs, md, /*allow_pointer=*/false);
        return ResolvedAssignCall{op, md, lhs, rhs, rd, /*is_member_call=*/false,
                                  /*is_invoke=*/false};
    }
    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(s)) {
        const CXXMethodDecl* md =
            ctx ? resolve_definite_member_call_method(*ctx, mce) : mce->getMethodDecl();
        if (!md || md->getOverloadedOperator() != OO_Equal || mce->getNumArgs() != 1) {
            return {};
        }
        const Expr* lhs = get_member_call_receiver(mce);
        const Expr* rhs = mce->getArg(0);
        if (!lhs || !rhs) return {};
        const CXXRecordDecl* rd = resolve_lhs_record(lhs, md, /*allow_pointer=*/true);
        return ResolvedAssignCall{mce, md, lhs, rhs, rd, /*is_member_call=*/true,
                                  /*is_invoke=*/false};
    }
    if (const auto* call = dyn_cast<CallExpr>(s)) {
        const FunctionDecl* callee = call->getDirectCallee();
        if (callee && callee->getIdentifier() &&
            is_in_std_namespace(callee->getDeclContext()) &&
            (callee->getName() == "invoke" || callee->getName() == "invoke_r") &&
            call->getNumArgs() == 3) {
            const CXXMethodDecl* md = nullptr;
            if (ctx) {
                md = resolve_definite_const_method(*ctx, call->getArg(0));
            } else if (const auto* uo =
                           dyn_cast_or_null<UnaryOperator>(strip_wrappers(call->getArg(0)));
                       uo && uo->getOpcode() == UO_AddrOf) {
                if (const auto* dre =
                        dyn_cast_or_null<DeclRefExpr>(strip_wrappers(uo->getSubExpr()))) {
                    md = dyn_cast<CXXMethodDecl>(dre->getDecl());
                }
            }
            if (md && md->getOverloadedOperator() == OO_Equal) {
                const Expr* lhs = unwrap_invoke_raw_arg(call->getArg(1));
                const Expr* rhs = call->getArg(2);
                if (!lhs || !rhs) return {};
                const CXXRecordDecl* rd = resolve_lhs_record(lhs, md, /*allow_pointer=*/true);
                return ResolvedAssignCall{call, md, lhs, rhs, rd, /*is_member_call=*/true,
                                          /*is_invoke=*/true};
            }
        }
    }
    return {};
}

ResolvedThreadMemberCall resolve_std_thread_member_call(const ASTContext& ctx,
                                                        const CallExpr* call) {
    if (!call) return {};
    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(call)) {
        const CXXMethodDecl* md = resolve_definite_member_call_method(ctx, mce);
        if (md && md->getIdentifier() && is_std_thread_record(md->getParent())) {
            const Expr* recv = get_member_call_receiver(mce);
            const Expr* swap_arg =
                (md->getName() == "swap" && mce->getNumArgs() == 1) ? mce->getArg(0) : nullptr;
            return ResolvedThreadMemberCall{md, recv, swap_arg};
        }
        return {};
    }

    const FunctionDecl* direct = call->getDirectCallee();
    if (!direct || !direct->getIdentifier() ||
        (direct->getName() != "invoke" && direct->getName() != "invoke_r") ||
        !is_in_std_namespace(direct->getDeclContext()) || call->getNumArgs() < 2) {
        return {};
    }

    const Expr* fn_arg = call->getArg(0);
    llvm::SmallPtrSet<const VarDecl*, 4> unwrapped_rws;
    for (unsigned step = 0; step < 16 && fn_arg; ++step) {
        const Expr* ref_inner = nullptr;
        if (is_std_ref_or_cref_call(fn_arg, ref_inner) && ref_inner) {
            fn_arg = ref_inner;
            continue;
        }
        const Expr* stripped = strip_wrappers(fn_arg);
        if (!stripped) break;
        if (const auto* c = dyn_cast<CallExpr>(stripped)) {
            if (const FunctionDecl* cfn = c->getDirectCallee();
                cfn && cfn->getIdentifier() && is_in_std_namespace(cfn->getDeclContext()) &&
                c->getNumArgs() == 1 &&
                (cfn->getName() == "move" || cfn->getName() == "forward")) {
                fn_arg = c->getArg(0);
                continue;
            }
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(stripped)) {
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
                vd && !isa<ParmVarDecl>(vd) && !vd->getType().isVolatileQualified()) {
                const QualType vty = vd->getType();
                const bool is_const_rw =
                    (vd->isConstexpr() || vty.isConstQualified() ||
                     (vty->isReferenceType() &&
                      !vty.getNonReferenceType().isVolatileQualified() &&
                      vty.getNonReferenceType().isConstQualified())) &&
                    get_std_template_first_type_arg(vty.getNonReferenceType(), "reference_wrapper")
                        .has_value();
                if (is_const_rw && vd->getAnyInitializer() &&
                    unwrapped_rws.insert(vd->getCanonicalDecl()).second) {
                    fn_arg = vd->getAnyInitializer();
                    continue;
                }
            }
        }
        break;
    }

    const CXXMethodDecl* md = resolve_definite_const_method(ctx, fn_arg);
    if (!md || !md->getIdentifier() || !is_std_thread_record(md->getParent())) {
        return {};
    }
    const Expr* recv = call->getArg(1);
    const Expr* swap_arg =
        (md->getName() == "swap" && call->getNumArgs() == 3) ? call->getArg(2) : nullptr;
    return ResolvedThreadMemberCall{md, recv, swap_arg};
}

// Check whether a reference to `target_pointee` can bind directly to a glvalue
// of type `src_type` without materializing a temporary (same or qualification-
// similar canonical type, or public base class of `src_type`).
bool types_are_reference_compatible(const ASTContext& ctx,
                                    QualType target_pointee,
                                    QualType src_type) {
    if (target_pointee.isNull() || src_type.isNull() || target_pointee->isDependentType() ||
        src_type->isDependentType()) {
        return true;
    }
    const QualType t1 =
        ctx.getCanonicalType(target_pointee.getNonReferenceType()).getUnqualifiedType();
    const QualType t2 =
        ctx.getCanonicalType(src_type.getNonReferenceType()).getUnqualifiedType();
    if (t1 == t2) return true;
    if (ctx.hasSimilarType(t1, t2)) return true;
    if (const CXXRecordDecl* rd1 = t1->getAsCXXRecordDecl()) {
        if (const CXXRecordDecl* rd2 = t2->getAsCXXRecordDecl()) {
            const CXXRecordDecl* def1 = rd1->getDefinition();
            const CXXRecordDecl* def2 = rd2->getDefinition();
            if (def1 && def2 && def2->isDerivedFrom(def1)) {
                return true;
            }
        }
    }
    return false;
}

// Returns true if `src_ty` is a class with a non-deleted conversion operator
// returning a reference whose pointee is reference-compatible with
// `target_pointee` (so binding does not materialize a temporary).
bool has_ref_compatible_conversion_op(const ASTContext& ctx,
                                      QualType target_pointee,
                                      QualType src_ty,
                                      bool target_is_rval_ref) {
    if (src_ty.isNull() || src_ty->isDependentType()) return false;
    const CXXRecordDecl* rd = src_ty.getNonReferenceType()->getAsCXXRecordDecl();
    if (!rd || !rd->hasDefinition()) return false;
    for (const NamedDecl* nd : rd->getVisibleConversionFunctions()) {
        const auto* conv = dyn_cast_or_null<CXXConversionDecl>(nd->getUnderlyingDecl());
        if (!conv || conv->isDeleted()) continue;
        const QualType ret = conv->getConversionType();
        if (!ret->isReferenceType()) continue;
        if (target_is_rval_ref && !ret->isRValueReferenceType()) continue;
        if (types_are_reference_compatible(ctx, target_pointee, ret)) {
            return true;
        }
    }
    return false;
}

// If `e` is an inline `std::ref(x)` / `std::cref(x)` / `std::reference_wrapper<U>(x)`
// construction from a non-reference_wrapper referent expression `x`, peel all
// wrapper layers and return `x`. Returns nullptr for `reference_wrapper` variables.
const Expr* unwrap_inline_ref_wrapper(const Expr* e) {
    if (!e) return nullptr;
    const Expr* cur = e;
    const Expr* last_inner = nullptr;
    for (unsigned step = 0; step < 16 && cur; ++step) {
        const Expr* ref_inner = nullptr;
        if (is_std_ref_or_cref_call(cur, ref_inner) && ref_inner) {
            last_inner = ref_inner;
            cur = ref_inner;
            continue;
        }
        const Expr* stripped = strip_wrappers(cur);
        if (!stripped) break;
        if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(stripped)) {
            if (is_tracked_rw_type(fce->getType())) {
                cur = fce->getSubExpr();
                continue;
            }
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(stripped)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (cd && is_std_record_named(cd->getParent(), "reference_wrapper") &&
                ctor->getNumArgs() >= 1) {
                const Expr* arg0 = ctor->getArg(0);
                if (arg0) {
                    if (!is_tracked_rw_type(arg0->getType())) {
                        last_inner = arg0;
                    }
                    cur = arg0;
                    continue;
                }
            }
        }
        if (const auto* ile = dyn_cast<InitListExpr>(stripped)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (sem && is_tracked_rw_type(sem->getType()) && sem->getNumInits() == 1) {
                const Expr* arg0 = sem->getInit(0);
                if (arg0) {
                    if (!is_tracked_rw_type(arg0->getType())) {
                        last_inner = arg0;
                    }
                    cur = arg0;
                    continue;
                }
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(stripped)) {
            if (const FunctionDecl* fn = call->getDirectCallee();
                fn && fn->getIdentifier() &&
                (fn->getName() == "move" || fn->getName() == "forward") &&
                is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1 &&
                is_tracked_rw_type(call->getArg(0)->getType())) {
                cur = call->getArg(0);
                continue;
            }
        }
        break;
    }
    if (last_inner && !is_tracked_rw_type(last_inner->getType())) {
        return last_inner;
    }
    return nullptr;
}

bool is_std_mutex_acquire_method_name(llvm::StringRef name) {
    return name == "lock" || name == "try_lock" || name == "try_lock_for" ||
           name == "try_lock_until" || name == "lock_shared" || name == "try_lock_shared" ||
           name == "try_lock_shared_for" || name == "try_lock_shared_until";
}

bool is_std_mutex_op_method_name(llvm::StringRef name) {
    return is_std_mutex_acquire_method_name(name) || name == "unlock" ||
           name == "unlock_shared";
}

bool is_sigaction_handler_field(const FieldDecl* field) {
    if (!field || !field->getIdentifier()) return false;
    const llvm::StringRef name = field->getName();
    return name == "sa_handler" || name == "sa_sigaction";
}

// ---------------------------------------------------------------------------
// Check (d): Mutex CFG analysis helpers
// ---------------------------------------------------------------------------

struct MutexKey {
    struct PathStep {
        const FieldDecl* field = nullptr;
        int64_t index = 0;

        static PathStep make_field(const FieldDecl* fd) { return PathStep{fd, 0}; }
        static PathStep make_index(int64_t idx) { return PathStep{nullptr, idx}; }

        bool operator==(const PathStep& o) const {
            return field == o.field && index == o.index;
        }
        bool operator!=(const PathStep& o) const { return !(*this == o); }
        bool operator<(const PathStep& o) const {
            if (field != o.field) return field < o.field;
            return index < o.index;
        }
    };

    const VarDecl* base_var = nullptr;
    bool base_this = false;
    llvm::SmallVector<PathStep, 4> path;

    bool is_valid() const { return base_var != nullptr || base_this; }

    bool operator==(const MutexKey& other) const {
        return base_var == other.base_var && base_this == other.base_this &&
               path == other.path;
    }

    bool operator!=(const MutexKey& other) const { return !(*this == other); }

    bool operator<(const MutexKey& other) const {
        if (base_this != other.base_this) return base_this < other.base_this;
        if (base_var != other.base_var) return base_var < other.base_var;
        return path < other.path;
    }
};

struct LockVal {
    static constexpr uint8_t MaxExactDepth = 62;
    static constexpr uint64_t Bit0 = 1ULL << 0;            // depth 0 (unlocked)
    static constexpr uint64_t Bit1 = 1ULL << 1;            // depth 1 (exclusive locked)
    static constexpr uint64_t BitShared = 1ULL << 2;       // shared locked (non-recursive)
    static constexpr uint64_t BitDeep = 1ULL << 63;        // depth >= 63 (recursive, saturated)
    static constexpr uint64_t BitLockedMask = ~Bit0;       // depths >= 1 (or shared)
    static constexpr uint64_t BitShiftableMask = ~BitDeep; // depths 0..62

    uint64_t bits = Bit0;
    bool is_recursive = false;

    static LockVal unlocked(bool rec) { return LockVal{Bit0, rec}; }
    static LockVal locked(bool rec, bool is_shared = false) {
        return LockVal{(!rec && is_shared) ? BitShared : Bit1, rec};
    }

    bool may_be_locked() const { return (bits & BitLockedMask) != 0; }

    LockVal on_lock(bool is_shared = false) const {
        if (!is_recursive) {
            return LockVal{is_shared ? BitShared : Bit1, false};
        }
        const uint64_t next = ((bits & BitShiftableMask) << 1) | (bits & BitDeep);
        return LockVal{next ? next : Bit1, true};
    }

    LockVal on_unlock(bool is_shared = false) const {
        if (!is_recursive) {
            const uint64_t cleared_bit = is_shared ? BitShared : Bit1;
            uint64_t next = bits & ~cleared_bit;
            if ((bits & cleared_bit) != 0) {
                next |= Bit0;
            }
            return LockVal{next ? next : Bit0, false};
        }
        const uint64_t next =
            (bits & Bit0) | ((bits & BitLockedMask) >> 1) | (bits & BitDeep);
        return LockVal{next ? next : Bit0, true};
    }

    LockVal on_try_lock(bool is_shared = false) const {
        LockVal res = *this;
        res.join_from(on_lock(is_shared));
        return res;
    }

    bool join_from(const LockVal& other) {
        const uint64_t merged = bits | other.bits;
        const bool rec = is_recursive || other.is_recursive;
        const bool changed = (merged != bits) || (rec != is_recursive);
        bits = merged;
        is_recursive = rec;
        return changed;
    }

    bool operator==(const LockVal& other) const {
        return bits == other.bits && is_recursive == other.is_recursive;
    }
    bool operator!=(const LockVal& other) const { return !(*this == other); }
};

struct GuardSubobjectPath {
    struct Step {
        const FieldDecl* field = nullptr;
        int64_t index = 0;

        static Step make_field(const FieldDecl* fd) { return Step{fd, 0}; }
        static Step make_index(int64_t idx) { return Step{nullptr, idx}; }

        bool operator==(const Step& o) const {
            return field == o.field && (field != nullptr || index == o.index);
        }
        bool operator!=(const Step& o) const { return !(*this == o); }
        bool operator<(const Step& o) const {
            if (field != o.field) return field < o.field;
            if (field == nullptr) return index < o.index;
            return false;
        }
    };

    llvm::SmallVector<Step, 2> steps;

    bool empty() const { return steps.empty(); }
    void clear() { steps.clear(); }

    const FieldDecl* top_field() const {
        return (!steps.empty() && steps.front().field != nullptr) ? steps.front().field : nullptr;
    }

    bool starts_with(const GuardSubobjectPath& prefix) const {
        if (prefix.steps.size() > steps.size()) return false;
        for (size_t i = 0; i < prefix.steps.size(); ++i) {
            if (steps[i] != prefix.steps[i]) return false;
        }
        return true;
    }

    GuardSubobjectPath strip_prefix(const GuardSubobjectPath& prefix) const {
        GuardSubobjectPath out;
        if (!starts_with(prefix)) return out;
        out.steps.append(steps.begin() + prefix.steps.size(), steps.end());
        return out;
    }

    GuardSubobjectPath prepend(const GuardSubobjectPath& prefix) const {
        GuardSubobjectPath out = prefix;
        out.steps.append(steps.begin(), steps.end());
        return out;
    }

    GuardSubobjectPath with_field(const FieldDecl* fd) const {
        GuardSubobjectPath next = *this;
        if (fd) next.steps.push_back(Step::make_field(fd));
        return next;
    }

    GuardSubobjectPath with_index(int64_t idx) const {
        GuardSubobjectPath next = *this;
        next.steps.push_back(Step::make_index(idx));
        return next;
    }

    bool operator==(const GuardSubobjectPath& o) const { return steps == o.steps; }
    bool operator!=(const GuardSubobjectPath& o) const { return !(*this == o); }
    bool operator<(const GuardSubobjectPath& o) const { return steps < o.steps; }
};

struct TryLockEntry {
    MutexKey key;
    bool is_recursive = false;
    LockVal on_success;
    LockVal on_failure;
    const VarDecl* guard_var = nullptr;
    GuardSubobjectPath guard_path;
    uint8_t guard_bits_on_success = 0;
    uint8_t guard_bits_on_failure = 0;

    bool operator==(const TryLockEntry& o) const {
        return key == o.key && is_recursive == o.is_recursive &&
               on_success == o.on_success && on_failure == o.on_failure &&
               guard_var == o.guard_var && guard_path == o.guard_path &&
               guard_bits_on_success == o.guard_bits_on_success &&
               guard_bits_on_failure == o.guard_bits_on_failure;
    }
    bool operator!=(const TryLockEntry& o) const { return !(*this == o); }
};

struct TryLockGuard {
    llvm::SmallVector<TryLockEntry, 2> entries;
    bool true_means_locked = true;
    bool is_int_result = false;

    static TryLockGuard make_single(MutexKey key,
                                    bool is_recursive,
                                    bool true_means_locked,
                                    LockVal on_success,
                                    LockVal on_failure,
                                    const VarDecl* guard_var = nullptr,
                                    uint8_t guard_bits_on_success = 0,
                                    uint8_t guard_bits_on_failure = 0,
                                    GuardSubobjectPath guard_path = {}) {
        TryLockGuard g;
        g.entries.push_back(TryLockEntry{std::move(key), is_recursive, on_success, on_failure,
                                         guard_var, std::move(guard_path),
                                         guard_bits_on_success, guard_bits_on_failure});
        g.true_means_locked = true_means_locked;
        g.is_int_result = false;
        return g;
    }

    bool operator==(const TryLockGuard& o) const {
        return entries == o.entries && true_means_locked == o.true_means_locked &&
               is_int_result == o.is_int_result;
    }
    bool operator!=(const TryLockGuard& o) const { return !(*this == o); }
};

struct AdoptedMutex {
    MutexKey key;
    bool is_recursive = false;

    bool operator==(const AdoptedMutex& o) const {
        return key == o.key && is_recursive == o.is_recursive;
    }
    bool operator!=(const AdoptedMutex& o) const { return !(*this == o); }
};

struct WrappedGuardRef {
    const VarDecl* var = nullptr;
    GuardSubobjectPath path;

    bool is_valid() const { return var != nullptr; }
    bool operator==(const WrappedGuardRef& o) const {
        return var == o.var && path == o.path;
    }
    bool operator!=(const WrappedGuardRef& o) const { return !(*this == o); }
    bool operator<(const WrappedGuardRef& o) const {
        if (var != o.var) return var < o.var;
        return path < o.path;
    }
};

bool add_wrapped_guard(llvm::SmallVectorImpl<WrappedGuardRef>& dst, WrappedGuardRef ref) {
    if (!ref.is_valid()) return false;
    auto it = std::lower_bound(dst.begin(), dst.end(), ref);
    if (it != dst.end() && *it == ref) return false;
    dst.insert(it, ref);
    return true;
}

struct ClassifiedGuardTarget {
    MutexKey key;
    bool is_recursive = false;
    bool is_shared = false;
    bool is_multi_target_inner = false;
    WrappedGuardRef wrapped_guard;
};

struct AdoptedTarget {
    bool is_recursive = false;
    bool is_shared = false;
    uint8_t bits = 0;
    uint8_t own_count = 1;
    bool has_branch_vals = false;
    bool may_be_disassociated = false;
    GuardSubobjectPath owner_path;
    LockVal on_owns;
    LockVal on_not_owns;
    llvm::SmallVector<WrappedGuardRef, 1> wrapped_guards;

    bool operator==(const AdoptedTarget& o) const {
        return is_recursive == o.is_recursive && is_shared == o.is_shared && bits == o.bits &&
               own_count == o.own_count && has_branch_vals == o.has_branch_vals &&
               may_be_disassociated == o.may_be_disassociated &&
               owner_path == o.owner_path && wrapped_guards == o.wrapped_guards &&
               (!has_branch_vals || (on_owns == o.on_owns && on_not_owns == o.on_not_owns));
    }
    bool operator!=(const AdoptedTarget& o) const { return !(*this == o); }
};

struct AdoptedGuard {
    static constexpr uint8_t Owns = 1u << 0;
    static constexpr uint8_t UnlockedByGuard = 1u << 1;
    static constexpr uint8_t Released = 1u << 2;

    std::map<MutexKey, AdoptedTarget> targets;

    bool operator==(const AdoptedGuard& o) const { return targets == o.targets; }
    bool operator!=(const AdoptedGuard& o) const { return !(*this == o); }
};

struct TempGuard {
    struct AbsentMovedGuard {
        bool has_absent = false;
        AdoptedGuard guard;

        bool operator==(const AbsentMovedGuard& o) const {
            return has_absent == o.has_absent && (!has_absent || guard == o.guard);
        }
        bool operator!=(const AbsentMovedGuard& o) const { return !(*this == o); }
    };

    AdoptedGuard acquired_guard;
    AdoptedGuard adopted_guard;
    bool has_absent = false;
    std::map<MutexKey, LockVal> absent_locks;
    std::map<const VarDecl*, AbsentMovedGuard> moved_from_guards;

    bool operator==(const TempGuard& o) const {
        return acquired_guard == o.acquired_guard && adopted_guard == o.adopted_guard &&
               has_absent == o.has_absent && absent_locks == o.absent_locks &&
               moved_from_guards == o.moved_from_guards;
    }
    bool operator!=(const TempGuard& o) const { return !(*this == o); }
};

struct OwnedGuardTarget {
    const VarDecl* var = nullptr;
    GuardSubobjectPath path;
};

struct TempGuardTarget {
    const CXXBindTemporaryExpr* bte = nullptr;
    GuardSubobjectPath path;
};

struct GuardExprOwnerMaps {
    llvm::DenseMap<const CXXConstructExpr*, OwnedGuardTarget> ctor_to_owner_var;
    llvm::DenseMap<const CXXConstructExpr*, TempGuardTarget> ctor_to_temp_bte;
    llvm::DenseMap<const CallExpr*, OwnedGuardTarget> call_to_owner_var;
    llvm::DenseMap<const CallExpr*, TempGuardTarget> call_to_temp_bte;
    llvm::DenseMap<const CXXDefaultInitExpr*, OwnedGuardTarget> die_to_owner_var;
    llvm::DenseMap<const CXXDefaultInitExpr*, TempGuardTarget> die_to_temp_bte;
};

struct MemberGuardRef {
    const VarDecl* owner_var = nullptr;
    GuardSubobjectPath path;
    bool has_dynamic_index = false;

    bool is_exact() const { return owner_var != nullptr && !has_dynamic_index && !path.empty(); }
};

struct MutexCfgState {
    bool initialized = false;
    std::map<MutexKey, LockVal> locks;
    llvm::DenseMap<const VarDecl*, TryLockGuard> bool_guards;
    llvm::DenseMap<const FieldDecl*, TryLockGuard> field_bool_guards;
    llvm::DenseMap<const VarDecl*, AdoptedGuard> adopted_guards;
    llvm::DenseMap<const CXXBindTemporaryExpr*, TempGuard> temp_guards;
    llvm::DenseMap<const VarDecl*, AdoptedMutex> ptr_aliases;
    llvm::DenseSet<const VarDecl*> escaped_ptrs;
    llvm::DenseSet<const VarDecl*> escaped_bool_guards;
    llvm::DenseSet<const FieldDecl*> escaped_field_bool_guards;
    bool escaped_this = false;

    static uint8_t missing_target_bit(const std::map<MutexKey, LockVal>& missing_locks,
                                      const std::map<MutexKey, LockVal>& present_locks,
                                      const MutexKey& key,
                                      const AdoptedTarget& present) {
        auto mlit = missing_locks.find(key);
        if (mlit == missing_locks.end() || !mlit->second.may_be_locked()) {
            return AdoptedGuard::UnlockedByGuard;
        }
        if (present.is_recursive && (present.bits & AdoptedGuard::Owns) &&
            (present.bits & AdoptedGuard::Released) == 0) {
            auto plit = present_locks.find(key);
            if (plit != present_locks.end()) {
                LockVal after_own_unlock = plit->second;
                for (uint8_t i = 0; i < present.own_count; ++i) {
                    after_own_unlock = after_own_unlock.on_unlock(present.is_shared);
                }
                if ((mlit->second.bits & ~after_own_unlock.bits) == 0) {
                    return AdoptedGuard::UnlockedByGuard;
                }
            }
        }
        return AdoptedGuard::Released;
    }

    static bool join_adopted_guard_into(AdoptedGuard& dst,
                                        const AdoptedGuard& og,
                                        const std::map<MutexKey, LockVal>& dst_locks,
                                        const std::map<MutexKey, LockVal>& og_locks,
                                        bool preserve_branch_vals) {
        bool changed = false;
        for (const auto& [key, ot] : og.targets) {
            auto tit = dst.targets.find(key);
            if (tit == dst.targets.end()) {
                AdoptedTarget t = ot;
                t.bits |= missing_target_bit(dst_locks, og_locks, key, ot);
                t.has_branch_vals = false;
                t.may_be_disassociated = true;
                dst.targets.emplace(key, std::move(t));
                changed = true;
            } else {
                AdoptedTarget& dt = tit->second;
                uint8_t merged_bits = dt.bits | ot.bits;
                const bool merged_rec = dt.is_recursive || ot.is_recursive;
                const bool merged_shared = dt.is_shared || ot.is_shared;
                const bool merged_disassoc =
                    dt.may_be_disassociated || ot.may_be_disassociated;
                const GuardSubobjectPath merged_path =
                    (dt.owner_path == ot.owner_path) ? dt.owner_path : GuardSubobjectPath{};
                uint8_t merged_count = dt.own_count;
                if (dt.own_count != ot.own_count) {
                    merged_count = std::min(dt.own_count, ot.own_count);
                    merged_bits |= AdoptedGuard::Released;
                }
                if (merged_bits != dt.bits || merged_rec != dt.is_recursive ||
                    merged_shared != dt.is_shared || merged_count != dt.own_count ||
                    merged_disassoc != dt.may_be_disassociated ||
                    merged_path != dt.owner_path) {
                    dt.bits = merged_bits;
                    dt.is_recursive = merged_rec;
                    dt.is_shared = merged_shared;
                    dt.own_count = merged_count;
                    dt.may_be_disassociated = merged_disassoc;
                    dt.owner_path = merged_path;
                    changed = true;
                }
                for (const WrappedGuardRef& wg : ot.wrapped_guards) {
                    if (add_wrapped_guard(dt.wrapped_guards, wg)) {
                        changed = true;
                    }
                }
                if (preserve_branch_vals && dt.has_branch_vals && ot.has_branch_vals &&
                    dst.targets.size() == 1 && og.targets.size() == 1) {
                    changed |= dt.on_owns.join_from(ot.on_owns);
                    changed |= dt.on_not_owns.join_from(ot.on_not_owns);
                } else if (dt.has_branch_vals) {
                    dt.has_branch_vals = false;
                    changed = true;
                }
            }
        }
        for (auto& [key, dt] : dst.targets) {
            if (!og.targets.count(key)) {
                const uint8_t extra = missing_target_bit(og_locks, dst_locks, key, dt);
                const uint8_t merged_bits = dt.bits | extra;
                if (merged_bits != dt.bits) {
                    dt.bits = merged_bits;
                    changed = true;
                }
                if (!dt.may_be_disassociated) {
                    dt.may_be_disassociated = true;
                    changed = true;
                }
                if (dt.has_branch_vals) {
                    dt.has_branch_vals = false;
                    changed = true;
                }
            }
        }
        if (dst.targets.size() > 1) {
            for (auto& [key, dt] : dst.targets) {
                if (dt.has_branch_vals) {
                    dt.has_branch_vals = false;
                    changed = true;
                }
            }
        }
        return changed;
    }

    static bool mark_guard_missing_on_other(AdoptedGuard& dst,
                                            const std::map<MutexKey, LockVal>& dst_locks,
                                            const std::map<MutexKey, LockVal>& missing_locks) {
        bool changed = false;
        for (auto& [key, dt] : dst.targets) {
            const uint8_t extra = missing_target_bit(missing_locks, dst_locks, key, dt);
            const uint8_t merged_bits = dt.bits | extra;
            if (merged_bits != dt.bits) {
                dt.bits = merged_bits;
                changed = true;
            }
            if (!dt.may_be_disassociated) {
                dt.may_be_disassociated = true;
                changed = true;
            }
            if (dt.has_branch_vals) {
                dt.has_branch_vals = false;
                changed = true;
            }
        }
        return changed;
    }

    bool join_from(const MutexCfgState& other) {
        if (!other.initialized) return false;
        if (!initialized) {
            *this = other;
            return true;
        }
        bool changed = false;

        // Snapshot `adopted_guards` before merging so `temp_guards` absent-path
        // tracking sees the unmerged incoming guard state of each side.
        const auto orig_adopted_guards = adopted_guards;

        // Join adopted RAII guards before merging `locks` so each side's lock
        // state still reflects only that side's incoming paths.
        for (const auto& [vd, og] : other.adopted_guards) {
            auto it = adopted_guards.find(vd);
            if (it == adopted_guards.end()) {
                AdoptedGuard merged = og;
                mark_guard_missing_on_other(merged, other.locks, locks);
                adopted_guards.try_emplace(vd, std::move(merged));
                changed = true;
            } else {
                changed |= join_adopted_guard_into(it->second, og, locks, other.locks,
                                                   /*preserve_branch_vals=*/true);
            }
        }
        for (auto& [vd, dst] : adopted_guards) {
            if (!other.adopted_guards.count(vd)) {
                changed |= mark_guard_missing_on_other(dst, locks, other.locks);
            }
        }

        // Join live temporary guards before merging `locks` so absent_locks
        // captures each target mutex's lock state on paths where the temporary
        // was not constructed.
        auto record_absent = [](TempGuard& tg,
                                const std::map<MutexKey, LockVal>& absent_side_locks,
                                const llvm::DenseMap<const VarDecl*, AdoptedGuard>&
                                    absent_side_guards) {
            bool mod = false;
            const bool had_absent = tg.has_absent;
            for (auto& [src, amg] : tg.moved_from_guards) {
                auto git = absent_side_guards.find(src);
                if (git != absent_side_guards.end()) {
                    if (!amg.has_absent) {
                        AdoptedGuard merged = git->second;
                        if (had_absent) {
                            mark_guard_missing_on_other(merged, absent_side_locks,
                                                        tg.absent_locks);
                        }
                        amg.guard = std::move(merged);
                        amg.has_absent = true;
                        mod = true;
                    } else {
                        mod |= join_adopted_guard_into(amg.guard, git->second, tg.absent_locks,
                                                       absent_side_locks,
                                                       /*preserve_branch_vals=*/true);
                    }
                } else if (amg.has_absent) {
                    mod |= mark_guard_missing_on_other(amg.guard, tg.absent_locks,
                                                       absent_side_locks);
                }
            }
            if (!tg.has_absent) {
                tg.has_absent = true;
                mod = true;
            }
            auto record_lock_targets = [&](const AdoptedGuard& g) {
                for (const auto& [key, target] : g.targets) {
                    LockVal lv = LockVal::unlocked(target.is_recursive);
                    if (auto lit = absent_side_locks.find(key); lit != absent_side_locks.end()) {
                        lv = lit->second;
                        lv.is_recursive = lv.is_recursive || target.is_recursive;
                    }
                    auto ait = tg.absent_locks.find(key);
                    if (ait == tg.absent_locks.end()) {
                        tg.absent_locks.emplace(key, lv);
                        mod = true;
                    } else {
                        mod |= ait->second.join_from(lv);
                    }
                }
            };
            record_lock_targets(tg.adopted_guard);
            for (const auto& [src, amg] : tg.moved_from_guards) {
                if (amg.has_absent) {
                    record_lock_targets(amg.guard);
                }
            }
            return mod;
        };
        for (const auto& [bte, otg] : other.temp_guards) {
            auto it = temp_guards.find(bte);
            if (it == temp_guards.end()) {
                TempGuard merged = otg;
                record_absent(merged, locks, orig_adopted_guards);
                temp_guards.try_emplace(bte, std::move(merged));
                changed = true;
            } else {
                TempGuard& dst = it->second;
                changed |= join_adopted_guard_into(dst.acquired_guard, otg.acquired_guard, locks,
                                                   other.locks, /*preserve_branch_vals=*/false);
                changed |= join_adopted_guard_into(dst.adopted_guard, otg.adopted_guard, locks,
                                                   other.locks, /*preserve_branch_vals=*/false);
                llvm::SmallVector<const VarDecl*, 2> drop_moved;
                for (auto& [src, damg] : dst.moved_from_guards) {
                    auto oit = otg.moved_from_guards.find(src);
                    if (oit == otg.moved_from_guards.end()) {
                        drop_moved.push_back(src);
                    } else if (otg.has_absent) {
                        const TempGuard::AbsentMovedGuard& oamg = oit->second;
                        if (oamg.has_absent) {
                            if (!damg.has_absent) {
                                AdoptedGuard merged = oamg.guard;
                                if (dst.has_absent) {
                                    mark_guard_missing_on_other(merged, otg.absent_locks,
                                                                dst.absent_locks);
                                }
                                damg.guard = std::move(merged);
                                damg.has_absent = true;
                                changed = true;
                            } else {
                                changed |= join_adopted_guard_into(
                                    damg.guard, oamg.guard, dst.absent_locks, otg.absent_locks,
                                    /*preserve_branch_vals=*/true);
                            }
                        } else if (damg.has_absent) {
                            changed |= mark_guard_missing_on_other(damg.guard, dst.absent_locks,
                                                                   otg.absent_locks);
                        }
                    }
                }
                for (const VarDecl* src : drop_moved) {
                    dst.moved_from_guards.erase(src);
                    changed = true;
                }
                if (otg.has_absent) {
                    if (!dst.has_absent) {
                        dst.has_absent = true;
                        changed = true;
                    }
                    for (const auto& [key, alv] : otg.absent_locks) {
                        auto ait = dst.absent_locks.find(key);
                        if (ait == dst.absent_locks.end()) {
                            dst.absent_locks.emplace(key, alv);
                            changed = true;
                        } else {
                            changed |= ait->second.join_from(alv);
                        }
                    }
                }
            }
        }
        for (auto& [bte, dst] : temp_guards) {
            if (!other.temp_guards.count(bte)) {
                changed |= record_absent(dst, other.locks, other.adopted_guards);
            }
        }

        for (const auto& [k, v] : other.locks) {
            auto it = locks.find(k);
            if (it == locks.end()) {
                LockVal merged = LockVal::unlocked(v.is_recursive);
                merged.join_from(v);
                locks.emplace(k, merged);
                changed = true;
            } else {
                changed |= it->second.join_from(v);
            }
        }
        for (auto& [k, v] : locks) {
            if (!other.locks.count(k)) {
                changed |= v.join_from(LockVal::unlocked(v.is_recursive));
            }
        }
        // Keep only guards matching the same mutexes and polarity on both incoming paths.
        auto try_guard_compatible = [](const TryLockGuard& a, const TryLockGuard& b) {
            if (a.true_means_locked != b.true_means_locked ||
                a.is_int_result != b.is_int_result ||
                a.entries.size() != b.entries.size()) {
                return false;
            }
            for (size_t i = 0; i < a.entries.size(); ++i) {
                const TryLockEntry& ea = a.entries[i];
                const TryLockEntry& eb = b.entries[i];
                if (ea.key != eb.key || ea.is_recursive != eb.is_recursive ||
                    ea.guard_var != eb.guard_var || ea.guard_path != eb.guard_path ||
                    ea.guard_bits_on_success != eb.guard_bits_on_success ||
                    ea.guard_bits_on_failure != eb.guard_bits_on_failure) {
                    return false;
                }
            }
            return true;
        };
        llvm::SmallVector<const VarDecl*, 4> drop_guards;
        for (auto& [vd, g] : bool_guards) {
            auto it = other.bool_guards.find(vd);
            if (it == other.bool_guards.end() || !try_guard_compatible(g, it->second)) {
                drop_guards.push_back(vd);
            } else {
                for (size_t i = 0; i < g.entries.size(); ++i) {
                    changed |= g.entries[i].on_success.join_from(it->second.entries[i].on_success);
                    changed |= g.entries[i].on_failure.join_from(it->second.entries[i].on_failure);
                }
            }
        }
        for (const VarDecl* vd : drop_guards) {
            bool_guards.erase(vd);
            changed = true;
        }
        llvm::SmallVector<const FieldDecl*, 4> drop_field_guards;
        for (auto& [fd, g] : field_bool_guards) {
            auto it = other.field_bool_guards.find(fd);
            if (it == other.field_bool_guards.end() || !try_guard_compatible(g, it->second)) {
                drop_field_guards.push_back(fd);
            } else {
                for (size_t i = 0; i < g.entries.size(); ++i) {
                    changed |= g.entries[i].on_success.join_from(it->second.entries[i].on_success);
                    changed |= g.entries[i].on_failure.join_from(it->second.entries[i].on_failure);
                }
            }
        }
        for (const FieldDecl* fd : drop_field_guards) {
            field_bool_guards.erase(fd);
            changed = true;
        }
        // Keep only mutex pointer aliases matching on both incoming paths.
        llvm::SmallVector<const VarDecl*, 4> drop_ptrs;
        for (const auto& [vd, am] : ptr_aliases) {
            auto it = other.ptr_aliases.find(vd);
            if (it == other.ptr_aliases.end() || it->second != am) {
                drop_ptrs.push_back(vd);
            }
        }
        for (const VarDecl* vd : drop_ptrs) {
            ptr_aliases.erase(vd);
            changed = true;
        }
        for (const VarDecl* vd : other.escaped_ptrs) {
            if (escaped_ptrs.insert(vd).second) {
                changed = true;
            }
        }
        for (const VarDecl* vd : other.escaped_bool_guards) {
            if (escaped_bool_guards.insert(vd).second) {
                changed = true;
            }
        }
        for (const FieldDecl* fd : other.escaped_field_bool_guards) {
            if (escaped_field_bool_guards.insert(fd).second) {
                changed = true;
            }
        }
        if (other.escaped_this && !escaped_this) {
            escaped_this = true;
            changed = true;
        }
        return changed;
    }
};

struct BoolGuardTarget {
    const VarDecl* var = nullptr;
    const FieldDecl* field = nullptr;

    bool is_valid() const { return var != nullptr || field != nullptr; }
};

BoolGuardTarget resolve_bool_guard_target_impl(const Expr* e,
                                               bool allow_lval_to_rval,
                                               unsigned depth);

BoolGuardTarget resolve_bool_guard_target_decl(const VarDecl* vd, unsigned depth = 0) {
    if (!vd || depth > 16) return {};
    const VarDecl* canon = vd->getCanonicalDecl();
    if (vd->getType()->isReferenceType() && !isa<ParmVarDecl>(vd)) {
        if (const Expr* init = vd->getAnyInitializer()) {
            BoolGuardTarget resolved =
                resolve_bool_guard_target_impl(init, /*allow_lval_to_rval=*/false, depth + 1);
            if (resolved.is_valid()) {
                return resolved;
            }
        }
    }
    return BoolGuardTarget{canon, nullptr};
}

BoolGuardTarget resolve_bool_guard_target_impl(const Expr* e,
                                               bool allow_lval_to_rval,
                                               unsigned depth) {
    if (!e || depth > 16) return {};
    while (e) {
        if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
            e = ewc->getSubExpr();
            continue;
        }
        if (const auto* p = dyn_cast<ParenExpr>(e)) {
            e = p->getSubExpr();
            continue;
        }
        if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
            if (ice->getCastKind() == CK_NoOp ||
                (allow_lval_to_rval && ice->getCastKind() == CK_LValueToRValue)) {
                e = ice->getSubExpr();
                continue;
            }
            break;
        }
        if (const auto* cc = dyn_cast<CXXConstCastExpr>(e)) {
            e = cc->getSubExpr();
            continue;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                e = bo->getRHS();
                continue;
            }
            if (bo->getOpcode() == BO_Assign) {
                e = bo->getLHS();
                continue;
            }
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e);
            uo && uo->getOpcode() == UO_Deref) {
            const Expr* sub = strip_wrappers_keep_mte(uo->getSubExpr());
            if (const auto* addr = dyn_cast_or_null<UnaryOperator>(sub);
                addr && addr->getOpcode() == UO_AddrOf) {
                e = addr->getSubExpr();
                continue;
            }
            if (const auto* call = dyn_cast_or_null<CallExpr>(sub)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->getIdentifier() && fn->getName() == "addressof" &&
                    is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                    e = call->getArg(0);
                    continue;
                }
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const FunctionDecl* fn = call->getDirectCallee();
                fn && fn->getIdentifier() &&
                (fn->getName() == "move" || fn->getName() == "forward") &&
                is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                e = call->getArg(0);
                continue;
            }
        }
        break;
    }
    if (!e) return {};
    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
            return resolve_bool_guard_target_decl(vd, depth + 1);
        }
    }
    if (const auto* me = dyn_cast<MemberExpr>(e);
        me && isa_and_nonnull<CXXThisExpr>(strip_wrappers(me->getBase()))) {
        if (const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl())) {
            return BoolGuardTarget{nullptr, fd->getCanonicalDecl()};
        }
    }
    return {};
}

BoolGuardTarget resolve_bool_guard_target(const Expr* e, bool allow_lval_to_rval = false) {
    return resolve_bool_guard_target_impl(e, allow_lval_to_rval, /*depth=*/0);
}

const VarDecl* resolve_local_mutex_ptr_var_decl(const VarDecl* vd, unsigned depth = 0) {
    if (!vd || depth > 16) return nullptr;
    bool is_rec = false;
    if (!is_std_mutex_ptr_type(vd->getType(), is_rec)) return nullptr;
    const VarDecl* canon = vd->getCanonicalDecl();
    if (vd->getType()->isReferenceType() && !isa<ParmVarDecl>(vd)) {
        if (const Expr* init = vd->getAnyInitializer()) {
            const Expr* stripped = strip_wrappers(init);
            if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(stripped)) {
                if (const auto* target = dyn_cast<VarDecl>(dre->getDecl())) {
                    if (const VarDecl* resolved =
                            resolve_local_mutex_ptr_var_decl(target, depth + 1)) {
                        return resolved;
                    }
                }
            }
        }
    }
    return canon;
}

const VarDecl* resolve_local_mutex_ptr_var(const Expr* e) {
    e = strip_wrappers(e);
    if (!e) return nullptr;
    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
            return resolve_local_mutex_ptr_var_decl(vd);
        }
    }
    return nullptr;
}

bool is_trackable_local_mutex_ptr(const VarDecl* vd) {
    if (!vd || !vd->hasLocalStorage()) return false;
    bool is_rec = false;
    return is_std_mutex_ptr_type(vd->getType(), is_rec);
}

bool is_lifetime_extended_local_ref(const VarDecl* vd) {
    if (!vd || !vd->hasLocalStorage() || isa<ParmVarDecl>(vd) ||
        !vd->getType()->isReferenceType()) {
        return false;
    }
    const Expr* init = vd->getInit();
    while (init) {
        if (const auto* ewc = dyn_cast<ExprWithCleanups>(init)) {
            init = ewc->getSubExpr();
        } else if (const auto* p = dyn_cast<ParenExpr>(init)) {
            init = p->getSubExpr();
        } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(init);
                   ice && ice->getCastKind() == CK_NoOp) {
            init = ice->getSubExpr();
        } else if (const auto* ece = dyn_cast<ExplicitCastExpr>(init);
                   ece && ece->getCastKind() == CK_NoOp) {
            init = ece->getSubExpr();
        } else if (const auto* bo = dyn_cast<BinaryOperator>(init);
                   bo && bo->getOpcode() == BO_Comma) {
            init = bo->getRHS();
        } else {
            break;
        }
    }
    const auto* mte = dyn_cast_or_null<MaterializeTemporaryExpr>(init);
    if (!mte) return false;
    const ValueDecl* ext = mte->getExtendingDecl();
    return ext && ext->getCanonicalDecl() == vd->getCanonicalDecl();
}

bool is_lifetime_extended_guard_ref(const VarDecl* vd) {
    if (!is_lifetime_extended_local_ref(vd)) return false;
    const CXXRecordDecl* rd = vd->getType().getNonReferenceType()->getAsCXXRecordDecl();
    return is_std_lock_guard_record(rd);
}

bool has_non_trivial_destructor(const ASTContext& ctx, QualType ty) {
    if (ty.isNull() || ty->isDependentType()) return false;
    ty = unwrap_array_type(ctx, ty.getNonReferenceType());
    if (ty.isNull()) return false;
    const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
    if (!rd) return false;
    const CXXRecordDecl* def = rd->getDefinition();
    return def && def->hasNonTrivialDestructor();
}

bool is_local_auto_owner(const ASTContext& ctx, const VarDecl* vd) {
    if (!vd || !vd->hasLocalStorage() || isa<ParmVarDecl>(vd)) return false;
    if (vd->getType()->isReferenceType() && !is_lifetime_extended_local_ref(vd)) {
        return false;
    }
    return has_non_trivial_destructor(ctx, vd->getType());
}

bool is_unique_or_shared_lock_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier()) return false;
    if (!is_in_std_namespace(rd->getDeclContext())) return false;
    const llvm::StringRef name = rd->getName();
    return name == "unique_lock" || name == "shared_lock";
}

bool is_unique_or_shared_lock_type(QualType ty) {
    if (ty.isNull()) return false;
    const CXXRecordDecl* rd = ty.getNonReferenceType()->getAsCXXRecordDecl();
    return is_unique_or_shared_lock_record(rd);
}

bool is_std_callable_wrapper_record(const CXXRecordDecl* rd) {
    if (!rd || !rd->getIdentifier()) return false;
    if (!is_in_std_namespace(rd->getDeclContext())) return false;
    const llvm::StringRef name = rd->getName();
    return name == "function" || name == "move_only_function" ||
           name == "copyable_function" || name == "packaged_task";
}

bool is_effectively_final_method(const CXXMethodDecl* md) {
    if (!md) return false;
    if (md->hasAttr<FinalAttr>()) return true;
    const CXXRecordDecl* parent = md->getParent();
    return parent && parent->hasAttr<FinalAttr>();
}

enum class GuardCtorKind {
    None,
    Acquire,
    Adopt,
    Defer,
    TryToLock,
};

MutexKey extract_mutex_key_impl(
    const ASTContext& ctx,
    const Expr* expr,
    const llvm::DenseSet<const VarDecl*>* mutated_ptrs,
    const MutexCfgState* state,
    const llvm::DenseMap<const CallExpr*, AdoptedMutex>* expr_mutex_ptrs,
    bool reject_null_ptr,
    bool* out_is_rec,
    llvm::SmallPtrSetImpl<const VarDecl*>& visited,
    unsigned depth) {
    MutexKey key;
    if (!expr || depth > 16) return key;

    auto unwrap_keep_decay = [](const Expr* e) -> const Expr* {
        while (e) {
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
                continue;
            }
            if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                e = bte->getSubExpr();
                continue;
            }
            if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
                continue;
            }
            if (const auto* p = dyn_cast<ParenExpr>(e)) {
                e = p->getSubExpr();
                continue;
            }
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
                if (ice->getCastKind() == CK_ArrayToPointerDecay) break;
                e = ice->getSubExpr();
                continue;
            }
            if (const auto* cc = dyn_cast<CXXConstCastExpr>(e)) {
                e = cc->getSubExpr();
                continue;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
                if (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref) {
                    e = uo->getSubExpr();
                    continue;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma ||
                    (bo->getOpcode() == BO_Assign && bo->getType()->isPointerType())) {
                    e = bo->getRHS();
                    continue;
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->getIdentifier() &&
                    (fn->getName() == "addressof" || fn->getName() == "move" ||
                     fn->getName() == "forward") &&
                    is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                    e = call->getArg(0);
                    continue;
                }
            }
            break;
        }
        return e;
    };

    int64_t ptr_offset = 0;
    auto flush_ptr_offset = [&]() {
        if (ptr_offset != 0) {
            key.path.push_back(MutexKey::PathStep::make_index(ptr_offset));
            ptr_offset = 0;
        }
    };
    auto merge_resolved = [&](MutexKey resolved) -> bool {
        if (!resolved.is_valid()) return false;
        if (ptr_offset != 0) {
            if (!resolved.path.empty() && resolved.path.front().field == nullptr) {
                int64_t sum = 0;
                if (__builtin_add_overflow(resolved.path.front().index, ptr_offset, &sum)) {
                    return false;
                }
                resolved.path.front().index = sum;
                if (sum == 0 && resolved.path.size() == 1 && resolved.base_var &&
                    resolved.base_var->getType()->isPointerType()) {
                    resolved.path.clear();
                }
            } else {
                key.path.push_back(MutexKey::PathStep::make_index(ptr_offset));
            }
            ptr_offset = 0;
        }
        for (const MutexKey::PathStep& step : resolved.path) {
            key.path.push_back(step);
        }
        key.base_var = resolved.base_var;
        key.base_this = resolved.base_this;
        return true;
    };

    while (expr) {
        expr = unwrap_keep_decay(expr);
        if (!expr) return {};

        if (const auto* ice = dyn_cast<ImplicitCastExpr>(expr);
            ice && ice->getCastKind() == CK_ArrayToPointerDecay) {
            key.path.push_back(MutexKey::PathStep::make_index(ptr_offset));
            ptr_offset = 0;
            expr = ice->getSubExpr();
            continue;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(expr)) {
            int64_t idx = 0;
            if (!extract_constant_index(ctx, ase->getIdx(), idx)) return {};
            const Expr* base = unwrap_keep_decay(ase->getBase());
            if (!base) return {};
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(base);
                ice && ice->getCastKind() == CK_ArrayToPointerDecay) {
                int64_t total = 0;
                if (__builtin_add_overflow(idx, ptr_offset, &total)) return {};
                key.path.push_back(MutexKey::PathStep::make_index(total));
                ptr_offset = 0;
                expr = ice->getSubExpr();
                continue;
            }
            int64_t next_off = 0;
            if (__builtin_add_overflow(ptr_offset, idx, &next_off)) return {};
            ptr_offset = next_off;
            expr = base;
            continue;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(expr);
            bo && bo->getType()->isPointerType()) {
            if (bo->getOpcode() == BO_Add) {
                const Expr* ptr_side = nullptr;
                const Expr* int_side = nullptr;
                if (bo->getLHS()->getType()->isPointerType() &&
                    bo->getRHS()->getType()->isIntegerType()) {
                    ptr_side = bo->getLHS();
                    int_side = bo->getRHS();
                } else if (bo->getRHS()->getType()->isPointerType() &&
                           bo->getLHS()->getType()->isIntegerType()) {
                    ptr_side = bo->getRHS();
                    int_side = bo->getLHS();
                }
                if (ptr_side && int_side) {
                    int64_t delta = 0;
                    if (!extract_constant_index(ctx, int_side, delta)) return {};
                    int64_t next_off = 0;
                    if (__builtin_add_overflow(ptr_offset, delta, &next_off)) return {};
                    ptr_offset = next_off;
                    expr = ptr_side;
                    continue;
                }
            } else if (bo->getOpcode() == BO_Sub &&
                       bo->getLHS()->getType()->isPointerType() &&
                       bo->getRHS()->getType()->isIntegerType()) {
                int64_t delta = 0;
                if (!extract_constant_index(ctx, bo->getRHS(), delta)) return {};
                int64_t next_off = 0;
                if (__builtin_sub_overflow(ptr_offset, delta, &next_off)) return {};
                ptr_offset = next_off;
                expr = bo->getLHS();
                continue;
            }
        }

        if (const auto* me = dyn_cast<MemberExpr>(expr)) {
            const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
            if (!fd) return {};
            flush_ptr_offset();
            key.path.push_back(MutexKey::PathStep::make_field(fd->getCanonicalDecl()));
            expr = me->getBase();
            continue;
        }

        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Subscript && op->getNumArgs() == 2) {
            const CXXRecordDecl* rd =
                op->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
            if (is_std_array_record(rd)) {
                int64_t idx = 0;
                if (!extract_constant_index(ctx, op->getArg(1), idx)) return {};
                int64_t total = 0;
                if (__builtin_add_overflow(idx, ptr_offset, &total)) return {};
                key.path.push_back(MutexKey::PathStep::make_index(total));
                ptr_offset = 0;
                expr = op->getArg(0);
                continue;
            }
        }

        if (const auto* mce = dyn_cast<CXXMemberCallExpr>(expr)) {
            const CXXMethodDecl* md = mce->getMethodDecl();
            if (md && is_std_array_record(md->getParent())) {
                const Expr* obj = mce->getImplicitObjectArgument();
                if ((md->getOverloadedOperator() == OO_Subscript ||
                     (md->getIdentifier() && md->getName() == "at")) &&
                    mce->getNumArgs() == 1) {
                    int64_t idx = 0;
                    if (!extract_constant_index(ctx, mce->getArg(0), idx)) return {};
                    int64_t total = 0;
                    if (__builtin_add_overflow(idx, ptr_offset, &total)) return {};
                    key.path.push_back(MutexKey::PathStep::make_index(total));
                    ptr_offset = 0;
                    expr = obj;
                    continue;
                }
                if (md->getIdentifier() &&
                    (md->getName() == "front" || md->getName() == "data") &&
                    mce->getNumArgs() == 0) {
                    key.path.push_back(MutexKey::PathStep::make_index(ptr_offset));
                    ptr_offset = 0;
                    expr = obj;
                    continue;
                }
                if (md->getIdentifier() && md->getName() == "back" && mce->getNumArgs() == 0) {
                    int64_t extent = 0;
                    if (!obj || !get_std_array_extent(obj->getType(), extent) || extent <= 0) {
                        return {};
                    }
                    int64_t total = 0;
                    if (__builtin_add_overflow(extent - 1, ptr_offset, &total)) return {};
                    key.path.push_back(MutexKey::PathStep::make_index(total));
                    ptr_offset = 0;
                    expr = obj;
                    continue;
                }
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const FunctionDecl* fn = call->getDirectCallee();
                fn && fn->getIdentifier() && fn->getName() == "get" &&
                is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                const CXXRecordDecl* rd =
                    call->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
                if (is_std_array_record(rd)) {
                    const TemplateArgumentList* targs = fn->getTemplateSpecializationArgs();
                    if (!targs || targs->size() < 1 ||
                        (*targs)[0].getKind() != TemplateArgument::Integral) {
                        return {};
                    }
                    const llvm::APSInt val = (*targs)[0].getAsIntegral();
                    int64_t idx = 0;
                    if (val.isSigned()) {
                        if (!val.isSignedIntN(64)) return {};
                        idx = val.getExtValue();
                    } else {
                        if (!val.isIntN(63)) return {};
                        idx = static_cast<int64_t>(val.getZExtValue());
                    }
                    int64_t total = 0;
                    if (__builtin_add_overflow(idx, ptr_offset, &total)) return {};
                    key.path.push_back(MutexKey::PathStep::make_index(total));
                    ptr_offset = 0;
                    expr = call->getArg(0);
                    continue;
                }
            }
            if (expr_mutex_ptrs) {
                if (auto it = expr_mutex_ptrs->find(call); it != expr_mutex_ptrs->end()) {
                    if (out_is_rec) *out_is_rec = *out_is_rec || it->second.is_recursive;
                    if (merge_resolved(it->second.key)) return key;
                    return {};
                }
            }
        }

        break;
    }

    if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(expr)) {
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
            const VarDecl* canon = vd->getCanonicalDecl();
            if (state) {
                const VarDecl* alias_key = resolve_local_mutex_ptr_var_decl(vd);
                if (!alias_key) alias_key = canon;
                if (auto it = state->ptr_aliases.find(alias_key);
                    it != state->ptr_aliases.end()) {
                    if (out_is_rec) *out_is_rec = *out_is_rec || it->second.is_recursive;
                    if (merge_resolved(it->second.key)) return key;
                    return {};
                }
            }
            if (reject_null_ptr && vd->getType()->isPointerType() && vd->hasLocalStorage() &&
                !isa<ParmVarDecl>(vd)) {
                if (const Expr* init = vd->getInit()) {
                    const Expr* sinit = strip_wrappers(init);
                    if (isa_and_nonnull<CXXNullPtrLiteralExpr>(sinit) ||
                        isa_and_nonnull<IntegerLiteral>(sinit) ||
                        isa_and_nonnull<GNUNullExpr>(sinit)) {
                        return {};
                    }
                }
            }
            if (!isa<ParmVarDecl>(vd)) {
                if (const Expr* init = vd->getAnyInitializer()) {
                    const bool is_ref_alias = vd->getType()->isReferenceType();
                    const bool is_const_ptr_alias =
                        vd->getType()->isPointerType() &&
                        (vd->getType().isConstQualified() ||
                         (mutated_ptrs && vd->hasLocalStorage() && !mutated_ptrs->count(canon)));
                    if ((is_ref_alias || is_const_ptr_alias) && visited.insert(canon).second) {
                        MutexKey resolved = extract_mutex_key_impl(
                            ctx, init, mutated_ptrs, state, expr_mutex_ptrs, reject_null_ptr,
                            out_is_rec, visited, depth + 1);
                        visited.erase(canon);
                        if (resolved.is_valid()) {
                            if (merge_resolved(std::move(resolved))) return key;
                            return {};
                        }
                    }
                }
            }
            flush_ptr_offset();
            key.base_var = canon;
            return key;
        }
        return {};
    }
    if (isa_and_nonnull<CXXThisExpr>(expr)) {
        flush_ptr_offset();
        key.base_this = true;
        return key;
    }
    return {};
}

MutexKey extract_mutex_key(const ASTContext& ctx,
                           const Expr* expr,
                           const llvm::DenseSet<const VarDecl*>* mutated_ptrs = nullptr) {
    llvm::SmallPtrSet<const VarDecl*, 8> visited;
    return extract_mutex_key_impl(ctx, expr, mutated_ptrs, /*state=*/nullptr,
                                  /*expr_mutex_ptrs=*/nullptr, /*reject_null_ptr=*/false,
                                  /*out_is_rec=*/nullptr, visited, /*depth=*/0);
}

bool extract_mutex_ptr(
    const ASTContext& ctx,
    const Expr* expr,
    const MutexCfgState& state,
    const llvm::DenseMap<const CallExpr*, AdoptedMutex>& expr_mutex_ptrs,
    const llvm::DenseSet<const VarDecl*>* mutated_ptrs,
    AdoptedMutex& out) {
    while (expr) {
        if (const auto* ewc = dyn_cast<ExprWithCleanups>(expr)) {
            expr = ewc->getSubExpr();
            continue;
        }
        if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
            expr = bte->getSubExpr();
            continue;
        }
        if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(expr)) {
            expr = mte->getSubExpr();
            continue;
        }
        if (const auto* p = dyn_cast<ParenExpr>(expr)) {
            expr = p->getSubExpr();
            continue;
        }
        if (const auto* ice = dyn_cast<ImplicitCastExpr>(expr)) {
            if (ice->getCastKind() == CK_ArrayToPointerDecay) break;
            expr = ice->getSubExpr();
            continue;
        }
        if (const auto* cc = dyn_cast<CXXConstCastExpr>(expr)) {
            expr = cc->getSubExpr();
            continue;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(expr)) {
            if (bo->getOpcode() == BO_Assign || bo->getOpcode() == BO_Comma) {
                expr = bo->getRHS();
                continue;
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const FunctionDecl* fn = call->getDirectCallee();
                fn && fn->getIdentifier() &&
                (fn->getName() == "move" || fn->getName() == "forward") &&
                is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                expr = call->getArg(0);
                continue;
            }
        }
        break;
    }
    if (!expr) return false;
    bool is_rec = false;
    const bool is_mutex_or_ptr =
        is_std_mutex_type(expr->getType(), is_rec) ||
        is_std_mutex_ptr_type(expr->getType(), is_rec);
    if (!is_mutex_or_ptr) return false;

    llvm::SmallPtrSet<const VarDecl*, 8> visited;
    MutexKey key = extract_mutex_key_impl(ctx, expr, mutated_ptrs, &state, &expr_mutex_ptrs,
                                          /*reject_null_ptr=*/true, &is_rec, visited, /*depth=*/0);
    auto has_mutated_ptr_base = [&](const MutexKey& k) {
        return k.base_var && k.base_var->getType()->isPointerType() && mutated_ptrs &&
               mutated_ptrs->count(k.base_var);
    };
    if (key.is_valid() && !has_mutated_ptr_base(key)) {
        out = AdoptedMutex{std::move(key), is_rec};
        return true;
    }
    return false;
}

const VarDecl* extract_guard_var(const Expr* e,
                                 const llvm::DenseSet<const VarDecl*>* mutated_ptrs = nullptr,
                                 unsigned depth = 0,
                                 const ASTContext* ctx = nullptr) {
    if (!e || depth > 16) return nullptr;
    while (e) {
        e = strip_wrappers(e);
        if (!e) return nullptr;
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref) {
                e = uo->getSubExpr();
                continue;
            }
        }
        if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(ctx, e);
            assign.call && assign.lhs && assign.call->isLValue() &&
            (is_unique_or_shared_lock_record(assign.lhs_record) ||
             (assign.method && assign.method->isMoveAssignmentOperator()))) {
            const CXXRecordDecl* ret_rd =
                assign.call->getType().getNonReferenceType()->getAsCXXRecordDecl();
            if (ret_rd && assign.lhs_record &&
                ret_rd->getCanonicalDecl() == assign.lhs_record->getCanonicalDecl()) {
                e = assign.lhs;
                continue;
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const FunctionDecl* fn = call->getDirectCallee();
                fn && fn->getIdentifier() && fn->getName() == "addressof" &&
                is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                e = call->getArg(0);
                continue;
            }
        }
        break;
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
            const VarDecl* canon = vd->getCanonicalDecl();
            if (!isa<ParmVarDecl>(vd)) {
                if (const Expr* init = vd->getAnyInitializer()) {
                    const bool is_ref_alias =
                        vd->getType()->isReferenceType() && !is_lifetime_extended_local_ref(vd);
                    const bool is_ptr_alias =
                        vd->getType()->isPointerType() &&
                        (vd->getType().isConstQualified() ||
                         (mutated_ptrs && vd->hasLocalStorage() && !mutated_ptrs->count(canon)));
                    if (is_ref_alias || is_ptr_alias) {
                        if (const VarDecl* resolved =
                                extract_guard_var(init, mutated_ptrs, depth + 1, ctx)) {
                            return resolved;
                        }
                        if (is_ref_alias) return nullptr;
                    }
                }
            }
            if (vd->getType()->isPointerType()) return nullptr;
            return canon;
        }
    }
    return nullptr;
}

const VarDecl* extract_moved_guard_var(
    const Expr* e,
    const llvm::DenseSet<const VarDecl*>* mutated_ptrs = nullptr,
    const ASTContext* ctx = nullptr) {
    while (e) {
        e = strip_wrappers(e);
        if (!e) return nullptr;
        if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
            e = fce->getSubExpr();
            continue;
        }
        if (const auto* ece = dyn_cast<ExplicitCastExpr>(e);
            ece && ece->getCastKind() == CK_NoOp) {
            e = ece->getSubExpr();
            continue;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const FunctionDecl* fn = call->getDirectCallee();
                fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
                call->getNumArgs() == 1) {
                const llvm::StringRef name = fn->getName();
                if (name == "move" || (name == "forward" && call->isXValue())) {
                    e = call->getArg(0);
                    continue;
                }
            }
        }
        if (const VarDecl* vd = extract_guard_var(e, mutated_ptrs, /*depth=*/0, ctx)) {
            return vd;
        }
        break;
    }
    return nullptr;
}

const VarDecl* extract_member_guard_impl(
    const ASTContext& ctx,
    const Expr* expr,
    const llvm::DenseSet<const VarDecl*>* mutated_ptrs,
    bool unwrap_move,
    llvm::SmallPtrSetImpl<const VarDecl*>& visited,
    unsigned depth,
    llvm::SmallVectorImpl<GuardSubobjectPath::Step>& rev_steps,
    int64_t& ptr_offset,
    bool& dynamic_ptr_offset,
    bool& saw_dynamic_index) {
    if (!expr || depth > 16) return nullptr;

    auto unwrap_keep_decay = [&ctx, unwrap_move](const Expr* e) -> const Expr* {
        while (e) {
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
                continue;
            }
            if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                e = bte->getSubExpr();
                continue;
            }
            if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
                continue;
            }
            if (const auto* p = dyn_cast<ParenExpr>(e)) {
                e = p->getSubExpr();
                continue;
            }
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
                if (ice->getCastKind() == CK_ArrayToPointerDecay) break;
                e = ice->getSubExpr();
                continue;
            }
            if (const auto* cc = dyn_cast<CXXConstCastExpr>(e)) {
                e = cc->getSubExpr();
                continue;
            }
            if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e);
                fce && (unwrap_move || fce->getCastKind() == CK_NoOp)) {
                e = fce->getSubExpr();
                continue;
            }
            if (const auto* ece = dyn_cast<ExplicitCastExpr>(e);
                ece && ece->getCastKind() == CK_NoOp) {
                e = ece->getSubExpr();
                continue;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
                if (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref) {
                    e = uo->getSubExpr();
                    continue;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e);
                bo && bo->getOpcode() == BO_Comma) {
                e = bo->getRHS();
                continue;
            }
            if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, e);
                assign.call && assign.lhs && assign.call->isLValue() &&
                (is_unique_or_shared_lock_record(assign.lhs_record) ||
                 (assign.method && assign.method->isMoveAssignmentOperator()))) {
                const CXXRecordDecl* ret_rd =
                    assign.call->getType().getNonReferenceType()->getAsCXXRecordDecl();
                if (ret_rd && assign.lhs_record &&
                    ret_rd->getCanonicalDecl() == assign.lhs_record->getCanonicalDecl()) {
                    e = assign.lhs;
                    continue;
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
                    call->getNumArgs() == 1) {
                    const llvm::StringRef name = fn->getName();
                    if (name == "addressof" ||
                        (unwrap_move && (name == "move" || name == "forward"))) {
                        e = call->getArg(0);
                        continue;
                    }
                }
            }
            break;
        }
        return e;
    };

    while (expr) {
        expr = unwrap_keep_decay(expr);
        if (!expr) return nullptr;

        if (const auto* ice = dyn_cast<ImplicitCastExpr>(expr);
            ice && ice->getCastKind() == CK_ArrayToPointerDecay) {
            if (dynamic_ptr_offset) {
                dynamic_ptr_offset = false;
                ptr_offset = 0;
            } else {
                rev_steps.push_back(GuardSubobjectPath::Step::make_index(ptr_offset));
                ptr_offset = 0;
            }
            expr = ice->getSubExpr();
            continue;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(expr)) {
            int64_t idx = 0;
            const bool const_idx = extract_constant_index(ctx, ase->getIdx(), idx);
            const Expr* base = unwrap_keep_decay(ase->getBase());
            if (!base) return nullptr;
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(base);
                ice && ice->getCastKind() == CK_ArrayToPointerDecay) {
                if (const_idx && !dynamic_ptr_offset) {
                    int64_t total = 0;
                    if (__builtin_add_overflow(idx, ptr_offset, &total)) return nullptr;
                    rev_steps.push_back(GuardSubobjectPath::Step::make_index(total));
                } else {
                    rev_steps.clear();
                    saw_dynamic_index = true;
                }
                dynamic_ptr_offset = false;
                ptr_offset = 0;
                expr = ice->getSubExpr();
                continue;
            }
            if (const_idx && !dynamic_ptr_offset) {
                int64_t next_off = 0;
                if (__builtin_add_overflow(ptr_offset, idx, &next_off)) return nullptr;
                ptr_offset = next_off;
            } else {
                rev_steps.clear();
                saw_dynamic_index = true;
                dynamic_ptr_offset = true;
                ptr_offset = 0;
            }
            expr = base;
            continue;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(expr);
            bo && bo->getType()->isPointerType()) {
            if (bo->getOpcode() == BO_Add) {
                const Expr* ptr_side = nullptr;
                const Expr* int_side = nullptr;
                if (bo->getLHS()->getType()->isPointerType() &&
                    bo->getRHS()->getType()->isIntegerType()) {
                    ptr_side = bo->getLHS();
                    int_side = bo->getRHS();
                } else if (bo->getRHS()->getType()->isPointerType() &&
                           bo->getLHS()->getType()->isIntegerType()) {
                    ptr_side = bo->getRHS();
                    int_side = bo->getLHS();
                }
                if (ptr_side && int_side) {
                    int64_t delta = 0;
                    if (extract_constant_index(ctx, int_side, delta) && !dynamic_ptr_offset) {
                        int64_t next_off = 0;
                        if (__builtin_add_overflow(ptr_offset, delta, &next_off)) return nullptr;
                        ptr_offset = next_off;
                    } else {
                        rev_steps.clear();
                        saw_dynamic_index = true;
                        dynamic_ptr_offset = true;
                        ptr_offset = 0;
                    }
                    expr = ptr_side;
                    continue;
                }
            } else if (bo->getOpcode() == BO_Sub &&
                       bo->getLHS()->getType()->isPointerType() &&
                       bo->getRHS()->getType()->isIntegerType()) {
                int64_t delta = 0;
                if (extract_constant_index(ctx, bo->getRHS(), delta) && !dynamic_ptr_offset) {
                    int64_t next_off = 0;
                    if (__builtin_sub_overflow(ptr_offset, delta, &next_off)) return nullptr;
                    ptr_offset = next_off;
                } else {
                    rev_steps.clear();
                    saw_dynamic_index = true;
                    dynamic_ptr_offset = true;
                    ptr_offset = 0;
                }
                expr = bo->getLHS();
                continue;
            }
        }

        if (const auto* me = dyn_cast<MemberExpr>(expr)) {
            const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
            if (!fd) return nullptr;
            if (ptr_offset != 0 || dynamic_ptr_offset) return nullptr;
            if (!is_std_array_record(dyn_cast<CXXRecordDecl>(fd->getParent()))) {
                rev_steps.push_back(GuardSubobjectPath::Step::make_field(fd->getCanonicalDecl()));
            }
            expr = me->getBase();
            continue;
        }

        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Subscript && op->getNumArgs() == 2) {
            const CXXRecordDecl* rd =
                op->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
            if (is_std_array_record(rd)) {
                int64_t idx = 0;
                if (extract_constant_index(ctx, op->getArg(1), idx) && !dynamic_ptr_offset) {
                    int64_t total = 0;
                    if (__builtin_add_overflow(idx, ptr_offset, &total)) return nullptr;
                    rev_steps.push_back(GuardSubobjectPath::Step::make_index(total));
                } else {
                    rev_steps.clear();
                    saw_dynamic_index = true;
                }
                dynamic_ptr_offset = false;
                ptr_offset = 0;
                expr = op->getArg(0);
                continue;
            }
        }

        if (const auto* mce = dyn_cast<CXXMemberCallExpr>(expr)) {
            const CXXMethodDecl* md = mce->getMethodDecl();
            if (md && is_std_array_record(md->getParent())) {
                const Expr* obj = mce->getImplicitObjectArgument();
                if ((md->getOverloadedOperator() == OO_Subscript ||
                     (md->getIdentifier() && md->getName() == "at")) &&
                    mce->getNumArgs() == 1) {
                    int64_t idx = 0;
                    if (extract_constant_index(ctx, mce->getArg(0), idx) && !dynamic_ptr_offset) {
                        int64_t total = 0;
                        if (__builtin_add_overflow(idx, ptr_offset, &total)) return nullptr;
                        rev_steps.push_back(GuardSubobjectPath::Step::make_index(total));
                    } else {
                        rev_steps.clear();
                        saw_dynamic_index = true;
                    }
                    dynamic_ptr_offset = false;
                    ptr_offset = 0;
                    expr = obj;
                    continue;
                }
                if (md->getIdentifier() &&
                    (md->getName() == "front" || md->getName() == "data") &&
                    mce->getNumArgs() == 0) {
                    if (dynamic_ptr_offset) {
                        dynamic_ptr_offset = false;
                        ptr_offset = 0;
                    } else {
                        rev_steps.push_back(GuardSubobjectPath::Step::make_index(ptr_offset));
                        ptr_offset = 0;
                    }
                    expr = obj;
                    continue;
                }
                if (md->getIdentifier() && md->getName() == "back" && mce->getNumArgs() == 0) {
                    int64_t extent = 0;
                    if (!obj || !get_std_array_extent(obj->getType(), extent) || extent <= 0) {
                        return nullptr;
                    }
                    if (dynamic_ptr_offset) {
                        rev_steps.clear();
                        saw_dynamic_index = true;
                        dynamic_ptr_offset = false;
                        ptr_offset = 0;
                    } else {
                        int64_t total = 0;
                        if (__builtin_add_overflow(extent - 1, ptr_offset, &total)) return nullptr;
                        rev_steps.push_back(GuardSubobjectPath::Step::make_index(total));
                        ptr_offset = 0;
                    }
                    expr = obj;
                    continue;
                }
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const FunctionDecl* fn = call->getDirectCallee();
                fn && fn->getIdentifier() && fn->getName() == "get" &&
                is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                const CXXRecordDecl* rd =
                    call->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
                if (is_std_array_record(rd)) {
                    const TemplateArgumentList* targs = fn->getTemplateSpecializationArgs();
                    if (!targs || targs->size() < 1 ||
                        (*targs)[0].getKind() != TemplateArgument::Integral) {
                        return nullptr;
                    }
                    const llvm::APSInt val = (*targs)[0].getAsIntegral();
                    int64_t idx = 0;
                    if (val.isSigned()) {
                        if (!val.isSignedIntN(64)) return nullptr;
                        idx = val.getExtValue();
                    } else {
                        if (!val.isIntN(63)) return nullptr;
                        idx = static_cast<int64_t>(val.getZExtValue());
                    }
                    if (dynamic_ptr_offset) {
                        rev_steps.clear();
                        saw_dynamic_index = true;
                        dynamic_ptr_offset = false;
                        ptr_offset = 0;
                    } else {
                        int64_t total = 0;
                        if (__builtin_add_overflow(idx, ptr_offset, &total)) return nullptr;
                        rev_steps.push_back(GuardSubobjectPath::Step::make_index(total));
                        ptr_offset = 0;
                    }
                    expr = call->getArg(0);
                    continue;
                }
            }
        }

        break;
    }

    if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(expr)) {
        if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl())) {
            if (const Expr* binding = bd->getBinding()) {
                return extract_member_guard_impl(ctx, binding, mutated_ptrs, unwrap_move, visited,
                                                 depth + 1, rev_steps, ptr_offset,
                                                 dynamic_ptr_offset, saw_dynamic_index);
            }
            return nullptr;
        }
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
            const VarDecl* canon = vd->getCanonicalDecl();
            if (!isa<ParmVarDecl>(vd)) {
                if (const Expr* init = vd->getAnyInitializer()) {
                    const bool is_ref_alias =
                        vd->getType()->isReferenceType() && !is_lifetime_extended_local_ref(vd);
                    const bool is_ptr_alias =
                        vd->getType()->isPointerType() &&
                        (vd->getType().isConstQualified() ||
                         (mutated_ptrs && vd->hasLocalStorage() && !mutated_ptrs->count(canon)));
                    if ((is_ref_alias || is_ptr_alias) && visited.insert(canon).second) {
                        const VarDecl* resolved = extract_member_guard_impl(
                            ctx, init, mutated_ptrs, unwrap_move, visited, depth + 1, rev_steps,
                            ptr_offset, dynamic_ptr_offset, saw_dynamic_index);
                        visited.erase(canon);
                        return resolved;
                    }
                }
            }
            if (vd->getType()->isPointerType() || ptr_offset != 0 || dynamic_ptr_offset) {
                return nullptr;
            }
            return canon;
        }
    }
    return nullptr;
}

MemberGuardRef extract_member_guard(
    const ASTContext& ctx,
    const Expr* e,
    const llvm::DenseSet<const VarDecl*>* mutated_ptrs = nullptr,
    bool unwrap_move = false) {
    if (!e) return {};
    llvm::SmallPtrSet<const VarDecl*, 8> visited;
    llvm::SmallVector<GuardSubobjectPath::Step, 4> rev_steps;
    int64_t ptr_offset = 0;
    bool dynamic_ptr_offset = false;
    bool saw_dynamic_index = false;
    const VarDecl* owner = extract_member_guard_impl(
        ctx, e, mutated_ptrs, unwrap_move, visited, /*depth=*/0, rev_steps, ptr_offset,
        dynamic_ptr_offset, saw_dynamic_index);
    if (!owner) return {};
    if (rev_steps.empty() && !saw_dynamic_index) return {};
    GuardSubobjectPath path;
    for (auto it = rev_steps.rbegin(); it != rev_steps.rend(); ++it) {
        path.steps.push_back(*it);
    }
    return MemberGuardRef{owner, std::move(path), saw_dynamic_index};
}

GuardCtorKind classify_lock_guard_ctor(
    const ASTContext& ctx,
    const CXXConstructExpr* ctor,
    const MutexCfgState& state,
    const llvm::DenseMap<const CallExpr*, AdoptedMutex>& expr_mutex_ptrs,
    const llvm::DenseSet<const VarDecl*>* mutated_ptrs,
    llvm::SmallVectorImpl<ClassifiedGuardTarget>& out) {
    if (!ctor) return GuardCtorKind::None;
    const CXXConstructorDecl* cd = ctor->getConstructor();
    if (!cd || !is_std_lock_guard_record(cd->getParent())) return GuardCtorKind::None;
    if (cd->isCopyOrMoveConstructor() || ctor->getNumArgs() == 0) return GuardCtorKind::None;
    const bool ctor_is_shared = is_std_record_named(cd->getParent(), "shared_lock");

    bool has_adopt = false;
    bool has_defer = false;
    bool has_try = false;
    for (const Expr* a : ctor->arguments()) {
        if (!a) continue;
        bool is_adopt = false;
        bool is_defer = false;
        bool is_try = false;
        if (is_lock_tag_type(a->getType(), is_adopt, is_defer, is_try)) {
            has_adopt |= is_adopt;
            has_defer |= is_defer;
            has_try |= is_try;
        }
    }

    for (const Expr* a : ctor->arguments()) {
        if (!a) continue;
        bool is_adopt = false;
        bool is_defer = false;
        bool is_try = false;
        if (is_lock_tag_type(a->getType(), is_adopt, is_defer, is_try)) {
            continue;
        }
        const CXXRecordDecl* ard = a->getType().getNonReferenceType()->getAsCXXRecordDecl();
        bool is_rec = false;
        if (is_std_mutex_record(ard, is_rec)) {
            AdoptedMutex resolved;
            if (extract_mutex_ptr(ctx, a, state, expr_mutex_ptrs, mutated_ptrs, resolved)) {
                resolved.is_recursive = resolved.is_recursive || is_rec;
                out.push_back(ClassifiedGuardTarget{
                    std::move(resolved.key), resolved.is_recursive, ctor_is_shared,
                    /*is_multi_target_inner=*/false, WrappedGuardRef{}});
            } else {
                MutexKey key = extract_mutex_key(ctx, a, mutated_ptrs);
                if (key.is_valid()) {
                    out.push_back(ClassifiedGuardTarget{
                        std::move(key), is_rec, ctor_is_shared,
                        /*is_multi_target_inner=*/false, WrappedGuardRef{}});
                }
            }
        } else if (is_unique_or_shared_lock_record(ard)) {
            const VarDecl* inner_vd = extract_guard_var(a, mutated_ptrs);
            const MemberGuardRef inner_mref =
                inner_vd ? MemberGuardRef{} : extract_member_guard(ctx, a, mutated_ptrs);
            const VarDecl* lookup_var =
                inner_vd ? inner_vd : (inner_mref.is_exact() ? inner_mref.owner_var : nullptr);
            const GuardSubobjectPath lookup_path =
                inner_vd ? GuardSubobjectPath{} : inner_mref.path;
            if (lookup_var) {
                if (auto it = state.adopted_guards.find(lookup_var);
                    it != state.adopted_guards.end()) {
                    unsigned matched_count = 0;
                    for (const auto& [key, target] : it->second.targets) {
                        if (!lookup_path.empty() && target.owner_path != lookup_path) continue;
                        ++matched_count;
                    }
                    const bool is_multi = matched_count > 1;
                    for (const auto& [key, target] : it->second.targets) {
                        if (!lookup_path.empty() && target.owner_path != lookup_path) continue;
                        out.push_back(ClassifiedGuardTarget{
                            key, target.is_recursive, target.is_shared, is_multi,
                            WrappedGuardRef{lookup_var, lookup_path}});
                    }
                }
            }
        }
    }

    if (out.empty()) return GuardCtorKind::None;
    if (has_try) return GuardCtorKind::TryToLock;
    if (has_adopt) return GuardCtorKind::Adopt;
    if (has_defer) return GuardCtorKind::Defer;
    // unique_lock / shared_lock(mutex, timeout_duration / timeout_time) is a timed try-lock.
    if (is_unique_or_shared_lock_record(cd->getParent()) && ctor->getNumArgs() != 1) {
        return GuardCtorKind::TryToLock;
    }
    return GuardCtorKind::Acquire;
}

const CXXConstructExpr* unwrap_lock_guard_init_ctor(
    const Expr* e,
    llvm::DenseSet<const CXXConstructExpr*>* record_ctors = nullptr) {
    while (e) {
        e = strip_wrappers(e);
        if (!e) return nullptr;
        if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
            e = fce->getSubExpr();
            continue;
        }
        if (const auto* ece = dyn_cast<ExplicitCastExpr>(e);
            ece && ece->getCastKind() == CK_NoOp) {
            e = ece->getSubExpr();
            continue;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e); bo && bo->getOpcode() == BO_Comma) {
            e = bo->getRHS();
            continue;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (!cd || !is_std_lock_guard_record(cd->getParent())) return nullptr;
            if (record_ctors) record_ctors->insert(ctor);
            if (cd->isCopyOrMoveConstructor() && ctor->getNumArgs() == 1) {
                const Expr* inner = strip_wrappers(ctor->getArg(0));
                if (isa_and_nonnull<CXXConstructExpr>(inner) ||
                    isa_and_nonnull<CXXFunctionalCastExpr>(inner)) {
                    e = inner;
                    continue;
                }
            }
            return ctor;
        }
        break;
    }
    return nullptr;
}

bool is_std_exchange_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 2) return false;
    const FunctionDecl* callee = call->getDirectCallee();
    return callee && callee->getIdentifier() && callee->getName() == "exchange" &&
           is_in_std_namespace(callee->getDeclContext());
}

const CXXBindTemporaryExpr* extract_temp_guard_bte(const Expr* e, bool unwrap_move = false) {
    while (e) {
        if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) return bte;
        if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
            e = ewc->getSubExpr();
        } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
            e = mte->getSubExpr();
        } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
            e = p->getSubExpr();
        } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
            e = ice->getSubExpr();
        } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
            e = fce->getSubExpr();
        } else if (unwrap_move) {
            if (const auto* ece = dyn_cast<ExplicitCastExpr>(e);
                ece && ece->getCastKind() == CK_NoOp) {
                e = ece->getSubExpr();
                continue;
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
                    call->getNumArgs() == 1 &&
                    (fn->getName() == "move" ||
                     (fn->getName() == "forward" && call->isXValue()))) {
                    e = call->getArg(0);
                    continue;
                }
            }
            break;
        } else {
            break;
        }
    }
    return nullptr;
}

TempGuardTarget extract_temp_member_guard(const ASTContext& ctx, const Expr* e) {
    llvm::SmallVector<GuardSubobjectPath::Step, 4> rev_steps;
    unsigned depth = 0;
    while (e && depth++ <= 16) {
        if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
            if (rev_steps.empty()) return TempGuardTarget{bte, GuardSubobjectPath{}};
            GuardSubobjectPath path;
            path.steps.assign(rev_steps.rbegin(), rev_steps.rend());
            return TempGuardTarget{bte, std::move(path)};
        }
        if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
            e = ewc->getSubExpr();
        } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
            e = mte->getSubExpr();
        } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
            e = p->getSubExpr();
        } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
            e = ice->getSubExpr();
        } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
            e = fce->getSubExpr();
        } else if (const auto* me = dyn_cast<MemberExpr>(e); me && !me->isArrow()) {
            const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
            if (!fd) return {};
            rev_steps.push_back(GuardSubobjectPath::Step::make_field(fd->getCanonicalDecl()));
            e = me->getBase();
        } else if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            int64_t idx = 0;
            if (!extract_constant_index(ctx, ase->getIdx(), idx)) return {};
            rev_steps.push_back(GuardSubobjectPath::Step::make_index(idx));
            e = ase->getBase();
        } else {
            return {};
        }
    }
    return {};
}

bool is_ptr_or_ref_wrapper_type(QualType ty) {
    if (ty.isNull()) return false;
    ty = ty.getNonReferenceType();
    return ty->isPointerType() ||
           get_std_template_first_type_arg(ty, "reference_wrapper").has_value();
}

class MutexOpDetector : public RecursiveASTVisitor<MutexOpDetector> {
    const ASTContext& ctx;
    bool found = false;
    llvm::DenseSet<const VarDecl*> mutated_ptrs;
    llvm::SmallPtrSet<const FieldDecl*, 8> active_default_inits;
    llvm::SmallPtrSet<const VarDecl*, 8> active_default_args;

    void mark_if_ptr_var(const Expr* e) {
        e = strip_wrappers(e);
        if (!e) return;
        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
                vd && is_ptr_or_ref_wrapper_type(vd->getType())) {
                mutated_ptrs.insert(vd->getCanonicalDecl());
            }
        }
    }

public:
    explicit MutexOpDetector(const ASTContext& ctx) : ctx(ctx) {}
    bool TraverseLambdaExpr(LambdaExpr* le) {
        if (!le) return true;
        // A pointer or reference_wrapper variable captured by reference in a
        // nested lambda may be mutated.
        for (const LambdaCapture& cap : le->captures()) {
            if (cap.getCaptureKind() == LCK_ByRef && cap.capturesVariable()) {
                if (const auto* vd = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                    if (is_ptr_or_ref_wrapper_type(vd->getType())) {
                        mutated_ptrs.insert(vd->getCanonicalDecl());
                    } else if (vd->getType()->isLValueReferenceType() &&
                               !vd->getType().getNonReferenceType().isConstQualified() &&
                               vd->hasInit()) {
                        mark_if_ptr_var(vd->getInit());
                    }
                }
            }
        }
        // Capture initializers execute in the enclosing function when the closure
        // is constructed; traverse them while skipping the uninvoked lambda body.
        for (Expr* init : le->capture_inits()) {
            if (init && !TraverseStmt(init)) return false;
        }
        return true;
    }
    bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
    bool TraverseInitListExpr(InitListExpr* ile) {
        if (!ile) return true;
        InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
        if (!sem) sem = ile;
        for (Expr* init : sem->inits()) {
            if (init && !TraverseStmt(init)) return false;
        }
        if (sem->hasArrayFiller()) {
            if (Expr* filler = sem->getArrayFiller()) {
                if (!TraverseStmt(filler)) return false;
            }
        }
        return true;
    }
    bool TraverseCXXParenListInitExpr(CXXParenListInitExpr* plie) {
        if (!plie) return true;
        for (Expr* init : plie->getInitExprs()) {
            if (init && !TraverseStmt(init)) return false;
        }
        if (Expr* filler = plie->getArrayFiller()) {
            if (!TraverseStmt(filler)) return false;
        }
        return true;
    }
    bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
        if (!die || !die->getExpr()) return true;
        const FieldDecl* fd = die->getField();
        if (fd && !active_default_inits.insert(fd->getCanonicalDecl()).second) return true;
        const bool cont = TraverseStmt(const_cast<Expr*>(die->getExpr()));
        if (fd) active_default_inits.erase(fd->getCanonicalDecl());
        return cont;
    }
    bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* dae) {
        if (!dae || !dae->getExpr()) return true;
        const ParmVarDecl* param = dae->getParam();
        if (param && !active_default_args.insert(param->getCanonicalDecl()).second) return true;
        const bool cont = TraverseStmt(const_cast<Expr*>(dae->getExpr()));
        if (param) active_default_args.erase(param->getCanonicalDecl());
        return cont;
    }

    // Skip unevaluated operands (sizeof, alignof, noexcept, decltype, typeof,
    // requires-expressions, static_assert, and non-polymorphic typeid).
    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
    bool TraverseCXXTypeidExpr(CXXTypeidExpr* te) {
        if (!te || !te->isPotentiallyEvaluated() || te->isTypeOperand()) return true;
        return TraverseStmt(te->getExprOperand());
    }
    bool TraverseRequiresExpr(RequiresExpr*) { return true; }
    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
    bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
    bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
    bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }
    bool TraverseStaticAssertDecl(StaticAssertDecl*) { return true; }

    // Skip discarded `if constexpr` branches and compile-time-only `if consteval` branches.
    bool TraverseIfStmt(IfStmt* s) {
        if (!s) return true;
        if (s->isConsteval()) {
            Stmt* active_branch = s->isNegatedConsteval() ? s->getThen() : s->getElse();
            return active_branch ? TraverseStmt(active_branch) : true;
        }
        if (s->isConstexpr()) {
            if (std::optional<Stmt*> non_discarded = s->getNondiscardedCase(ctx)) {
                if (Stmt* init = s->getInit()) {
                    if (!TraverseStmt(init)) return false;
                }
                if (DeclStmt* cond_var = s->getConditionVariableDeclStmt()) {
                    if (!TraverseStmt(cond_var)) return false;
                }
                if (*non_discarded) {
                    if (!TraverseStmt(*non_discarded)) return false;
                }
                return true;
            }
        }
        return RecursiveASTVisitor<MutexOpDetector>::TraverseIfStmt(s);
    }

    bool VisitVarDecl(const VarDecl* vd) {
        if (!vd || !vd->hasInit()) return true;
        if (vd->getType()->isLValueReferenceType() &&
            !vd->getType().getNonReferenceType().isConstQualified()) {
            mark_if_ptr_var(vd->getInit());
        }
        return true;
    }

    bool VisitBinaryOperator(const BinaryOperator* bo) {
        if (bo && bo->isAssignmentOp()) {
            mark_if_ptr_var(bo->getLHS());
        }
        return true;
    }

    bool VisitUnaryOperator(const UnaryOperator* uo) {
        if (uo && (uo->isIncrementDecrementOp() || uo->getOpcode() == UO_AddrOf)) {
            mark_if_ptr_var(uo->getSubExpr());
        }
        return true;
    }

    bool VisitCallExpr(const CallExpr* call) {
        if (!call) return true;
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
            op && op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
            mark_if_ptr_var(op->getArg(0));
        }
        const FunctionDecl* callee = call->getDirectCallee();
        if (callee && callee->getIdentifier() &&
            is_in_std_namespace(callee->getDeclContext())) {
            const llvm::StringRef fname = callee->getName();
            if (fname == "addressof" && call->getNumArgs() == 1) {
                mark_if_ptr_var(call->getArg(0));
                return true;
            }
            if ((fname == "lock" || fname == "try_lock") && call->getNumArgs() >= 2) {
                for (const Expr* a : call->arguments()) {
                    if (!a) continue;
                    bool is_rec = false;
                    if (is_std_mutex_type(a->getType(), is_rec) ||
                        is_unique_or_shared_lock_type(a->getType())) {
                        found = true;
                        break;
                    }
                }
                return true;
            }
            if ((fname == "invoke" || fname == "invoke_r") && call->getNumArgs() >= 2) {
                if (const CXXMethodDecl* md = resolve_definite_const_method(ctx, call->getArg(0));
                    md && md->getIdentifier()) {
                    bool is_rec = false;
                    const llvm::StringRef mname = md->getName();
                    if (is_std_mutex_record(md->getParent(), is_rec) &&
                        is_std_mutex_op_method_name(mname)) {
                        if (is_std_mutex_acquire_method_name(mname)) {
                            found = true;
                        }
                        return true;
                    }
                }
            }
        }
        if (callee) {
            const unsigned arg_offset = call_expr_param_arg_offset(call, callee);
            for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                const unsigned param_idx = i - arg_offset;
                if (param_idx >= callee->getNumParams()) break;
                QualType pty = callee->getParamDecl(param_idx)->getType();
                if (pty->isLValueReferenceType() &&
                    !pty.getNonReferenceType().isConstQualified()) {
                    mark_if_ptr_var(call->getArg(i));
                }
            }
        } else {
            const FunctionProtoType* fpt = nullptr;
            if (const Expr* ce = call->getCallee()) {
                QualType cty = ce->getType().getNonReferenceType();
                if (cty->isPointerType()) cty = cty->getPointeeType();
                fpt = cty->getAs<FunctionProtoType>();
            }
            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                if (!fpt || i >= fpt->getNumParams() ||
                    (fpt->getParamType(i)->isLValueReferenceType() &&
                     !fpt->getParamType(i).getNonReferenceType().isConstQualified())) {
                    mark_if_ptr_var(call->getArg(i));
                }
            }
        }
        return true;
    }

    bool VisitCXXConstructExpr(const CXXConstructExpr* ctor) {
        if (!ctor) return true;
        const CXXConstructorDecl* cd = ctor->getConstructor();
        if (cd) {
            if (is_std_lock_guard_record(cd->getParent()) &&
                !cd->isCopyOrMoveConstructor() && ctor->getNumArgs() > 0) {
                found = true;
            }
            for (unsigned i = 0; i < ctor->getNumArgs() && i < cd->getNumParams(); ++i) {
                QualType pty = cd->getParamDecl(i)->getType();
                if (pty->isLValueReferenceType() &&
                    !pty.getNonReferenceType().isConstQualified()) {
                    mark_if_ptr_var(ctor->getArg(i));
                }
            }
        }
        return true;
    }

    bool VisitCXXMemberCallExpr(const CXXMemberCallExpr* call) {
        const CXXMethodDecl* md = resolve_definite_member_call_method(ctx, call);
        if (!md) return true;
        if (!md->isConst() && is_std_record_named(md->getParent(), "reference_wrapper")) {
            mark_if_ptr_var(get_member_call_receiver(call));
        }
        if (!md->getIdentifier()) return true;
        if (!is_std_mutex_acquire_method_name(md->getName())) {
            return true;
        }
        bool is_rec = false;
        if (is_std_mutex_record(md->getParent(), is_rec)) {
            found = true;
        }
        return true;
    }

    bool has_mutex_op() const { return found; }
    const llvm::DenseSet<const VarDecl*>& get_mutated_ptrs() const { return mutated_ptrs; }
};

bool resolve_mutex_method_on_receiver(
    const ASTContext& ctx,
    const CXXMethodDecl* md,
    const Expr* receiver,
    const MutexCfgState& state,
    const llvm::DenseMap<const CallExpr*, AdoptedMutex>& expr_mutex_ptrs,
    const llvm::DenseSet<const VarDecl*>* mutated_ptrs,
    llvm::StringRef& method_name,
    MutexKey& key,
    bool& is_recursive) {
    if (!md || !md->getIdentifier() || !receiver) return false;
    if (!is_std_mutex_record(md->getParent(), is_recursive)) return false;
    const llvm::StringRef name = md->getName();
    if (!is_std_mutex_op_method_name(name)) return false;
    AdoptedMutex resolved;
    if (extract_mutex_ptr(ctx, receiver, state, expr_mutex_ptrs, mutated_ptrs, resolved)) {
        key = std::move(resolved.key);
        is_recursive = is_recursive || resolved.is_recursive;
        method_name = name;
        return true;
    }
    key = extract_mutex_key(ctx, receiver, mutated_ptrs);
    if (!key.is_valid()) return false;
    method_name = name;
    return true;
}

bool is_mutex_member_call(
    const ASTContext& ctx,
    const CXXMemberCallExpr* call,
    const MutexCfgState& state,
    const llvm::DenseMap<const CallExpr*, AdoptedMutex>& expr_mutex_ptrs,
    const llvm::DenseSet<const VarDecl*>* mutated_ptrs,
    llvm::StringRef& method_name,
    MutexKey& key,
    bool& is_recursive) {
    if (!call) return false;
    const CXXMethodDecl* md = resolve_definite_member_call_method(ctx, call);
    const Expr* receiver = get_member_call_receiver(call);
    return resolve_mutex_method_on_receiver(ctx, md, receiver, state, expr_mutex_ptrs,
                                            mutated_ptrs, method_name, key, is_recursive);
}

bool extract_signed_int_constant(const Expr* e, int64_t& val) {
    e = strip_wrappers(e);
    if (!e) return false;
    bool neg = false;
    if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
        if (uo->getOpcode() == UO_Minus) {
            neg = true;
            e = strip_wrappers(uo->getSubExpr());
        } else if (uo->getOpcode() == UO_Plus) {
            e = strip_wrappers(uo->getSubExpr());
        }
    }
    const auto* il = dyn_cast_or_null<IntegerLiteral>(e);
    if (!il) return false;
    const llvm::APInt v = il->getValue();
    if (v.getActiveBits() > 62) return false;
    const int64_t raw = static_cast<int64_t>(v.getZExtValue());
    val = neg ? -raw : raw;
    return true;
}

bool extract_try_lock_guard(
    const Expr* cond,
    const MutexCfgState& state,
    const llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
    TryLockGuard& out,
    bool allow_int_result = false) {
    cond = strip_wrappers(cond);
    if (!cond) return false;
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(cond)) {
        return extract_try_lock_guard(die->getExpr(), state, expr_guards, out, allow_int_result);
    }
    if (const auto* ece = dyn_cast<ExplicitCastExpr>(cond)) {
        if (ece->getType()->isBooleanType()) {
            return extract_try_lock_guard(ece->getSubExpr(), state, expr_guards, out,
                                          /*allow_int_result=*/false);
        }
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(cond)) {
        if (uo->getOpcode() == UO_LNot) {
            if (extract_try_lock_guard(uo->getSubExpr(), state, expr_guards, out,
                                       /*allow_int_result=*/false)) {
                out.true_means_locked = !out.true_means_locked;
                return true;
            }
            return false;
        }
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(cond);
        bo && (bo->getOpcode() == BO_EQ || bo->getOpcode() == BO_NE ||
               bo->getOpcode() == BO_LT || bo->getOpcode() == BO_LE ||
               bo->getOpcode() == BO_GT || bo->getOpcode() == BO_GE)) {
        const Expr* lhs = strip_wrappers(bo->getLHS());
        const Expr* rhs = strip_wrappers(bo->getRHS());
        if (bo->getOpcode() == BO_EQ || bo->getOpcode() == BO_NE) {
            const CXXBoolLiteralExpr* bl = dyn_cast_or_null<CXXBoolLiteralExpr>(rhs);
            const Expr* sub = lhs;
            if (!bl) {
                bl = dyn_cast_or_null<CXXBoolLiteralExpr>(lhs);
                sub = rhs;
            }
            if (bl && extract_try_lock_guard(sub, state, expr_guards, out,
                                             /*allow_int_result=*/false)) {
                const bool invert = (bo->getOpcode() == BO_EQ) ? !bl->getValue() : bl->getValue();
                if (invert) out.true_means_locked = !out.true_means_locked;
                return true;
            }
        }
        int64_t k = 0;
        const Expr* sub = nullptr;
        BinaryOperatorKind op = bo->getOpcode();
        if (extract_signed_int_constant(rhs, k)) {
            sub = lhs;
        } else if (extract_signed_int_constant(lhs, k)) {
            sub = rhs;
            if (op == BO_LT) op = BO_GT;
            else if (op == BO_LE) op = BO_GE;
            else if (op == BO_GT) op = BO_LT;
            else if (op == BO_GE) op = BO_LE;
        }
        if (sub && extract_try_lock_guard(sub, state, expr_guards, out,
                                          /*allow_int_result=*/true) &&
            out.is_int_result) {
            if ((op == BO_EQ && k == -1) || (op == BO_LT && k == 0) ||
                (op == BO_LE && k == -1)) {
                out.is_int_result = false;
                out.true_means_locked = true;
                return true;
            }
            if ((op == BO_NE && k == -1) || (op == BO_GE && k == 0) ||
                (op == BO_GT && k == -1)) {
                out.is_int_result = false;
                out.true_means_locked = false;
                return true;
            }
        }
    }
    if (const auto* call = dyn_cast<CallExpr>(cond)) {
        auto it = expr_guards.find(call);
        if (it != expr_guards.end() && (allow_int_result || !it->second.is_int_result)) {
            out = it->second;
            return true;
        }
        return false;
    }
    if (const BoolGuardTarget target = resolve_bool_guard_target(cond, /*allow_lval_to_rval=*/true);
        target.is_valid()) {
        if (target.var) {
            auto it = state.bool_guards.find(target.var);
            if (it != state.bool_guards.end() && (allow_int_result || !it->second.is_int_result)) {
                out = it->second;
                return true;
            }
        } else if (target.field) {
            auto it = state.field_bool_guards.find(target.field);
            if (it != state.field_bool_guards.end() &&
                (allow_int_result || !it->second.is_int_result)) {
                out = it->second;
                return true;
            }
        }
    }
    return false;
}

// ---------------------------------------------------------------------------
// Check (a): CFG reaching-constructions helpers for std::thread::detach()
// ---------------------------------------------------------------------------

struct ThreadCfgState {
    bool initialized = false;
    std::map<ThreadSlotKey, llvm::SmallPtrSet<const CXXConstructExpr*, 4>> var_ctors;
    std::map<const CallExpr*, llvm::SmallPtrSet<const CXXConstructExpr*, 4>> expr_ctors;

    bool join_from(const ThreadCfgState& other) {
        if (!other.initialized) return false;
        if (!initialized) {
            *this = other;
            return true;
        }
        bool changed = false;
        for (const auto& [k, ctors] : other.var_ctors) {
            if (ctors.empty()) continue;
            auto& dst = var_ctors[k];
            for (const CXXConstructExpr* c : ctors) {
                if (dst.insert(c).second) {
                    changed = true;
                }
            }
        }
        for (const auto& [ce, ctors] : other.expr_ctors) {
            if (ctors.empty()) continue;
            auto& dst = expr_ctors[ce];
            for (const CXXConstructExpr* c : ctors) {
                if (dst.insert(c).second) {
                    changed = true;
                }
            }
        }
        return changed;
    }
};

struct ThreadRhsInfo {
    llvm::SmallPtrSet<const CXXConstructExpr*, 4> ctors;
    llvm::SmallVector<ThreadSlotKey, 2> definite_keys;
};

void record_thread_rhs_ctors(const ASTContext& ctx,
                             const Expr* e,
                             llvm::DenseSet<const CXXConstructExpr*>& out,
                             unsigned depth = 0) {
    if (!e || depth > 16) return;
    const Expr* ref_inner = nullptr;
    if (is_std_ref_or_cref_call(e, ref_inner) && ref_inner) {
        record_thread_rhs_ctors(ctx, ref_inner, out, depth + 1);
        return;
    }
    e = strip_wrappers(e);
    if (!e) return;
    if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
        record_thread_rhs_ctors(ctx, fce->getSubExpr(), out, depth + 1);
        return;
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
        if (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref) {
            record_thread_rhs_ctors(ctx, uo->getSubExpr(), out, depth + 1);
        }
        return;
    }
    if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, e);
        assign.call && is_std_thread_record(assign.lhs_record)) {
        record_thread_rhs_ctors(ctx, assign.rhs, out, depth + 1);
        return;
    }
    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
        const CXXMethodDecl* md = mce->getMethodDecl();
        if (md && is_std_record_named(md->getParent(), "reference_wrapper") &&
            ((md->getIdentifier() && md->getName() == "get") || isa<CXXConversionDecl>(md))) {
            record_thread_rhs_ctors(ctx, mce->getImplicitObjectArgument(), out, depth + 1);
            return;
        }
    }
    if (const auto* call = dyn_cast<CallExpr>(e)) {
        if (const FunctionDecl* fn = call->getDirectCallee();
            fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext())) {
            const llvm::StringRef name = fn->getName();
            if ((name == "move" || name == "forward" || name == "addressof") &&
                call->getNumArgs() == 1) {
                record_thread_rhs_ctors(ctx, call->getArg(0), out, depth + 1);
            } else if (name == "exchange" && call->getNumArgs() == 2 &&
                       is_std_thread_type(call->getArg(0)->getType())) {
                record_thread_rhs_ctors(ctx, call->getArg(1), out, depth + 1);
            }
        }
        return;
    }
    if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
        record_thread_rhs_ctors(ctx, co->getTrueExpr(), out, depth + 1);
        record_thread_rhs_ctors(ctx, co->getFalseExpr(), out, depth + 1);
        return;
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
        if (bo->getOpcode() == BO_Comma) {
            record_thread_rhs_ctors(ctx, bo->getRHS(), out, depth + 1);
        }
        return;
    }
    if (const auto* ile = dyn_cast<InitListExpr>(e)) {
        const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
        if (sem && is_tracked_rw_type(sem->getType()) && sem->getNumInits() == 1) {
            record_thread_rhs_ctors(ctx, sem->getInit(0), out, depth + 1);
        }
        return;
    }
    if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
        const CXXConstructorDecl* cd = ctor->getConstructor();
        if (!cd) return;
        if (is_std_record_named(cd->getParent(), "reference_wrapper") && ctor->getNumArgs() >= 1) {
            record_thread_rhs_ctors(ctx, ctor->getArg(0), out, depth + 1);
            return;
        }
        if (!is_std_thread_record(cd->getParent())) return;
        out.insert(ctor);
        if (cd->isCopyOrMoveConstructor() && ctor->getNumArgs() == 1) {
            record_thread_rhs_ctors(ctx, ctor->getArg(0), out, depth + 1);
        }
    }
}

void extract_thread_rhs(const ASTContext& ctx,
                        const Expr* e,
                        const ThreadCfgState& state,
                        ThreadRhsInfo& out,
                        bool is_conditional = false,
                        unsigned depth = 0) {
    if (!e || depth > 16) return;
    const Expr* orig_e = e;
    const Expr* ref_inner = nullptr;
    if (is_std_ref_or_cref_call(e, ref_inner) && ref_inner) {
        extract_thread_rhs(ctx, ref_inner, state, out, is_conditional, depth + 1);
        return;
    }
    e = strip_wrappers(e);
    if (!e) return;
    if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
        extract_thread_rhs(ctx, fce->getSubExpr(), state, out, is_conditional, depth + 1);
        return;
    }
    if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, e);
        assign.call && assign.lhs && is_std_thread_record(assign.lhs_record)) {
        extract_thread_rhs(ctx, assign.lhs, state, out, is_conditional, depth + 1);
        return;
    }
    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
        const CXXMethodDecl* md = mce->getMethodDecl();
        if (md && is_std_record_named(md->getParent(), "reference_wrapper") &&
            ((md->getIdentifier() && md->getName() == "get") || isa<CXXConversionDecl>(md))) {
            extract_thread_rhs(ctx, mce->getImplicitObjectArgument(), state, out, is_conditional,
                               depth + 1);
            return;
        }
    }
    if (const auto* call = dyn_cast<CallExpr>(e)) {
        if (const FunctionDecl* fn = call->getDirectCallee();
            fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext())) {
            const llvm::StringRef name = fn->getName();
            if ((name == "move" || name == "forward" || name == "addressof") &&
                call->getNumArgs() == 1) {
                extract_thread_rhs(ctx, call->getArg(0), state, out, is_conditional, depth + 1);
                return;
            }
            if (name == "exchange" && call->getNumArgs() == 2 &&
                is_std_thread_type(call->getArg(0)->getType())) {
                if (auto it = state.expr_ctors.find(call); it != state.expr_ctors.end()) {
                    for (const CXXConstructExpr* c : it->second) {
                        out.ctors.insert(c);
                    }
                }
                return;
            }
        }
    }
    if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
        extract_thread_rhs(ctx, co->getTrueExpr(), state, out, /*is_conditional=*/true, depth + 1);
        extract_thread_rhs(ctx, co->getFalseExpr(), state, out, /*is_conditional=*/true, depth + 1);
        return;
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(e); bo && bo->getOpcode() == BO_Comma) {
        extract_thread_rhs(ctx, bo->getRHS(), state, out, is_conditional, depth + 1);
        return;
    }
    if (const auto* ile = dyn_cast<InitListExpr>(e)) {
        const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
        if (sem && is_tracked_rw_type(sem->getType()) && sem->getNumInits() == 1) {
            extract_thread_rhs(ctx, sem->getInit(0), state, out, is_conditional, depth + 1);
        }
        return;
    }
    if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
        const CXXConstructorDecl* cd = ctor->getConstructor();
        if (!cd) return;
        if (is_std_record_named(cd->getParent(), "reference_wrapper") && ctor->getNumArgs() >= 1) {
            extract_thread_rhs(ctx, ctor->getArg(0), state, out, is_conditional, depth + 1);
            return;
        }
        if (!is_std_thread_record(cd->getParent())) return;
        if (cd->isCopyOrMoveConstructor() && ctor->getNumArgs() == 1) {
            extract_thread_rhs(ctx, ctor->getArg(0), state, out, is_conditional, depth + 1);
        } else if (ctor->getNumArgs() > 0) {
            out.ctors.insert(ctor);
        }
        return;
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
            vd && !isa<ParmVarDecl>(vd) && vd->hasInit()) {
            const QualType vty = vd->getType();
            if (vty->isReferenceType() && is_std_thread_type(vty)) {
                extract_thread_rhs(ctx, vd->getInit(), state, out, is_conditional, depth + 1);
                return;
            }
            if ((vd->isConstexpr() || vty.isConstQualified()) &&
                !vty.isVolatileQualified() && is_tracked_rw_type(vty)) {
                extract_thread_rhs(ctx, vd->getInit(), state, out, is_conditional, depth + 1);
                return;
            }
        }
    }
    ThreadSlotKey key = extract_thread_key(ctx, orig_e);
    if (key.is_valid()) {
        if (key.is_exact()) {
            if (auto it = state.var_ctors.find(key); it != state.var_ctors.end()) {
                for (const CXXConstructExpr* c : it->second) {
                    out.ctors.insert(c);
                }
            }
            for (const auto& [k, ctors] : state.var_ctors) {
                if (k.has_wildcard && key.unifies_with(k)) {
                    for (const CXXConstructExpr* c : ctors) {
                        out.ctors.insert(c);
                    }
                }
            }
            if (!is_conditional) {
                out.definite_keys.push_back(std::move(key));
            }
        } else {
            for (const auto& [k, ctors] : state.var_ctors) {
                if (key.unifies_with(k)) {
                    for (const CXXConstructExpr* c : ctors) {
                        out.ctors.insert(c);
                    }
                }
            }
        }
        return;
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(e);
        uo && (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref)) {
        extract_thread_rhs(ctx, uo->getSubExpr(), state, out, is_conditional, depth + 1);
    }
}

ThreadSlotKey extract_thread_lhs_key(const ASTContext& ctx, const Expr* e, unsigned depth = 0) {
    if (!e || depth > 16) return {};
    const Expr* orig_e = e;
    const Expr* ref_inner = nullptr;
    if (is_std_ref_or_cref_call(e, ref_inner) && ref_inner) {
        return extract_thread_lhs_key(ctx, ref_inner, depth + 1);
    }
    e = strip_wrappers(e);
    if (!e) return {};
    if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
        return extract_thread_lhs_key(ctx, fce->getSubExpr(), depth + 1);
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
        if (bo->getOpcode() == BO_Comma) {
            return extract_thread_lhs_key(ctx, bo->getRHS(), depth + 1);
        }
    }
    if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, e);
        assign.call && assign.lhs && is_std_thread_record(assign.lhs_record)) {
        return extract_thread_lhs_key(ctx, assign.lhs, depth + 1);
    }
    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
        const CXXMethodDecl* md = mce->getMethodDecl();
        if (md && is_std_record_named(md->getParent(), "reference_wrapper") &&
            ((md->getIdentifier() && md->getName() == "get") || isa<CXXConversionDecl>(md))) {
            return extract_thread_lhs_key(ctx, mce->getImplicitObjectArgument(), depth + 1);
        }
    }
    if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
        const CXXConstructorDecl* cd = ctor->getConstructor();
        if (cd && is_std_record_named(cd->getParent(), "reference_wrapper") &&
            ctor->getNumArgs() >= 1) {
            return extract_thread_lhs_key(ctx, ctor->getArg(0), depth + 1);
        }
    }
    if (const auto* ile = dyn_cast<InitListExpr>(e)) {
        const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
        if (sem && is_tracked_rw_type(sem->getType()) && sem->getNumInits() == 1) {
            return extract_thread_lhs_key(ctx, sem->getInit(0), depth + 1);
        }
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
            vd && !isa<ParmVarDecl>(vd) && vd->hasInit()) {
            const QualType vty = vd->getType();
            if (vty->isReferenceType() && is_std_thread_type(vty)) {
                return extract_thread_lhs_key(ctx, vd->getInit(), depth + 1);
            }
            if ((vd->isConstexpr() || vty.isConstQualified()) &&
                !vty.isVolatileQualified() && is_tracked_rw_type(vty)) {
                return extract_thread_lhs_key(ctx, vd->getInit(), depth + 1);
            }
        }
    }
    return extract_thread_key(ctx, orig_e);
}

void collect_sub_stmts(const Stmt* s, llvm::DenseSet<const Stmt*>& out) {
    if (!s || !out.insert(s).second) return;
    for (const Stmt* child : s->children()) {
        if (child) collect_sub_stmts(child, out);
    }
}

void collect_unevaluated_stmts(const Stmt* s, llvm::DenseSet<const Stmt*>& out) {
    if (!s) return;
    if (const auto* le = dyn_cast<LambdaExpr>(s)) {
        for (const Expr* init : le->capture_inits()) {
            if (init) collect_unevaluated_stmts(init, out);
        }
        return;
    }
    if (isa<UnaryExprOrTypeTraitExpr>(s) || isa<CXXNoexceptExpr>(s) || isa<RequiresExpr>(s)) {
        collect_sub_stmts(s, out);
        return;
    }
    if (const auto* te = dyn_cast<CXXTypeidExpr>(s)) {
        if (!te->isPotentiallyEvaluated() || te->isTypeOperand()) {
            collect_sub_stmts(s, out);
            return;
        }
    }
    for (const Stmt* child : s->children()) {
        if (child) collect_unevaluated_stmts(child, out);
    }
}

void swap_thread_keys(ThreadCfgState& state, const ThreadSlotKey& k1, const ThreadSlotKey& k2) {
    auto collect_matching = [&](const ThreadSlotKey& pat) {
        llvm::SmallPtrSet<const CXXConstructExpr*, 4> out;
        for (const auto& [k, ctors] : state.var_ctors) {
            if (pat.unifies_with(k)) {
                for (const CXXConstructExpr* c : ctors) out.insert(c);
            }
        }
        return out;
    };
    if (k1.is_exact() && k2.is_exact()) {
        if (k1 == k2) return;
        llvm::SmallPtrSet<const CXXConstructExpr*, 4> v1 = collect_matching(k1);
        llvm::SmallPtrSet<const CXXConstructExpr*, 4> v2 = collect_matching(k2);
        state.var_ctors.erase(k1);
        state.var_ctors.erase(k2);
        if (!v2.empty()) state.var_ctors[k1] = std::move(v2);
        if (!v1.empty()) state.var_ctors[k2] = std::move(v1);
    } else if (k1.is_valid() && k2.is_valid()) {
        llvm::SmallPtrSet<const CXXConstructExpr*, 4> v1 = collect_matching(k1);
        llvm::SmallPtrSet<const CXXConstructExpr*, 4> v2 = collect_matching(k2);
        if (!v2.empty()) {
            auto& dst1 = state.var_ctors[k1];
            for (const CXXConstructExpr* c : v2) dst1.insert(c);
        }
        if (!v1.empty()) {
            auto& dst2 = state.var_ctors[k2];
            for (const CXXConstructExpr* c : v1) dst2.insert(c);
        }
    } else if (k1.is_exact()) {
        state.var_ctors.erase(k1);
    } else if (k2.is_exact()) {
        state.var_ctors.erase(k2);
    }
}

struct LambdaCaptureSlot {
    const FieldDecl* cap_field = nullptr;
    GuardSubobjectPath sub_path;

    bool operator==(const LambdaCaptureSlot& o) const {
        return cap_field == o.cap_field && sub_path == o.sub_path;
    }
    bool operator!=(const LambdaCaptureSlot& o) const { return !(*this == o); }
    bool operator<(const LambdaCaptureSlot& o) const {
        if (cap_field != o.cap_field) return cap_field < o.cap_field;
        return sub_path < o.sub_path;
    }
};

struct LambdaCallOpSummary {
    static constexpr uint8_t MayOwn = 1u << 0;
    static constexpr uint8_t MayUnlocked = 1u << 1;
    static constexpr uint8_t MayReleased = 1u << 2;
    static constexpr uint8_t MayDisassoc = 1u << 3;

    struct EntryEffect {
        uint8_t exit_bits = 0;
        uint8_t exit_on_true = 0;
        uint8_t exit_on_false = 0;
        bool may_blocking_lock = false;
        bool internal_double_lock = false;
    };

    struct FieldEffect {
        EntryEffect from_owns;
        EntryEffect from_not_owns;
    };

    std::map<LambdaCaptureSlot, FieldEffect> slot_effects;
    std::set<LambdaCaptureSlot> lock_slots;
    llvm::SmallVector<const FieldDecl*, 4> lock_capture_fields;
    llvm::DenseSet<const FieldDecl*> ref_capture_fields;
    bool exit_reachable = false;
    bool has_bool_return = false;
};

bool lambda_call_op_is_const_self(const CXXMethodDecl* md) {
    if (!md) return true;
    if (md->isConst()) return true;
    if (md->isExplicitObjectMemberFunction() && md->getNumParams() > 0) {
        return md->getParamDecl(0)->getType().getNonReferenceType().isConstQualified();
    }
    return false;
}

QualType get_lambda_capture_target_type(const FieldDecl* fd, bool& is_indirect_mutable) {
    is_indirect_mutable = false;
    if (!fd) return {};
    const QualType ty = fd->getType();
    if (ty->isLValueReferenceType()) {
        const QualType inner = ty.getNonReferenceType();
        if (!inner.isConstQualified()) {
            is_indirect_mutable = true;
            if (inner->isPointerType() && !inner->getPointeeType().isConstQualified()) {
                return inner->getPointeeType();
            }
            if (auto rw_inner = get_std_template_first_type_arg(inner, "reference_wrapper");
                rw_inner && !rw_inner->isConstQualified()) {
                return *rw_inner;
            }
            return inner;
        }
        if (inner->isPointerType() && !inner->getPointeeType().isConstQualified()) {
            is_indirect_mutable = true;
            return inner->getPointeeType();
        }
        if (auto rw_inner = get_std_template_first_type_arg(inner, "reference_wrapper");
            rw_inner && !rw_inner->isConstQualified()) {
            is_indirect_mutable = true;
            return *rw_inner;
        }
        return inner;
    }
    if (ty->isPointerType()) {
        if (!ty->getPointeeType().isConstQualified()) {
            is_indirect_mutable = true;
        }
        return ty->getPointeeType();
    }
    if (auto rw_inner = get_std_template_first_type_arg(ty, "reference_wrapper")) {
        if (!rw_inner->isConstQualified()) {
            is_indirect_mutable = true;
        }
        return *rw_inner;
    }
    return ty;
}

bool lambda_record_may_hold_indirect_capture(const CXXRecordDecl* lrd, unsigned depth = 0) {
    if (!lrd || !lrd->isLambda() || depth > 4) return false;
    llvm::DenseMap<const ValueDecl*, FieldDecl*> raw_captures;
    FieldDecl* this_field = nullptr;
    lrd->getCaptureFields(raw_captures, this_field);
    if (this_field) return true;
    for (const auto& [val_decl, field_decl] : raw_captures) {
        if (!field_decl) continue;
        bool is_ind = false;
        QualType target_ty = get_lambda_capture_target_type(field_decl, is_ind);
        if (is_ind) return true;
        if (const CXXRecordDecl* cap_rd = target_ty.getNonReferenceType()->getAsCXXRecordDecl();
            cap_rd && cap_rd->isLambda() &&
            lambda_record_may_hold_indirect_capture(cap_rd, depth + 1)) {
            return true;
        }
    }
    return false;
}

enum class RValueParamEffect : uint8_t {
    None,
    ConsumedAndFreed,
    MovedIntoThis,
};

RValueParamEffect analyze_rvalue_param_effect(
    ASTContext& ctx,
    const FunctionDecl* callee,
    unsigned param_idx,
    llvm::DenseMap<std::pair<const FunctionDecl*, unsigned>, RValueParamEffect>* cache = nullptr);

// Path-sensitive per-capture summary of how a lambda's call operator affects
// its mutable captured mutex guards (by-value captures when non-const, and
// non-const reference/pointer/reference_wrapper captures even when const) for
// both incoming ownership states (`from_owns` when the guard owns its mutex on
// entry, and `from_not_owns` when the guard starts deferred or unlocked).
LambdaCallOpSummary analyze_lambda_call_op_guard_effects(ASTContext& ctx,
                                                         const CXXMethodDecl* call_op,
                                                         unsigned depth = 0) {
    LambdaCallOpSummary summary;
    if (!call_op || depth > 4) return summary;
    const CXXRecordDecl* lambda_rd = call_op->getParent();
    if (!lambda_rd || !lambda_rd->isLambda()) return summary;
    const FunctionDecl* def = call_op->getDefinition();
    if (!def || !def->hasBody()) return summary;
    Stmt* body = def->getBody();
    if (!body) return summary;
    const bool const_self = lambda_call_op_is_const_self(call_op);
    const bool returns_bool =
        call_op->getReturnType().getNonReferenceType()->isBooleanType();

    llvm::DenseMap<const ValueDecl*, FieldDecl*> raw_captures;
    FieldDecl* this_field = nullptr;
    lambda_rd->getCaptureFields(raw_captures, this_field);
    llvm::DenseMap<const Decl*, const FieldDecl*> var_to_field;
    llvm::DenseSet<const FieldDecl*> mutable_fields;
    std::map<LambdaCaptureSlot, unsigned> slot_to_idx;
    llvm::SmallVector<LambdaCaptureSlot, 4> all_slots;
    std::set<LambdaCaptureSlot> lock_slots;

    auto ensure_slot = [&](const LambdaCaptureSlot& slot, bool is_lock) -> unsigned {
        auto [it, inserted] =
            slot_to_idx.try_emplace(slot, static_cast<unsigned>(all_slots.size()));
        if (inserted) {
            all_slots.push_back(slot);
        }
        if (is_lock) {
            lock_slots.insert(slot);
        }
        return it->second;
    };

    bool has_wrapper_lambda_capture = false;
    for (const auto& [val_decl, field_decl] : raw_captures) {
        if (!val_decl || !field_decl) continue;
        const FieldDecl* canon_fd = field_decl->getCanonicalDecl();
        var_to_field[val_decl->getCanonicalDecl()] = canon_fd;
        bool is_indirect_mutable = false;
        const QualType target_ty = get_lambda_capture_target_type(canon_fd, is_indirect_mutable);
        if (const CXXRecordDecl* cap_rd = target_ty.getNonReferenceType()->getAsCXXRecordDecl();
            cap_rd && cap_rd->isLambda() && lambda_record_may_hold_indirect_capture(cap_rd)) {
            has_wrapper_lambda_capture = true;
        }
        const bool is_by_val_mutable =
            !const_self && !is_indirect_mutable && !canon_fd->getType()->isReferenceType() &&
            !canon_fd->getType()->isPointerType() && !canon_fd->getType().isConstQualified() &&
            !get_std_template_first_type_arg(canon_fd->getType(), "reference_wrapper").has_value();
        if (!is_indirect_mutable && !is_by_val_mutable) continue;
        if (mutable_fields.insert(canon_fd).second) {
            if (is_indirect_mutable) {
                summary.ref_capture_fields.insert(canon_fd);
            }
            const bool is_direct_lock = is_unique_or_shared_lock_type(target_ty);
            ensure_slot(LambdaCaptureSlot{canon_fd, GuardSubobjectPath{}}, is_direct_lock);
            if (is_by_val_mutable && is_direct_lock) {
                summary.lock_capture_fields.push_back(canon_fd);
            }
        }
    }
    if (all_slots.empty() && !has_wrapper_lambda_capture) return summary;

    // Pre-scan the call operator body (skipping nested lambda bodies and
    // unevaluated operands) to detect mutated local pointers, escaped local
    // bool/int vars, any guard op, candidate subobject slots, nested lambda
    // invocations, and any `.release()` calls.
    struct PreScan : public RecursiveASTVisitor<PreScan> {
        struct NestedLambdaCall {
            const CXXMethodDecl* md = nullptr;
            const Expr* recv = nullptr;
        };

        const ASTContext& ctx;
        const llvm::DenseMap<const Decl*, const FieldDecl*>& var_to_field;
        bool returns_bool;
        llvm::DenseSet<const VarDecl*> mutated_ptrs;
        llvm::DenseSet<const VarDecl*> escaped_bool_vars;
        llvm::DenseSet<const FieldDecl*> addr_taken_fields;
        llvm::SmallVector<std::pair<const Expr*, bool>, 8> candidate_slot_exprs;
        llvm::SmallVector<const Expr*, 4> release_receivers;
        llvm::SmallVector<NestedLambdaCall, 4> nested_lambda_calls;
        bool has_guard_op = false;
        bool has_any_release = false;

        PreScan(const ASTContext& c,
                const llvm::DenseMap<const Decl*, const FieldDecl*>& v2f,
                bool ret_bool)
            : ctx(c), var_to_field(v2f), returns_bool(ret_bool) {}

        void record_addr_taken(const Expr* e, unsigned depth = 0) {
            if (!e || depth > 8) return;
            e = strip_wrappers(e);
            if (!e) return;
            if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
                if (auto it = var_to_field.find(dre->getDecl()->getCanonicalDecl());
                    it != var_to_field.end()) {
                    addr_taken_fields.insert(it->second);
                } else if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                    if (!isa<ParmVarDecl>(vd) && vd->getType()->isReferenceType() &&
                        vd->hasInit()) {
                        record_addr_taken(vd->getInit(), depth + 1);
                    } else if (vd->hasLocalStorage()) {
                        escaped_bool_vars.insert(vd->getCanonicalDecl());
                    }
                }
            } else if (const auto* me = dyn_cast<MemberExpr>(e)) {
                record_addr_taken(me->getBase(), depth + 1);
            }
        }

        void mark_ptr(const Expr* e) {
            e = strip_wrappers(e);
            if (!e) return;
            if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
                if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
                    vd && is_ptr_or_ref_wrapper_type(vd->getType())) {
                    mutated_ptrs.insert(vd->getCanonicalDecl());
                }
            }
        }

        void note_lock_expr(const Expr* e, bool unwrap_move) {
            if (e) candidate_slot_exprs.push_back({e, unwrap_move});
        }

        void inspect_lock_method(const CXXMethodDecl* md, const Expr* recv, const Expr* swap_arg) {
            if (!md || !is_unique_or_shared_lock_record(md->getParent())) return;
            const auto* conv = dyn_cast<CXXConversionDecl>(md);
            const bool is_bool_conv =
                conv && conv->getConversionType().getCanonicalType()->isBooleanType();
            if (is_bool_conv) {
                if (returns_bool) {
                    has_guard_op = true;
                    note_lock_expr(recv, false);
                }
                return;
            }
            if (md->getOverloadedOperator() == OO_Equal) {
                has_guard_op = true;
                note_lock_expr(recv, false);
                note_lock_expr(swap_arg, true);
                return;
            }
            if (!md->getIdentifier()) return;
            const llvm::StringRef name = md->getName();
            if (name == "owns_lock") {
                if (returns_bool) {
                    has_guard_op = true;
                    note_lock_expr(recv, false);
                }
                return;
            }
            if (!md->isConst()) {
                if (name == "unlock" || name == "release" || name == "swap" || name == "lock" ||
                    name == "try_lock" || name == "try_lock_for" || name == "try_lock_until") {
                    has_guard_op = true;
                    note_lock_expr(recv, false);
                    if (name == "swap") note_lock_expr(swap_arg, false);
                }
                if (name == "release") {
                    has_any_release = true;
                    release_receivers.push_back(recv);
                }
            }
        }

        void note_nested_lambda_call(const CXXMethodDecl* md, const Expr* recv) {
            if (!md || !md->getParent() || !md->getParent()->isLambda() ||
                md->getOverloadedOperator() != OO_Call) {
                return;
            }
            nested_lambda_calls.push_back(NestedLambdaCall{md, recv});
            has_guard_op = true;
        }

        bool TraverseLambdaExpr(LambdaExpr* le) {
            if (!le) return true;
            for (const LambdaCapture& cap : le->captures()) {
                if (cap.getCaptureKind() == LCK_ByRef && cap.capturesVariable()) {
                    if (const auto* vd = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                        if (is_ptr_or_ref_wrapper_type(vd->getType())) {
                            mutated_ptrs.insert(vd->getCanonicalDecl());
                        } else if (vd->getType()->isLValueReferenceType() &&
                                   !vd->getType().getNonReferenceType().isConstQualified() &&
                                   vd->hasInit()) {
                            mark_ptr(vd->getInit());
                        }
                    }
                }
            }
            for (Expr* init : le->capture_inits()) {
                if (init && !TraverseStmt(init)) return false;
            }
            return true;
        }
        bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseCXXTypeidExpr(CXXTypeidExpr* te) {
            if (!te || !te->isPotentiallyEvaluated() || te->isTypeOperand()) return true;
            return TraverseStmt(te->getExprOperand());
        }
        bool TraverseRequiresExpr(RequiresExpr*) { return true; }
        bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
        bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
        bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
        bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }
        bool TraverseStaticAssertDecl(StaticAssertDecl*) { return true; }
        bool TraverseIfStmt(IfStmt* s) {
            if (!s) return true;
            if (s->isConsteval()) {
                Stmt* active = s->isNegatedConsteval() ? s->getThen() : s->getElse();
                return active ? TraverseStmt(active) : true;
            }
            if (s->isConstexpr()) {
                if (std::optional<Stmt*> active = s->getNondiscardedCase(ctx)) {
                    if (Stmt* init = s->getInit()) {
                        if (!TraverseStmt(init)) return false;
                    }
                    if (DeclStmt* cond_var = s->getConditionVariableDeclStmt()) {
                        if (!TraverseStmt(cond_var)) return false;
                    }
                    return *active ? TraverseStmt(*active) : true;
                }
            }
            return RecursiveASTVisitor<PreScan>::TraverseIfStmt(s);
        }

        bool VisitVarDecl(const VarDecl* vd) {
            if (!vd || !vd->hasInit()) return true;
            if (vd->getType()->isLValueReferenceType() &&
                !vd->getType().getNonReferenceType().isConstQualified()) {
                mark_ptr(vd->getInit());
                record_addr_taken(vd->getInit());
            }
            return true;
        }
        bool VisitBinaryOperator(const BinaryOperator* bo) {
            if (bo && bo->isAssignmentOp()) mark_ptr(bo->getLHS());
            return true;
        }
        bool VisitUnaryOperator(const UnaryOperator* uo) {
            if (uo && (uo->isIncrementDecrementOp() || uo->getOpcode() == UO_AddrOf)) {
                mark_ptr(uo->getSubExpr());
            }
            if (uo && uo->getOpcode() == UO_AddrOf) {
                record_addr_taken(uo->getSubExpr());
            }
            return true;
        }
        bool VisitCXXMemberCallExpr(const CXXMemberCallExpr* mce) {
            const CXXMethodDecl* md = resolve_definite_member_call_method(ctx, mce);
            const Expr* recv = get_member_call_receiver(mce);
            if (md && !md->isConst() && is_std_record_named(md->getParent(), "reference_wrapper")) {
                mark_ptr(recv);
            }
            const Expr* swap_arg = mce->getNumArgs() == 1 ? mce->getArg(0) : nullptr;
            inspect_lock_method(md, recv, swap_arg);
            note_nested_lambda_call(md, recv);
            return true;
        }
        bool VisitCXXOperatorCallExpr(const CXXOperatorCallExpr* op) {
            if (op->getOperator() == OO_Equal && op->getNumArgs() >= 1) {
                mark_ptr(op->getArg(0));
            }
            if (op->getOperator() == OO_Equal && op->getNumArgs() == 2 &&
                is_unique_or_shared_lock_type(op->getArg(0)->getType())) {
                has_guard_op = true;
                note_lock_expr(op->getArg(0), false);
                note_lock_expr(op->getArg(1), true);
            } else if (op->getOperator() == OO_Call && op->getNumArgs() >= 1) {
                note_nested_lambda_call(dyn_cast_or_null<CXXMethodDecl>(op->getDirectCallee()),
                                        op->getArg(0));
            }
            return true;
        }
        bool VisitCXXConstructExpr(const CXXConstructExpr* ctor) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (cd) {
                if (cd->isMoveConstructor() &&
                    is_unique_or_shared_lock_record(cd->getParent())) {
                    has_guard_op = true;
                    if (ctor->getNumArgs() == 1) note_lock_expr(ctor->getArg(0), true);
                }
                for (unsigned i = 0; i < ctor->getNumArgs() && i < cd->getNumParams(); ++i) {
                    const QualType pty = cd->getParamDecl(i)->getType();
                    if (pty->isLValueReferenceType() &&
                        !pty.getNonReferenceType().isConstQualified()) {
                        mark_ptr(ctor->getArg(i));
                    }
                }
            }
            return true;
        }
        bool VisitCallExpr(const CallExpr* call) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (!callee) return true;
            if (callee->getIdentifier() && is_in_std_namespace(callee->getDeclContext())) {
                const llvm::StringRef name = callee->getName();
                if ((name == "swap" && call->getNumArgs() == 2 &&
                     is_unique_or_shared_lock_type(call->getArg(0)->getType())) ||
                    name == "lock" || name == "try_lock") {
                    has_guard_op = true;
                    for (const Expr* a : call->arguments()) note_lock_expr(a, false);
                    return true;
                }
                if (name == "exchange" && call->getNumArgs() == 2 &&
                    is_unique_or_shared_lock_type(call->getArg(0)->getType())) {
                    has_guard_op = true;
                    note_lock_expr(call->getArg(0), false);
                    note_lock_expr(call->getArg(1), true);
                    return true;
                }
                if ((name == "invoke" || name == "invoke_r") && call->getNumArgs() >= 1) {
                    if (call->getNumArgs() >= 2) {
                        if (const CXXMethodDecl* md =
                                resolve_definite_const_method(ctx, call->getArg(0))) {
                            if (!md->isConst() &&
                                is_std_record_named(md->getParent(), "reference_wrapper")) {
                                mark_ptr(call->getArg(1));
                            }
                            const Expr* swap_arg =
                                call->getNumArgs() >= 3 ? call->getArg(2) : nullptr;
                            inspect_lock_method(md, call->getArg(1), swap_arg);
                            note_nested_lambda_call(md, call->getArg(1));
                            return true;
                        }
                    }
                    const Expr* fn_arg = strip_wrappers(call->getArg(0));
                    const Expr* ref_inner = nullptr;
                    if (is_std_ref_or_cref_call(fn_arg, ref_inner) && ref_inner) {
                        fn_arg = strip_wrappers(ref_inner);
                    }
                    if (fn_arg) {
                        QualType fty = fn_arg->getType().getNonReferenceType();
                        if (auto rw_inner =
                                get_std_template_first_type_arg(fty, "reference_wrapper")) {
                            fty = rw_inner->getNonReferenceType();
                        }
                        if (const CXXRecordDecl* rd = fty->getAsCXXRecordDecl();
                            rd && rd->isLambda()) {
                            note_nested_lambda_call(resolve_invoked_record_call_op(ctx, call, rd),
                                                    call->getArg(0));
                        }
                    }
                    return true;
                }
                if (name == "addressof" && call->getNumArgs() == 1) {
                    mark_ptr(call->getArg(0));
                    record_addr_taken(call->getArg(0));
                    return true;
                }
                if (name == "ref" && call->getNumArgs() == 1) {
                    mark_ptr(call->getArg(0));
                    record_addr_taken(call->getArg(0));
                    return true;
                }
                if (name == "move" || name == "forward" || name == "as_const" || name == "cref") {
                    return true;
                }
            }
            const unsigned arg_offset = call_expr_param_arg_offset(call, callee);
            for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                const unsigned pidx = i - arg_offset;
                if (pidx >= callee->getNumParams()) break;
                const QualType pty = callee->getParamDecl(pidx)->getType();
                if (pty->isReferenceType() && !pty.getNonReferenceType().isConstQualified()) {
                    if (is_unique_or_shared_lock_type(pty)) {
                        has_guard_op = true;
                        note_lock_expr(call->getArg(i), true);
                    } else if (pty->isLValueReferenceType()) {
                        mark_ptr(call->getArg(i));
                        record_addr_taken(call->getArg(i));
                    }
                }
            }
            return true;
        }
    };

    PreScan pre(ctx, var_to_field, returns_bool);
    pre.TraverseStmt(body);
    if (!pre.has_guard_op) {
        summary.exit_reachable = true;
        summary.lock_slots = lock_slots;
        for (const LambdaCaptureSlot& slot : all_slots) {
            LambdaCallOpSummary::FieldEffect fe;
            fe.from_owns.exit_bits = LambdaCallOpSummary::MayOwn;
            fe.from_not_owns.exit_bits = LambdaCallOpSummary::MayUnlocked;
            summary.slot_effects[slot] = fe;
        }
        return summary;
    }

    struct ResolvedCaptureSlot {
        const FieldDecl* cap_field = nullptr;
        GuardSubobjectPath sub_path;
        bool is_opaque = false;

        bool valid() const { return cap_field != nullptr; }
    };

    auto resolve_capture_slot = [&](auto& self, const Expr* e, bool unwrap_move,
                                    unsigned rdepth) -> ResolvedCaptureSlot {
        if (!e || rdepth > 12) return {};
        while (e) {
            e = strip_wrappers(e);
            if (!e) return {};
            if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, e);
                assign.call && assign.lhs && assign.call->isLValue() &&
                is_unique_or_shared_lock_record(assign.lhs_record)) {
                e = assign.lhs;
                continue;
            }
            if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
                const CXXMethodDecl* m = mce->getMethodDecl();
                if (m && is_std_record_named(m->getParent(), "reference_wrapper")) {
                    const bool is_get = m->getIdentifier() && m->getName() == "get";
                    const bool is_conv = isa<CXXConversionDecl>(m);
                    if ((is_get || is_conv) && mce->getNumArgs() == 0) {
                        e = get_member_call_receiver(mce);
                        continue;
                    }
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
                    call->getNumArgs() == 1) {
                    const llvm::StringRef fname = fn->getName();
                    if (fname == "ref" || fname == "addressof" ||
                        (unwrap_move && (fname == "move" || fname == "forward"))) {
                        e = call->getArg(0);
                        continue;
                    }
                }
            }
            if (unwrap_move) {
                if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
                    e = fce->getSubExpr();
                    continue;
                }
            }
            break;
        }
        auto resolve_ptr_expr = [&](const Expr* pe) -> ResolvedCaptureSlot {
            pe = strip_wrappers(pe);
            if (!pe) return {};
            if (const auto* addr = dyn_cast<UnaryOperator>(pe);
                addr && addr->getOpcode() == UO_AddrOf) {
                return self(self, addr->getSubExpr(), false, rdepth + 1);
            }
            if (const auto* call = dyn_cast<CallExpr>(pe)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->getIdentifier() && fn->getName() == "addressof" &&
                    is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                    return self(self, call->getArg(0), false, rdepth + 1);
                }
            }
            if (const auto* p_dre = dyn_cast<DeclRefExpr>(pe)) {
                const ValueDecl* d = p_dre->getDecl();
                if (!d) return {};
                const Decl* canon = d->getCanonicalDecl();
                if (auto it = var_to_field.find(canon); it != var_to_field.end()) {
                    const auto* vd = dyn_cast<VarDecl>(d);
                    if (vd && pre.mutated_ptrs.count(vd->getCanonicalDecl())) return {};
                    return ResolvedCaptureSlot{it->second, GuardSubobjectPath{}, false};
                }
                if (const auto* p_vd = dyn_cast<VarDecl>(d);
                    p_vd && !isa<ParmVarDecl>(p_vd) && p_vd->hasInit()) {
                    if (p_vd->getType()->isReferenceType()) {
                        return self(self, p_vd->getInit(), false, rdepth + 1);
                    }
                    if (p_vd->getType()->isPointerType() &&
                        !pre.mutated_ptrs.count(p_vd->getCanonicalDecl())) {
                        return self(self, p_vd->getInit(), false, rdepth + 1);
                    }
                }
            }
            return {};
        };

        if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(e)) {
            const ValueDecl* d = dre->getDecl();
            if (!d) return {};
            const Decl* canon = d->getCanonicalDecl();
            if (auto it = var_to_field.find(canon); it != var_to_field.end()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (vd && is_ptr_or_ref_wrapper_type(vd->getType()) &&
                    pre.mutated_ptrs.count(vd->getCanonicalDecl())) {
                    return {};
                }
                return ResolvedCaptureSlot{it->second, GuardSubobjectPath{}, false};
            }
            if (const auto* vd = dyn_cast<VarDecl>(d);
                vd && !isa<ParmVarDecl>(vd) && vd->hasInit()) {
                if (vd->getType()->isReferenceType()) {
                    return self(self, vd->getInit(), unwrap_move, rdepth + 1);
                }
                if (vd->getType()->isPointerType() &&
                    !pre.mutated_ptrs.count(vd->getCanonicalDecl())) {
                    return resolve_ptr_expr(vd->getInit());
                }
                if (get_std_template_first_type_arg(vd->getType(), "reference_wrapper") &&
                    !pre.mutated_ptrs.count(vd->getCanonicalDecl())) {
                    return self(self, vd->getInit(), false, rdepth + 1);
                }
            }
            return {};
        }
        if (const auto* uo = dyn_cast_or_null<UnaryOperator>(e);
            uo && uo->getOpcode() == UO_AddrOf) {
            return self(self, uo->getSubExpr(), false, rdepth + 1);
        }
        if (const auto* uo = dyn_cast_or_null<UnaryOperator>(e);
            uo && uo->getOpcode() == UO_Deref) {
            return resolve_ptr_expr(uo->getSubExpr());
        }
        if (const auto* me = dyn_cast_or_null<MemberExpr>(e)) {
            ResolvedCaptureSlot base_slot =
                me->isArrow() ? resolve_ptr_expr(me->getBase())
                              : self(self, me->getBase(), false, rdepth + 1);
            if (!base_slot.valid()) return {};
            const auto* mfd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
            if (!mfd) {
                base_slot.is_opaque = true;
                base_slot.sub_path.clear();
                return base_slot;
            }
            if (!is_std_array_record(dyn_cast<CXXRecordDecl>(mfd->getParent()))) {
                if (!mfd->getType()->isReferenceType() && !base_slot.is_opaque) {
                    base_slot.sub_path = base_slot.sub_path.with_field(mfd->getCanonicalDecl());
                } else {
                    base_slot.is_opaque = true;
                    base_slot.sub_path.clear();
                }
            }
            return base_slot;
        }
        if (const auto* ase = dyn_cast_or_null<ArraySubscriptExpr>(e)) {
            const Expr* base_stripped = strip_wrappers(ase->getBase());
            const QualType base_ty =
                base_stripped ? base_stripped->getType().getNonReferenceType() : QualType();
            int64_t idx = 0;
            const bool has_const_idx = extract_constant_index(ctx, ase->getIdx(), idx);
            if (!base_ty.isNull() && base_ty->isPointerType()) {
                ResolvedCaptureSlot base_slot = resolve_ptr_expr(ase->getBase());
                if (!base_slot.valid()) return {};
                if (!has_const_idx || idx != 0) {
                    base_slot.is_opaque = true;
                    base_slot.sub_path.clear();
                }
                return base_slot;
            }
            ResolvedCaptureSlot base_slot = self(self, ase->getBase(), false, rdepth + 1);
            if (!base_slot.valid()) return {};
            if (has_const_idx && !base_slot.is_opaque) {
                base_slot.sub_path = base_slot.sub_path.with_index(idx);
            } else {
                base_slot.is_opaque = true;
                base_slot.sub_path.clear();
            }
            return base_slot;
        }
        if (const auto* op = dyn_cast_or_null<CXXOperatorCallExpr>(e);
            op && op->getOperator() == OO_Subscript && op->getNumArgs() == 2) {
            const CXXRecordDecl* rd =
                op->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
            if (is_std_array_record(rd)) {
                ResolvedCaptureSlot base_slot = self(self, op->getArg(0), false, rdepth + 1);
                if (!base_slot.valid()) return {};
                int64_t idx = 0;
                if (extract_constant_index(ctx, op->getArg(1), idx) && !base_slot.is_opaque) {
                    base_slot.sub_path = base_slot.sub_path.with_index(idx);
                } else {
                    base_slot.is_opaque = true;
                    base_slot.sub_path.clear();
                }
                return base_slot;
            }
        }
        if (const auto* mce = dyn_cast_or_null<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mce->getMethodDecl();
            if (md && is_std_array_record(md->getParent())) {
                const Expr* obj = get_member_call_receiver(mce);
                ResolvedCaptureSlot base_slot = self(self, obj, false, rdepth + 1);
                if (!base_slot.valid()) return {};
                if ((md->getOverloadedOperator() == OO_Subscript ||
                     (md->getIdentifier() && md->getName() == "at")) &&
                    mce->getNumArgs() == 1) {
                    int64_t idx = 0;
                    if (extract_constant_index(ctx, mce->getArg(0), idx) &&
                        !base_slot.is_opaque) {
                        base_slot.sub_path = base_slot.sub_path.with_index(idx);
                    } else {
                        base_slot.is_opaque = true;
                        base_slot.sub_path.clear();
                    }
                    return base_slot;
                }
                if (md->getIdentifier() && md->getName() == "front" && mce->getNumArgs() == 0) {
                    if (!base_slot.is_opaque) {
                        base_slot.sub_path = base_slot.sub_path.with_index(0);
                    }
                    return base_slot;
                }
                if (md->getIdentifier() && md->getName() == "back" && mce->getNumArgs() == 0) {
                    int64_t extent = 0;
                    if (obj && get_std_array_extent(obj->getType(), extent) && extent > 0 &&
                        !base_slot.is_opaque) {
                        base_slot.sub_path = base_slot.sub_path.with_index(extent - 1);
                    } else {
                        base_slot.is_opaque = true;
                        base_slot.sub_path.clear();
                    }
                    return base_slot;
                }
            }
        }
        if (const auto* call = dyn_cast_or_null<CallExpr>(e)) {
            if (const FunctionDecl* fn = call->getDirectCallee();
                fn && fn->getIdentifier() && fn->getName() == "get" &&
                is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                const CXXRecordDecl* rd =
                    call->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
                if (is_std_array_record(rd)) {
                    ResolvedCaptureSlot base_slot =
                        self(self, call->getArg(0), false, rdepth + 1);
                    if (!base_slot.valid()) return {};
                    const TemplateArgumentList* targs = fn->getTemplateSpecializationArgs();
                    if (targs && targs->size() >= 1 &&
                        (*targs)[0].getKind() == TemplateArgument::Integral &&
                        !base_slot.is_opaque) {
                        const llvm::APSInt val = (*targs)[0].getAsIntegral();
                        int64_t idx = 0;
                        bool ok = false;
                        if (val.isSigned() && val.isSignedIntN(64)) {
                            idx = val.getExtValue();
                            ok = true;
                        } else if (!val.isSigned() && val.isIntN(63)) {
                            idx = static_cast<int64_t>(val.getZExtValue());
                            ok = true;
                        }
                        if (ok) {
                            base_slot.sub_path = base_slot.sub_path.with_index(idx);
                            return base_slot;
                        }
                    }
                    base_slot.is_opaque = true;
                    base_slot.sub_path.clear();
                    return base_slot;
                }
            }
        }
        return {};
    };

    auto resolve_nested_capture_in_outer = [&](const LambdaCapture& icap) -> ResolvedCaptureSlot {
        if (!icap.capturesVariable()) return {};
        const ValueDecl* cap_val = icap.getCapturedVar();
        if (!cap_val) return {};
        const auto* cap_vd = dyn_cast<VarDecl>(cap_val);
        if (cap_vd && cap_vd->isInitCapture()) {
            return resolve_capture_slot(resolve_capture_slot, cap_vd->getInit(), false, 0);
        }
        if (auto it = var_to_field.find(cap_val->getCanonicalDecl()); it != var_to_field.end()) {
            if (cap_vd && is_ptr_or_ref_wrapper_type(cap_vd->getType()) &&
                pre.mutated_ptrs.count(cap_vd->getCanonicalDecl())) {
                return {};
            }
            return ResolvedCaptureSlot{it->second, GuardSubobjectPath{}, false};
        }
        if (cap_vd && !isa<ParmVarDecl>(cap_vd) && cap_vd->hasInit()) {
            if (cap_vd->getType()->isReferenceType() ||
                (is_ptr_or_ref_wrapper_type(cap_vd->getType()) &&
                 !pre.mutated_ptrs.count(cap_vd->getCanonicalDecl()))) {
                return resolve_capture_slot(resolve_capture_slot, cap_vd->getInit(), false, 0);
            }
        }
        return {};
    };

    // Register exact lock subobject slots discovered during PreScan.
    for (const auto& [cand_expr, unwrap_move] : pre.candidate_slot_exprs) {
        const ResolvedCaptureSlot rslot =
            resolve_capture_slot(resolve_capture_slot, cand_expr, unwrap_move, 0);
        if (rslot.valid() && !rslot.is_opaque && !rslot.sub_path.empty() &&
            mutable_fields.count(rslot.cap_field)) {
            const QualType ety = cand_expr->getType().getNonReferenceType();
            const QualType eff_ty = ety->isPointerType() ? ety->getPointeeType() : ety;
            if (is_unique_or_shared_lock_type(eff_ty)) {
                ensure_slot(LambdaCaptureSlot{rslot.cap_field, rslot.sub_path}, /*is_lock=*/true);
            }
        }
    }

    // Compute summaries for any nested lambda invocations and register mapped slots
    // (both external ref-captures and owned by-value slots on mutable nested lambdas
    // reached through a mutable capture of `outer`).
    llvm::DenseMap<const CXXMethodDecl*, LambdaCallOpSummary> nested_summaries;
    bool has_any_release = pre.has_any_release;
    if (depth < 4) {
        for (const PreScan::NestedLambdaCall& nc : pre.nested_lambda_calls) {
            const CXXMethodDecl* inner_md = nc.md;
            if (!inner_md) continue;
            const CXXMethodDecl* key_md = cast<CXXMethodDecl>(inner_md->getCanonicalDecl());
            auto [nit, inserted] = nested_summaries.try_emplace(key_md);
            if (inserted) {
                nit->second = analyze_lambda_call_op_guard_effects(ctx, inner_md, depth + 1);
            }
            const LambdaCallOpSummary& inner_sum = nit->second;
            if (!inner_sum.exit_reachable || inner_sum.slot_effects.empty()) continue;

            for (const auto& [islot, ife] : inner_sum.slot_effects) {
                if ((ife.from_owns.exit_bits | ife.from_not_owns.exit_bits) &
                    LambdaCallOpSummary::MayReleased) {
                    has_any_release = true;
                    break;
                }
            }

            if (inserted && !inner_sum.ref_capture_fields.empty()) {
                llvm::SmallVector<const CXXRecordDecl*, 2> inner_owner_rds;
                auto add_inner_owner = [&](const CXXRecordDecl* rd) {
                    if (!rd || !rd->isLambda()) return;
                    const CXXRecordDecl* canon_rd = rd->getCanonicalDecl();
                    if (std::find(inner_owner_rds.begin(), inner_owner_rds.end(), canon_rd) ==
                        inner_owner_rds.end()) {
                        inner_owner_rds.push_back(canon_rd);
                    }
                };
                add_inner_owner(inner_md->getParent());
                for (const auto& [islot, ife] : inner_sum.slot_effects) {
                    if (inner_sum.ref_capture_fields.count(islot.cap_field)) {
                        add_inner_owner(
                            dyn_cast_or_null<CXXRecordDecl>(islot.cap_field->getParent()));
                    }
                }

                for (const CXXRecordDecl* ird : inner_owner_rds) {
                    llvm::DenseMap<const ValueDecl*, FieldDecl*> inner_raw;
                    FieldDecl* inner_this = nullptr;
                    ird->getCaptureFields(inner_raw, inner_this);
                    for (const LambdaCapture& icap : ird->captures()) {
                        if (!icap.capturesVariable()) continue;
                        const FieldDecl* ifd = inner_raw.lookup(icap.getCapturedVar());
                        if (!ifd) continue;
                        const FieldDecl* canon_ifd = ifd->getCanonicalDecl();
                        if (!inner_sum.ref_capture_fields.count(canon_ifd)) continue;
                        const ResolvedCaptureSlot outer_base = resolve_nested_capture_in_outer(icap);
                        if (outer_base.valid()) {
                            if (outer_base.is_opaque ||
                                !mutable_fields.count(outer_base.cap_field)) {
                                continue;
                            }
                            for (const LambdaCaptureSlot& islot : inner_sum.lock_slots) {
                                if (islot.cap_field != canon_ifd) continue;
                                const GuardSubobjectPath combined =
                                    islot.sub_path.prepend(outer_base.sub_path);
                                ensure_slot(LambdaCaptureSlot{outer_base.cap_field, combined},
                                            /*is_lock=*/true);
                            }
                        } else {
                            // Transitive external ref-capture (e.g. `auto outer = [drop] { drop(); };`
                            // where `drop` captured enclosing `g` by reference).
                            mutable_fields.insert(canon_ifd);
                            summary.ref_capture_fields.insert(canon_ifd);
                            for (const auto& [islot, ife] : inner_sum.slot_effects) {
                                if (islot.cap_field != canon_ifd) continue;
                                ensure_slot(islot, inner_sum.lock_slots.count(islot) > 0);
                            }
                        }
                    }
                }
            }

            // Owned by-value captures of a mutable nested lambda invoked through a mutable
            // capture of `outer` (e.g., `auto outer = [&drop] { drop(); };` where `drop` owns
            // `[a = std::move(g)]() mutable { a.release(); }`).
            if (!lambda_call_op_is_const_self(inner_md) && nc.recv) {
                const ResolvedCaptureSlot recv_slot =
                    resolve_capture_slot(resolve_capture_slot, nc.recv, false, 0);
                if (recv_slot.valid() && !recv_slot.is_opaque &&
                    mutable_fields.count(recv_slot.cap_field)) {
                    for (const auto& [islot, ife] : inner_sum.slot_effects) {
                        if (inner_sum.ref_capture_fields.count(islot.cap_field)) continue;
                        if (!inner_sum.lock_slots.count(islot)) continue;
                        const GuardSubobjectPath inner_member_path =
                            GuardSubobjectPath{}.with_field(islot.cap_field);
                        const GuardSubobjectPath full_sub =
                            islot.sub_path.prepend(inner_member_path).prepend(recv_slot.sub_path);
                        ensure_slot(LambdaCaptureSlot{recv_slot.cap_field, full_sub},
                                    /*is_lock=*/true);
                    }
                }
            }
        }
    }
    if (all_slots.empty()) return summary;

    bool has_non_capture_release = false;
    for (const Expr* rel_recv : pre.release_receivers) {
        const ResolvedCaptureSlot rslot =
            resolve_capture_slot(resolve_capture_slot, rel_recv, false, 0);
        if (!rslot.valid() || !mutable_fields.count(rslot.cap_field)) {
            has_non_capture_release = true;
            break;
        }
    }

    CFG::BuildOptions opts;
    opts.AddImplicitDtors = false;
    opts.AddTemporaryDtors = false;
    opts.AddLifetime = false;
    opts.AddInitializers = false;

    const std::unique_ptr<CFG> cfg = CFG::buildCFG(def, body, &ctx, opts);
    if (!cfg || cfg->getNumBlockIDs() == 0 || cfg->getNumBlockIDs() > 4096) {
        summary.exit_reachable = true;
        summary.lock_slots = lock_slots;
        const uint8_t owns_fallback =
            pre.has_any_release
                ? static_cast<uint8_t>(LambdaCallOpSummary::MayOwn |
                                       LambdaCallOpSummary::MayReleased)
                : LambdaCallOpSummary::MayOwn;
        for (const LambdaCaptureSlot& slot : all_slots) {
            LambdaCallOpSummary::FieldEffect fe;
            fe.from_owns.exit_bits = owns_fallback;
            fe.from_not_owns.exit_bits = LambdaCallOpSummary::MayUnlocked;
            summary.slot_effects[slot] = fe;
        }
        return summary;
    }

    const unsigned num_blocks = cfg->getNumBlockIDs();
    llvm::BitVector reachable(num_blocks, false);
    llvm::SmallVector<const CFGBlock*, 64> stack;
    stack.push_back(&cfg->getEntry());
    reachable.set(cfg->getEntry().getBlockID());
    while (!stack.empty()) {
        const CFGBlock* b = stack.pop_back_val();
        const auto* consteval_if = dyn_cast_or_null<IfStmt>(b->getTerminatorStmt());
        const bool skip_consteval = consteval_if && consteval_if->isConsteval();
        const unsigned active_idx =
            (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;
        unsigned succ_idx = 0;
        for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
            if (skip_consteval && succ_idx != active_idx) {
                ++succ_idx;
                continue;
            }
            const CFGBlock* s = succ.getReachableBlock();
            if (s && !reachable.test(s->getBlockID())) {
                reachable.set(s->getBlockID());
                stack.push_back(s);
            }
            ++succ_idx;
        }
    }

    llvm::DenseSet<const Stmt*> cfg_stmts;
    for (const CFGBlock* b : *cfg) {
        if (!b || !reachable.test(b->getBlockID())) continue;
        for (const CFGElement& elem : *b) {
            if (const auto cs = elem.getAs<CFGStmt>()) {
                cfg_stmts.insert(cs->getStmt());
            }
        }
    }
    llvm::DenseSet<const Stmt*> unevaluated_stmts;
    collect_unevaluated_stmts(body, unevaluated_stmts);

    using FieldVec = llvm::SmallVector<uint8_t, 4>;
    const unsigned n_fields = static_cast<unsigned>(all_slots.size());

    struct LambdaBoolGuard {
        llvm::SmallVector<unsigned, 2> field_indices;
        bool true_means_owns = true;
        bool is_int_result = false;

        bool operator==(const LambdaBoolGuard& o) const {
            return field_indices == o.field_indices &&
                   true_means_owns == o.true_means_owns &&
                   is_int_result == o.is_int_result;
        }
        bool operator!=(const LambdaBoolGuard& o) const { return !(*this == o); }
    };

    struct LambdaBlockState {
        FieldVec fields;
        llvm::DenseMap<const VarDecl*, LambdaBoolGuard> bool_guards;
    };

    auto invalidate_field_guards =
        [](LambdaBlockState& st,
           llvm::DenseMap<const Expr*, LambdaBoolGuard>& expr_guards,
           unsigned idx) {
            auto has_idx = [idx](const LambdaBoolGuard& g) {
                return std::find(g.field_indices.begin(), g.field_indices.end(), idx) !=
                       g.field_indices.end();
            };
            llvm::SmallVector<const VarDecl*, 4> drop_vars;
            for (const auto& [vd, g] : st.bool_guards) {
                if (has_idx(g)) drop_vars.push_back(vd);
            }
            for (const VarDecl* vd : drop_vars) st.bool_guards.erase(vd);
            llvm::SmallVector<const Expr*, 4> drop_exprs;
            for (const auto& [ce, g] : expr_guards) {
                if (has_idx(g)) drop_exprs.push_back(ce);
            }
            for (const Expr* ce : drop_exprs) expr_guards.erase(ce);
        };

    auto extract_lambda_bool_guard =
        [&](auto& self, const Expr* cond, const LambdaBlockState& st,
            const llvm::DenseMap<const Expr*, LambdaBoolGuard>& expr_guards,
            LambdaBoolGuard& out, bool allow_int_result) -> bool {
        cond = strip_wrappers(cond);
        if (!cond) return false;
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(cond)) {
            return self(self, die->getExpr(), st, expr_guards, out, allow_int_result);
        }
        if (const auto* ece = dyn_cast<ExplicitCastExpr>(cond)) {
            if (ece->getType()->isBooleanType()) {
                return self(self, ece->getSubExpr(), st, expr_guards, out, false);
            }
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(cond);
            uo && uo->getOpcode() == UO_LNot) {
            if (self(self, uo->getSubExpr(), st, expr_guards, out, false)) {
                out.true_means_owns = !out.true_means_owns;
                return true;
            }
            return false;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(cond);
            bo && (bo->getOpcode() == BO_EQ || bo->getOpcode() == BO_NE ||
                   bo->getOpcode() == BO_LT || bo->getOpcode() == BO_LE ||
                   bo->getOpcode() == BO_GT || bo->getOpcode() == BO_GE)) {
            const Expr* lhs = strip_wrappers(bo->getLHS());
            const Expr* rhs = strip_wrappers(bo->getRHS());
            if (bo->getOpcode() == BO_EQ || bo->getOpcode() == BO_NE) {
                const CXXBoolLiteralExpr* bl = dyn_cast_or_null<CXXBoolLiteralExpr>(rhs);
                const Expr* sub = lhs;
                if (!bl) {
                    bl = dyn_cast_or_null<CXXBoolLiteralExpr>(lhs);
                    sub = rhs;
                }
                if (bl && self(self, sub, st, expr_guards, out, false)) {
                    const bool invert =
                        (bo->getOpcode() == BO_EQ) ? !bl->getValue() : bl->getValue();
                    if (invert) out.true_means_owns = !out.true_means_owns;
                    return true;
                }
            }
            int64_t k = 0;
            const Expr* sub = nullptr;
            BinaryOperatorKind op = bo->getOpcode();
            if (extract_signed_int_constant(rhs, k)) {
                sub = lhs;
            } else if (extract_signed_int_constant(lhs, k)) {
                sub = rhs;
                if (op == BO_LT) op = BO_GT;
                else if (op == BO_LE) op = BO_GE;
                else if (op == BO_GT) op = BO_LT;
                else if (op == BO_GE) op = BO_LE;
            }
            if (sub && self(self, sub, st, expr_guards, out, true) && out.is_int_result) {
                if ((op == BO_EQ && k == -1) || (op == BO_LT && k == 0) ||
                    (op == BO_LE && k == -1)) {
                    out.is_int_result = false;
                    out.true_means_owns = true;
                    return true;
                }
                if ((op == BO_NE && k == -1) || (op == BO_GE && k == 0) ||
                    (op == BO_GT && k == -1)) {
                    out.is_int_result = false;
                    out.true_means_owns = false;
                    return true;
                }
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(cond)) {
            auto it = expr_guards.find(call);
            if (it != expr_guards.end() && (allow_int_result || !it->second.is_int_result)) {
                out = it->second;
                return true;
            }
            return false;
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(cond)) {
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                auto it = st.bool_guards.find(vd->getCanonicalDecl());
                if (it != st.bool_guards.end() &&
                    (allow_int_result || !it->second.is_int_result)) {
                    out = it->second;
                    return true;
                }
            }
        }
        return false;
    };

    struct PassResult {
        bool exit_reachable = false;
        FieldVec exit_bits;
        FieldVec exit_on_true;
        FieldVec exit_on_false;
        llvm::SmallVector<bool, 4> may_blocking_lock;
        llvm::SmallVector<bool, 4> internal_double_lock;
    };

    auto run_pass = [&](uint8_t init_lock_bits) -> PassResult {
        PassResult res;
        res.exit_bits.assign(n_fields, 0);
        res.exit_on_true.assign(n_fields, 0);
        res.exit_on_false.assign(n_fields, 0);
        res.may_blocking_lock.assign(n_fields, false);
        res.internal_double_lock.assign(n_fields, false);

        auto lookup_exact_lock_idx = [&](const ResolvedCaptureSlot& rslot,
                                         unsigned& out_idx) -> bool {
            if (!rslot.valid() || rslot.is_opaque || !mutable_fields.count(rslot.cap_field)) {
                return false;
            }
            const LambdaCaptureSlot key{rslot.cap_field, rslot.sub_path};
            if (!lock_slots.count(key)) return false;
            auto it = slot_to_idx.find(key);
            if (it == slot_to_idx.end()) return false;
            out_idx = it->second;
            return true;
        };

        auto transition_unlock = [&](LambdaBlockState& st,
                                     llvm::DenseMap<const Expr*, LambdaBoolGuard>& expr_guards,
                                     const ResolvedCaptureSlot& rslot, bool may_also_release) {
            unsigned idx = 0;
            if (!lookup_exact_lock_idx(rslot, idx)) return;
            invalidate_field_guards(st, expr_guards, idx);
            if (st.fields[idx] & LambdaCallOpSummary::MayOwn) {
                st.fields[idx] &= static_cast<uint8_t>(~LambdaCallOpSummary::MayOwn);
                st.fields[idx] |= LambdaCallOpSummary::MayUnlocked;
                if (may_also_release) {
                    st.fields[idx] |= LambdaCallOpSummary::MayReleased;
                }
            }
        };
        auto transition_release = [&](LambdaBlockState& st,
                                      llvm::DenseMap<const Expr*, LambdaBoolGuard>& expr_guards,
                                      const ResolvedCaptureSlot& rslot) {
            if (!rslot.valid() || !mutable_fields.count(rslot.cap_field)) return;
            unsigned idx = 0;
            if (lookup_exact_lock_idx(rslot, idx)) {
                invalidate_field_guards(st, expr_guards, idx);
                uint8_t next = st.fields[idx];
                if (next & LambdaCallOpSummary::MayOwn) {
                    next = static_cast<uint8_t>((next & ~LambdaCallOpSummary::MayOwn) |
                                                LambdaCallOpSummary::MayReleased);
                }
                if (next & LambdaCallOpSummary::MayUnlocked) {
                    next = static_cast<uint8_t>((next & ~LambdaCallOpSummary::MayUnlocked) |
                                                LambdaCallOpSummary::MayDisassoc);
                }
                st.fields[idx] = next;
                return;
            }
            const LambdaCaptureSlot root_key{rslot.cap_field, GuardSubobjectPath{}};
            if (auto it = slot_to_idx.find(root_key); it != slot_to_idx.end()) {
                invalidate_field_guards(st, expr_guards, it->second);
                st.fields[it->second] |= LambdaCallOpSummary::MayReleased;
            }
        };
        auto transition_lock = [&](LambdaBlockState& st,
                                   llvm::DenseMap<const Expr*, LambdaBoolGuard>& expr_guards,
                                   const ResolvedCaptureSlot& rslot, bool is_try,
                                   bool record_diag) {
            unsigned idx = 0;
            if (!lookup_exact_lock_idx(rslot, idx)) return;
            invalidate_field_guards(st, expr_guards, idx);
            if (!is_try && record_diag) {
                if (st.fields[idx] & LambdaCallOpSummary::MayOwn) {
                    res.internal_double_lock[idx] = true;
                }
                if (st.fields[idx] & LambdaCallOpSummary::MayUnlocked) {
                    res.may_blocking_lock[idx] = true;
                }
            }
            if (st.fields[idx] & LambdaCallOpSummary::MayUnlocked) {
                if (!is_try) {
                    st.fields[idx] &= static_cast<uint8_t>(~LambdaCallOpSummary::MayUnlocked);
                }
                st.fields[idx] |= LambdaCallOpSummary::MayOwn;
            }
        };

        auto apply_nested_lambda_call =
            [&](const CXXMethodDecl* inner_md, const Expr* inner_recv, LambdaBlockState& st,
                llvm::DenseMap<const Expr*, LambdaBoolGuard>& expr_guards, bool record_diag) {
                if (!inner_md) return;
                const CXXMethodDecl* key_md = cast<CXXMethodDecl>(inner_md->getCanonicalDecl());
                auto nit = nested_summaries.find(key_md);
                if (nit == nested_summaries.end()) return;
                const LambdaCallOpSummary& inner_sum = nit->second;
                if (!inner_sum.exit_reachable || inner_sum.slot_effects.empty()) return;

                auto compose_slot_effect = [&](unsigned idx,
                                               const LambdaCallOpSummary::FieldEffect& ife) {
                    const uint8_t cur = st.fields[idx];
                    uint8_t next = static_cast<uint8_t>(
                        cur & (LambdaCallOpSummary::MayReleased |
                               LambdaCallOpSummary::MayDisassoc));
                    if (cur & LambdaCallOpSummary::MayOwn) {
                        next |= ife.from_owns.exit_bits;
                        if (record_diag && ife.from_owns.internal_double_lock) {
                            res.internal_double_lock[idx] = true;
                        }
                    }
                    if (cur & LambdaCallOpSummary::MayUnlocked) {
                        next |= ife.from_not_owns.exit_bits;
                        if (record_diag && ife.from_not_owns.internal_double_lock) {
                            res.internal_double_lock[idx] = true;
                        }
                        if (record_diag && ife.from_not_owns.may_blocking_lock) {
                            res.may_blocking_lock[idx] = true;
                        }
                    }
                    invalidate_field_guards(st, expr_guards, idx);
                    st.fields[idx] = next;
                };

                if (!inner_sum.ref_capture_fields.empty()) {
                    llvm::SmallVector<const CXXRecordDecl*, 2> inner_owner_rds;
                    auto add_inner_owner = [&](const CXXRecordDecl* rd) {
                        if (!rd || !rd->isLambda()) return;
                        const CXXRecordDecl* canon_rd = rd->getCanonicalDecl();
                        if (std::find(inner_owner_rds.begin(), inner_owner_rds.end(), canon_rd) ==
                            inner_owner_rds.end()) {
                            inner_owner_rds.push_back(canon_rd);
                        }
                    };
                    add_inner_owner(inner_md->getParent());
                    for (const auto& [islot, ife] : inner_sum.slot_effects) {
                        if (inner_sum.ref_capture_fields.count(islot.cap_field)) {
                            add_inner_owner(
                                dyn_cast_or_null<CXXRecordDecl>(islot.cap_field->getParent()));
                        }
                    }

                    for (const CXXRecordDecl* ird : inner_owner_rds) {
                        llvm::DenseMap<const ValueDecl*, FieldDecl*> inner_raw;
                        FieldDecl* inner_this = nullptr;
                        ird->getCaptureFields(inner_raw, inner_this);
                        for (const LambdaCapture& icap : ird->captures()) {
                            if (!icap.capturesVariable()) continue;
                            const FieldDecl* ifd = inner_raw.lookup(icap.getCapturedVar());
                            if (!ifd) continue;
                            const FieldDecl* canon_ifd = ifd->getCanonicalDecl();
                            if (!inner_sum.ref_capture_fields.count(canon_ifd)) continue;
                            const ResolvedCaptureSlot outer_base =
                                resolve_nested_capture_in_outer(icap);
                            for (const auto& [islot, ife] : inner_sum.slot_effects) {
                                if (islot.cap_field != canon_ifd) continue;
                                if (ife.from_owns.exit_bits == LambdaCallOpSummary::MayOwn &&
                                    ife.from_not_owns.exit_bits ==
                                        LambdaCallOpSummary::MayUnlocked &&
                                    !ife.from_owns.internal_double_lock &&
                                    !ife.from_not_owns.internal_double_lock &&
                                    !ife.from_not_owns.may_blocking_lock) {
                                    continue;
                                }
                                if (outer_base.valid()) {
                                    if (!mutable_fields.count(outer_base.cap_field)) continue;
                                    if (!outer_base.is_opaque &&
                                        inner_sum.lock_slots.count(islot)) {
                                        const LambdaCaptureSlot target_key{
                                            outer_base.cap_field,
                                            islot.sub_path.prepend(outer_base.sub_path)};
                                        auto sit = slot_to_idx.find(target_key);
                                        if (sit != slot_to_idx.end() &&
                                            lock_slots.count(target_key)) {
                                            compose_slot_effect(sit->second, ife);
                                            continue;
                                        }
                                    }
                                    if ((ife.from_owns.exit_bits | ife.from_not_owns.exit_bits) &
                                        LambdaCallOpSummary::MayReleased) {
                                        const LambdaCaptureSlot root_key{outer_base.cap_field,
                                                                         GuardSubobjectPath{}};
                                        if (auto sit = slot_to_idx.find(root_key);
                                            sit != slot_to_idx.end()) {
                                            invalidate_field_guards(st, expr_guards, sit->second);
                                            st.fields[sit->second] |=
                                                LambdaCallOpSummary::MayReleased;
                                        }
                                    }
                                } else if (summary.ref_capture_fields.count(canon_ifd)) {
                                    auto sit = slot_to_idx.find(islot);
                                    if (sit != slot_to_idx.end()) {
                                        if (lock_slots.count(islot)) {
                                            compose_slot_effect(sit->second, ife);
                                        } else if ((ife.from_owns.exit_bits |
                                                    ife.from_not_owns.exit_bits) &
                                                   LambdaCallOpSummary::MayReleased) {
                                            invalidate_field_guards(st, expr_guards, sit->second);
                                            st.fields[sit->second] |=
                                                LambdaCallOpSummary::MayReleased;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                // Propagate owned by-value capture effects of a mutable nested lambda
                // invoked through a mutable capture of `outer` (e.g. `[&drop] { drop(); }`).
                if (!lambda_call_op_is_const_self(inner_md) && inner_recv) {
                    const ResolvedCaptureSlot recv_slot =
                        resolve_capture_slot(resolve_capture_slot, inner_recv, false, 0);
                    if (recv_slot.valid() && mutable_fields.count(recv_slot.cap_field)) {
                        for (const auto& [islot, ife] : inner_sum.slot_effects) {
                            if (inner_sum.ref_capture_fields.count(islot.cap_field)) continue;
                            if (ife.from_owns.exit_bits == LambdaCallOpSummary::MayOwn &&
                                ife.from_not_owns.exit_bits == LambdaCallOpSummary::MayUnlocked &&
                                !ife.from_owns.internal_double_lock &&
                                !ife.from_not_owns.internal_double_lock &&
                                !ife.from_not_owns.may_blocking_lock) {
                                continue;
                            }
                            if (!recv_slot.is_opaque && inner_sum.lock_slots.count(islot)) {
                                const GuardSubobjectPath inner_member_path =
                                    GuardSubobjectPath{}.with_field(islot.cap_field);
                                const LambdaCaptureSlot target_key{
                                    recv_slot.cap_field,
                                    islot.sub_path.prepend(inner_member_path)
                                        .prepend(recv_slot.sub_path)};
                                auto sit = slot_to_idx.find(target_key);
                                if (sit != slot_to_idx.end() && lock_slots.count(target_key)) {
                                    compose_slot_effect(sit->second, ife);
                                    continue;
                                }
                            }
                            if ((ife.from_owns.exit_bits | ife.from_not_owns.exit_bits) &
                                LambdaCallOpSummary::MayReleased) {
                                const LambdaCaptureSlot root_key{recv_slot.cap_field,
                                                                 GuardSubobjectPath{}};
                                if (auto sit = slot_to_idx.find(root_key);
                                    sit != slot_to_idx.end()) {
                                    invalidate_field_guards(st, expr_guards, sit->second);
                                    st.fields[sit->second] |= LambdaCallOpSummary::MayReleased;
                                }
                            }
                        }
                    }
                }
            };

        auto apply_lock_method_call = [&](const CallExpr* call_node,
                                          const CXXMethodDecl* md,
                                          const Expr* recv,
                                          const Expr* swap_arg,
                                          LambdaBlockState& st,
                                          llvm::DenseMap<const Expr*, LambdaBoolGuard>& expr_guards,
                                          bool record_diag) -> bool {
            if (!md || !is_unique_or_shared_lock_record(md->getParent())) return false;
            const auto* conv = dyn_cast<CXXConversionDecl>(md);
            const bool is_bool_conv =
                conv && conv->getConversionType().getCanonicalType()->isBooleanType();
            const llvm::StringRef name =
                (!is_bool_conv && md->getIdentifier()) ? md->getName() : llvm::StringRef();
            const ResolvedCaptureSlot rslot =
                resolve_capture_slot(resolve_capture_slot, recv, false, 0);
            if (is_bool_conv || name == "owns_lock") {
                unsigned idx = 0;
                if (lookup_exact_lock_idx(rslot, idx) && call_node->getType()->isBooleanType()) {
                    expr_guards[call_node] =
                        LambdaBoolGuard{{idx}, /*true_means_owns=*/true, /*is_int_result=*/false};
                }
                return true;
            }
            if (md->getOverloadedOperator() == OO_Equal && swap_arg) {
                const ResolvedCaptureSlot rslot_rhs =
                    resolve_capture_slot(resolve_capture_slot, swap_arg, true, 0);
                unsigned lhs_idx = 0;
                unsigned rhs_idx = 0;
                const bool has_lhs = lookup_exact_lock_idx(rslot, lhs_idx);
                const bool has_rhs = lookup_exact_lock_idx(rslot_rhs, rhs_idx);
                if (has_lhs && (!has_rhs || lhs_idx != rhs_idx)) {
                    transition_unlock(st, expr_guards, rslot, /*may_also_release=*/false);
                }
                if (!has_lhs && has_rhs) {
                    transition_unlock(st, expr_guards, rslot_rhs, has_non_capture_release);
                } else if (has_lhs && has_rhs && lhs_idx != rhs_idx && has_any_release) {
                    invalidate_field_guards(st, expr_guards, rhs_idx);
                    if (st.fields[rhs_idx] & LambdaCallOpSummary::MayOwn) {
                        st.fields[rhs_idx] |= LambdaCallOpSummary::MayReleased;
                    }
                }
                return true;
            }
            if (md->isConst() || name.empty()) return true;
            if (name == "unlock") {
                transition_unlock(st, expr_guards, rslot, /*may_also_release=*/false);
            } else if (name == "release") {
                if (rslot.valid()) {
                    transition_release(st, expr_guards, rslot);
                } else {
                    for (const FieldDecl* afd : pre.addr_taken_fields) {
                        if (!mutable_fields.count(afd)) continue;
                        for (unsigned i = 0; i < n_fields; ++i) {
                            if (all_slots[i].cap_field == afd) {
                                invalidate_field_guards(st, expr_guards, i);
                                st.fields[i] |= LambdaCallOpSummary::MayReleased;
                            }
                        }
                    }
                }
            } else if (name == "lock") {
                transition_lock(st, expr_guards, rslot, /*is_try=*/false, record_diag);
            } else if (name == "try_lock" || name == "try_lock_for" ||
                       name == "try_lock_until") {
                unsigned idx = 0;
                if (lookup_exact_lock_idx(rslot, idx)) {
                    transition_lock(st, expr_guards, rslot, /*is_try=*/true, record_diag);
                    if (call_node->getType()->isBooleanType()) {
                        expr_guards[call_node] =
                            LambdaBoolGuard{{idx}, /*true_means_owns=*/true,
                                            /*is_int_result=*/false};
                    }
                }
            } else if (name == "swap" && swap_arg) {
                const ResolvedCaptureSlot rslot2 =
                    resolve_capture_slot(resolve_capture_slot, swap_arg, false, 0);
                unsigned idx1 = 0;
                unsigned idx2 = 0;
                const bool has1 = lookup_exact_lock_idx(rslot, idx1);
                const bool has2 = lookup_exact_lock_idx(rslot2, idx2);
                if (!(has1 && has2)) {
                    if (has1) transition_unlock(st, expr_guards, rslot, has_non_capture_release);
                    if (has2) transition_unlock(st, expr_guards, rslot2, has_non_capture_release);
                } else if (idx1 != idx2 && has_any_release) {
                    invalidate_field_guards(st, expr_guards, idx1);
                    invalidate_field_guards(st, expr_guards, idx2);
                    if (st.fields[idx1] & LambdaCallOpSummary::MayOwn) {
                        st.fields[idx1] |= LambdaCallOpSummary::MayReleased;
                    }
                    if (st.fields[idx2] & LambdaCallOpSummary::MayOwn) {
                        st.fields[idx2] |= LambdaCallOpSummary::MayReleased;
                    }
                }
            }
            return true;
        };

        auto eval_stmt = [&](auto& self, const Stmt* s, LambdaBlockState& st,
                             llvm::DenseMap<const Expr*, LambdaBoolGuard>& expr_guards,
                             bool is_top, bool record_diag, unsigned default_depth) -> void {
            if (!s || default_depth > 8) return;
            if (unevaluated_stmts.count(s)) return;
            if (!is_top && cfg_stmts.count(s)) return;
            if (isa<UnaryExprOrTypeTraitExpr>(s) || isa<CXXNoexceptExpr>(s) ||
                isa<RequiresExpr>(s)) {
                return;
            }
            if (const auto* te = dyn_cast<CXXTypeidExpr>(s)) {
                if (!te->isPotentiallyEvaluated() || te->isTypeOperand()) return;
                self(self, te->getExprOperand(), st, expr_guards, false, record_diag,
                     default_depth);
                return;
            }
            if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
                self(self, dae->getExpr(), st, expr_guards, false, record_diag, default_depth + 1);
                return;
            }
            if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
                self(self, die->getExpr(), st, expr_guards, false, record_diag, default_depth + 1);
                return;
            }
            if (const auto* le = dyn_cast<LambdaExpr>(s)) {
                for (const Expr* init : le->capture_inits()) {
                    if (init) self(self, init, st, expr_guards, false, record_diag, default_depth);
                }
                return;
            }
            if (const auto* ds = dyn_cast<DeclStmt>(s)) {
                for (const Decl* d : ds->decls()) {
                    const auto* vd = dyn_cast<VarDecl>(d);
                    if (!vd || !vd->hasInit()) continue;
                    self(self, vd->getInit(), st, expr_guards, false, record_diag, default_depth);
                    const VarDecl* canon = vd->getCanonicalDecl();
                    if (!vd->getType()->isReferenceType() && !pre.escaped_bool_vars.count(canon) &&
                        (vd->getType()->isBooleanType() || vd->getType()->isIntegerType())) {
                        LambdaBoolGuard g;
                        if (extract_lambda_bool_guard(extract_lambda_bool_guard, vd->getInit(), st,
                                                      expr_guards, g,
                                                      !vd->getType()->isBooleanType())) {
                            st.bool_guards[canon] = std::move(g);
                        } else {
                            st.bool_guards.erase(canon);
                        }
                    }
                }
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(s);
                bo && (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr)) {
                if (cfg_stmts.count(s)) return;
                self(self, bo->getLHS(), st, expr_guards, false, record_diag, default_depth);
                LambdaBlockState rhs_st = st;
                auto rhs_expr = expr_guards;
                self(self, bo->getRHS(), rhs_st, rhs_expr, false, record_diag, default_depth);
                for (unsigned i = 0; i < n_fields; ++i) st.fields[i] |= rhs_st.fields[i];
                llvm::SmallVector<const VarDecl*, 4> drop_vars;
                for (const auto& [vd, g] : st.bool_guards) {
                    auto it = rhs_st.bool_guards.find(vd);
                    if (it == rhs_st.bool_guards.end() || it->second != g) drop_vars.push_back(vd);
                }
                for (const VarDecl* vd : drop_vars) st.bool_guards.erase(vd);
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(s); bo && bo->isAssignmentOp()) {
                self(self, bo->getRHS(), st, expr_guards, false, record_diag, default_depth);
                self(self, bo->getLHS(), st, expr_guards, false, record_diag, default_depth);
                if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(strip_wrappers(bo->getLHS()))) {
                    if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                        const VarDecl* canon = vd->getCanonicalDecl();
                        if (bo->getOpcode() == BO_Assign && !vd->getType()->isReferenceType() &&
                            !pre.escaped_bool_vars.count(canon) &&
                            (vd->getType()->isBooleanType() || vd->getType()->isIntegerType())) {
                            LambdaBoolGuard g;
                            if (extract_lambda_bool_guard(extract_lambda_bool_guard, bo->getRHS(),
                                                          st, expr_guards, g,
                                                          !vd->getType()->isBooleanType())) {
                                st.bool_guards[canon] = std::move(g);
                            } else {
                                st.bool_guards.erase(canon);
                            }
                        } else {
                            st.bool_guards.erase(canon);
                        }
                    }
                }
                return;
            }
            if (const auto* co = dyn_cast<ConditionalOperator>(s)) {
                if (cfg_stmts.count(s)) return;
                self(self, co->getCond(), st, expr_guards, false, record_diag, default_depth);
                LambdaBlockState t_st = st;
                LambdaBlockState f_st = st;
                auto t_expr = expr_guards;
                auto f_expr = expr_guards;
                self(self, co->getTrueExpr(), t_st, t_expr, false, record_diag, default_depth);
                self(self, co->getFalseExpr(), f_st, f_expr, false, record_diag, default_depth);
                for (unsigned i = 0; i < n_fields; ++i) {
                    st.fields[i] = t_st.fields[i] | f_st.fields[i];
                }
                st.bool_guards.clear();
                for (const auto& [vd, g] : t_st.bool_guards) {
                    auto it = f_st.bool_guards.find(vd);
                    if (it != f_st.bool_guards.end() && it->second == g) {
                        st.bool_guards[vd] = g;
                    }
                }
                return;
            }
            if (const auto* bco = dyn_cast<BinaryConditionalOperator>(s)) {
                if (cfg_stmts.count(s)) return;
                self(self, bco->getCommon(), st, expr_guards, false, record_diag, default_depth);
                LambdaBlockState f_st = st;
                auto f_expr = expr_guards;
                self(self, bco->getFalseExpr(), f_st, f_expr, false, record_diag, default_depth);
                for (unsigned i = 0; i < n_fields; ++i) st.fields[i] |= f_st.fields[i];
                llvm::SmallVector<const VarDecl*, 4> drop_vars;
                for (const auto& [vd, g] : st.bool_guards) {
                    auto it = f_st.bool_guards.find(vd);
                    if (it == f_st.bool_guards.end() || it->second != g) drop_vars.push_back(vd);
                }
                for (const VarDecl* vd : drop_vars) st.bool_guards.erase(vd);
                return;
            }

            if (const auto* mce = dyn_cast<CXXMemberCallExpr>(s)) {
                const Expr* recv = get_member_call_receiver(mce);
                self(self, recv, st, expr_guards, false, record_diag, default_depth);
                if (!mce->getMethodDecl()) {
                    if (const auto* bo =
                            dyn_cast_or_null<BinaryOperator>(strip_wrappers(mce->getCallee()));
                        bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
                        self(self, bo->getRHS(), st, expr_guards, false, record_diag,
                             default_depth);
                    }
                }
                for (const Expr* a : mce->arguments()) {
                    self(self, a, st, expr_guards, false, record_diag, default_depth);
                }
                const CXXMethodDecl* md = resolve_definite_member_call_method(ctx, mce);
                const Expr* swap_arg = mce->getNumArgs() == 1 ? mce->getArg(0) : nullptr;
                if (apply_lock_method_call(mce, md, recv, swap_arg, st, expr_guards, record_diag)) {
                    return;
                }
                if (md) {
                    apply_nested_lambda_call(md, recv, st, expr_guards, record_diag);
                    const unsigned arg_offset = call_expr_param_arg_offset(mce, md);
                    const bool explicit_obj_mce = md->isExplicitObjectMemberFunction();
                    for (unsigned i = arg_offset; i < mce->getNumArgs(); ++i) {
                        const unsigned pidx = (i - arg_offset) + (explicit_obj_mce ? 1u : 0u);
                        if (pidx >= md->getNumParams()) break;
                        const QualType pty = md->getParamDecl(pidx)->getType();
                        if (pty->isReferenceType() && !pty.getNonReferenceType().isConstQualified() &&
                            is_unique_or_shared_lock_type(pty)) {
                            if (pty->isRValueReferenceType()) {
                                const auto* me = dyn_cast_or_null<MemberExpr>(
                                    strip_wrappers(mce->getCallee()));
                                const bool devirt = !md->isVirtual() ||
                                                    is_effectively_final_method(md) ||
                                                    (me && me->hasQualifier());
                                if (!devirt ||
                                    analyze_rvalue_param_effect(ctx, md, pidx) !=
                                        RValueParamEffect::ConsumedAndFreed) {
                                    continue;
                                }
                            }
                            const ResolvedCaptureSlot rslot = resolve_capture_slot(
                                resolve_capture_slot, mce->getArg(i), true, 0);
                            transition_unlock(st, expr_guards, rslot, has_non_capture_release);
                        }
                    }
                }
                return;
            }

            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(s);
                op && op->getOperator() == OO_Equal && op->getNumArgs() == 2 &&
                is_unique_or_shared_lock_type(op->getArg(0)->getType())) {
                self(self, op->getArg(1), st, expr_guards, false, record_diag, default_depth);
                self(self, op->getArg(0), st, expr_guards, false, record_diag, default_depth);
                const ResolvedCaptureSlot rslot_lhs =
                    resolve_capture_slot(resolve_capture_slot, op->getArg(0), false, 0);
                const ResolvedCaptureSlot rslot_rhs =
                    resolve_capture_slot(resolve_capture_slot, op->getArg(1), true, 0);
                unsigned lhs_idx = 0;
                unsigned rhs_idx = 0;
                const bool has_lhs = lookup_exact_lock_idx(rslot_lhs, lhs_idx);
                const bool has_rhs = lookup_exact_lock_idx(rslot_rhs, rhs_idx);
                if (has_lhs && (!has_rhs || lhs_idx != rhs_idx)) {
                    transition_unlock(st, expr_guards, rslot_lhs, /*may_also_release=*/false);
                }
                if (!has_lhs && has_rhs) {
                    transition_unlock(st, expr_guards, rslot_rhs, has_non_capture_release);
                } else if (has_lhs && has_rhs && lhs_idx != rhs_idx && has_any_release) {
                    invalidate_field_guards(st, expr_guards, rhs_idx);
                    if (st.fields[rhs_idx] & LambdaCallOpSummary::MayOwn) {
                        st.fields[rhs_idx] |= LambdaCallOpSummary::MayReleased;
                    }
                }
                return;
            }

            if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
                for (const Expr* a : ctor->arguments()) {
                    self(self, a, st, expr_guards, false, record_diag, default_depth);
                }
                const CXXConstructorDecl* cd = ctor->getConstructor();
                if (cd && cd->isMoveConstructor() &&
                    is_unique_or_shared_lock_record(cd->getParent()) && ctor->getNumArgs() == 1) {
                    const ResolvedCaptureSlot rslot =
                        resolve_capture_slot(resolve_capture_slot, ctor->getArg(0), true, 0);
                    transition_unlock(st, expr_guards, rslot, has_non_capture_release);
                }
                return;
            }

            if (const auto* call = dyn_cast<CallExpr>(s)) {
                self(self, call->getCallee(), st, expr_guards, false, record_diag, default_depth);
                for (const Expr* a : call->arguments()) {
                    self(self, a, st, expr_guards, false, record_diag, default_depth);
                }
                const FunctionDecl* callee = call->getDirectCallee();
                if (!callee) return;
                if (callee->getIdentifier() && is_in_std_namespace(callee->getDeclContext())) {
                    const llvm::StringRef name = callee->getName();
                    if (name == "move" || name == "forward" || name == "as_const" ||
                        name == "addressof" || name == "ref" || name == "cref") {
                        return;
                    }
                    if ((name == "invoke" || name == "invoke_r") && call->getNumArgs() >= 1) {
                        if (call->getNumArgs() >= 2) {
                            if (const CXXMethodDecl* md =
                                    resolve_definite_const_method(ctx, call->getArg(0))) {
                                const Expr* swap_arg =
                                    call->getNumArgs() >= 3 ? call->getArg(2) : nullptr;
                                if (apply_lock_method_call(call, md, call->getArg(1), swap_arg, st,
                                                           expr_guards, record_diag)) {
                                    return;
                                }
                                if (md->getParent() && md->getParent()->isLambda() &&
                                    md->getOverloadedOperator() == OO_Call) {
                                    apply_nested_lambda_call(md, call->getArg(1), st, expr_guards,
                                                             record_diag);
                                    return;
                                }
                            }
                        }
                        const Expr* fn_arg = strip_wrappers(call->getArg(0));
                        const Expr* ref_inner = nullptr;
                        if (is_std_ref_or_cref_call(fn_arg, ref_inner) && ref_inner) {
                            fn_arg = strip_wrappers(ref_inner);
                        }
                        if (fn_arg) {
                            QualType fty = fn_arg->getType().getNonReferenceType();
                            if (auto rw_inner =
                                    get_std_template_first_type_arg(fty, "reference_wrapper")) {
                                fty = rw_inner->getNonReferenceType();
                            }
                            if (const CXXRecordDecl* rd = fty->getAsCXXRecordDecl();
                                rd && rd->isLambda()) {
                                apply_nested_lambda_call(
                                    resolve_invoked_record_call_op(ctx, call, rd),
                                    call->getArg(0), st, expr_guards, record_diag);
                                return;
                            }
                        }
                    }
                    if (name == "swap" && call->getNumArgs() == 2 &&
                        is_unique_or_shared_lock_type(call->getArg(0)->getType())) {
                        const ResolvedCaptureSlot rslot1 =
                            resolve_capture_slot(resolve_capture_slot, call->getArg(0), false, 0);
                        const ResolvedCaptureSlot rslot2 =
                            resolve_capture_slot(resolve_capture_slot, call->getArg(1), false, 0);
                        unsigned idx1 = 0;
                        unsigned idx2 = 0;
                        const bool has1 = lookup_exact_lock_idx(rslot1, idx1);
                        const bool has2 = lookup_exact_lock_idx(rslot2, idx2);
                        if (!(has1 && has2)) {
                            if (has1) {
                                transition_unlock(st, expr_guards, rslot1, has_non_capture_release);
                            }
                            if (has2) {
                                transition_unlock(st, expr_guards, rslot2, has_non_capture_release);
                            }
                        } else if (idx1 != idx2 && has_any_release) {
                            invalidate_field_guards(st, expr_guards, idx1);
                            invalidate_field_guards(st, expr_guards, idx2);
                            if (st.fields[idx1] & LambdaCallOpSummary::MayOwn) {
                                st.fields[idx1] |= LambdaCallOpSummary::MayReleased;
                            }
                            if (st.fields[idx2] & LambdaCallOpSummary::MayOwn) {
                                st.fields[idx2] |= LambdaCallOpSummary::MayReleased;
                            }
                        }
                        return;
                    }
                    if (name == "exchange" && call->getNumArgs() == 2 &&
                        is_unique_or_shared_lock_type(call->getArg(0)->getType())) {
                        const ResolvedCaptureSlot rslot1 =
                            resolve_capture_slot(resolve_capture_slot, call->getArg(0), false, 0);
                        const ResolvedCaptureSlot rslot2 =
                            resolve_capture_slot(resolve_capture_slot, call->getArg(1), true, 0);
                        unsigned idx1 = 0;
                        unsigned idx2 = 0;
                        const bool has1 = lookup_exact_lock_idx(rslot1, idx1);
                        const bool has2 = lookup_exact_lock_idx(rslot2, idx2);
                        if (has1) {
                            transition_unlock(st, expr_guards, rslot1, has_non_capture_release);
                        }
                        if (has2 && (!has1 || idx1 != idx2)) {
                            if (!has1) {
                                transition_unlock(st, expr_guards, rslot2, has_non_capture_release);
                            } else if (has_any_release) {
                                invalidate_field_guards(st, expr_guards, idx2);
                                if (st.fields[idx2] & LambdaCallOpSummary::MayOwn) {
                                    st.fields[idx2] |= LambdaCallOpSummary::MayReleased;
                                }
                            }
                        }
                        return;
                    }
                    if (name == "lock" || name == "try_lock") {
                        const bool is_try = (name == "try_lock");
                        llvm::SmallVector<unsigned, 2> try_indices;
                        bool all_lock_captures = is_try && call->getNumArgs() >= 2;
                        for (const Expr* a : call->arguments()) {
                            const ResolvedCaptureSlot rslot =
                                resolve_capture_slot(resolve_capture_slot, a, false, 0);
                            unsigned idx = 0;
                            if (lookup_exact_lock_idx(rslot, idx)) {
                                transition_lock(st, expr_guards, rslot, is_try, record_diag);
                                if (std::find(try_indices.begin(), try_indices.end(), idx) ==
                                    try_indices.end()) {
                                    try_indices.push_back(idx);
                                } else {
                                    all_lock_captures = false;
                                }
                            } else {
                                all_lock_captures = false;
                            }
                        }
                        if (all_lock_captures && !try_indices.empty()) {
                            expr_guards[call] = LambdaBoolGuard{std::move(try_indices),
                                                                /*true_means_owns=*/true,
                                                                /*is_int_result=*/true};
                        }
                        return;
                    }
                }
                if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
                    op && op->getOperator() == OO_Call && op->getNumArgs() >= 1) {
                    if (const auto* inner_md = dyn_cast<CXXMethodDecl>(callee)) {
                        apply_nested_lambda_call(inner_md, op->getArg(0), st, expr_guards,
                                                 record_diag);
                    }
                }
                const unsigned arg_offset = call_expr_param_arg_offset(call, callee);
                for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                    const unsigned pidx = i - arg_offset;
                    if (pidx >= callee->getNumParams()) break;
                    const QualType pty = callee->getParamDecl(pidx)->getType();
                    if (pty->isReferenceType() && !pty.getNonReferenceType().isConstQualified() &&
                        is_unique_or_shared_lock_type(pty)) {
                        if (pty->isRValueReferenceType()) {
                            const auto* md = dyn_cast<CXXMethodDecl>(callee);
                            const bool devirt =
                                !md || !md->isVirtual() || is_effectively_final_method(md);
                            if (!devirt ||
                                analyze_rvalue_param_effect(ctx, callee, pidx) !=
                                    RValueParamEffect::ConsumedAndFreed) {
                                continue;
                            }
                        }
                        const ResolvedCaptureSlot rslot =
                            resolve_capture_slot(resolve_capture_slot, call->getArg(i), true, 0);
                        transition_unlock(st, expr_guards, rslot, has_non_capture_release);
                    }
                }
                return;
            }

            for (const Stmt* ch : s->children()) {
                if (ch) self(self, ch, st, expr_guards, false, record_diag, default_depth);
            }
        };

        std::vector<LambdaBlockState> in_states(num_blocks);
        for (auto& bs : in_states) bs.fields.assign(n_fields, 0);
        llvm::BitVector in_init(num_blocks, false);
        const unsigned entry_id = cfg->getEntry().getBlockID();
        for (unsigned i = 0; i < n_fields; ++i) {
            in_states[entry_id].fields[i] =
                lock_slots.count(all_slots[i]) ? init_lock_bits : LambdaCallOpSummary::MayOwn;
        }
        in_init.set(entry_id);

        std::deque<const CFGBlock*> worklist;
        llvm::BitVector in_queue(num_blocks, false);
        worklist.push_back(&cfg->getEntry());
        in_queue.set(entry_id);

        unsigned steps = 0;
        const unsigned max_steps = std::max(num_blocks * 16u, 512u);
        while (!worklist.empty() && steps < max_steps) {
            const CFGBlock* b = worklist.front();
            worklist.pop_front();
            const unsigned bid = b->getBlockID();
            in_queue.reset(bid);
            ++steps;

            LambdaBlockState st = in_states[bid];
            llvm::DenseMap<const Expr*, LambdaBoolGuard> expr_guards;
            for (const CFGElement& elem : *b) {
                if (const auto cs = elem.getAs<CFGStmt>()) {
                    eval_stmt(eval_stmt, cs->getStmt(), st, expr_guards, true,
                              /*record_diag=*/false, 0);
                }
            }

            const Stmt* term = b->getTerminatorStmt();
            const auto* consteval_if = dyn_cast_or_null<IfStmt>(term);
            const bool skip_consteval = consteval_if && consteval_if->isConsteval();
            const unsigned active_idx =
                (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;

            LambdaBoolGuard branch_guard;
            bool has_branch_guard = false;
            if (term && (isa<IfStmt>(term) || isa<WhileStmt>(term) || isa<ForStmt>(term) ||
                         isa<DoStmt>(term) || isa<ConditionalOperator>(term) ||
                         (isa<BinaryOperator>(term) &&
                          cast<BinaryOperator>(term)->isLogicalOp()))) {
                if (const Expr* cond = dyn_cast_or_null<Expr>(b->getTerminatorCondition())) {
                    has_branch_guard = extract_lambda_bool_guard(
                        extract_lambda_bool_guard, cond, st, expr_guards, branch_guard, false);
                }
            }

            unsigned succ_idx = 0;
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                const unsigned cur_succ_idx = succ_idx++;
                if (skip_consteval && cur_succ_idx != active_idx) continue;
                const CFGBlock* sb = succ.getReachableBlock();
                if (!sb) continue;
                const unsigned sbid = sb->getBlockID();
                if (!reachable.test(sbid)) continue;

                LambdaBlockState edge_st = st;
                if (has_branch_guard && cur_succ_idx <= 1) {
                    const bool branch_is_true = (cur_succ_idx == 0);
                    const bool owns_on_branch =
                        (branch_is_true == branch_guard.true_means_owns);
                    bool infeasible = false;
                    for (unsigned fidx : branch_guard.field_indices) {
                        edge_st.fields[fidx] &=
                            owns_on_branch ? LambdaCallOpSummary::MayOwn
                                           : static_cast<uint8_t>(~LambdaCallOpSummary::MayOwn);
                        if (edge_st.fields[fidx] == 0) {
                            infeasible = true;
                            break;
                        }
                    }
                    if (infeasible) continue;
                }

                bool changed = false;
                if (!in_init.test(sbid)) {
                    in_states[sbid] = std::move(edge_st);
                    in_init.set(sbid);
                    changed = true;
                } else {
                    for (unsigned i = 0; i < n_fields; ++i) {
                        const uint8_t merged = in_states[sbid].fields[i] | edge_st.fields[i];
                        if (merged != in_states[sbid].fields[i]) {
                            in_states[sbid].fields[i] = merged;
                            changed = true;
                        }
                    }
                    llvm::SmallVector<const VarDecl*, 4> drop_vars;
                    for (const auto& [vd, g] : in_states[sbid].bool_guards) {
                        auto it = edge_st.bool_guards.find(vd);
                        if (it == edge_st.bool_guards.end() || it->second != g) {
                            drop_vars.push_back(vd);
                        }
                    }
                    for (const VarDecl* vd : drop_vars) {
                        in_states[sbid].bool_guards.erase(vd);
                        changed = true;
                    }
                }
                if (changed && !in_queue.test(sbid)) {
                    worklist.push_back(sb);
                    in_queue.set(sbid);
                }
            }
        }

        // Post-convergence pass to collect exact lock-call flags and boolean
        // return-value correlations without fixpoint-iteration artifacts.
        for (const CFGBlock* b : *cfg) {
            if (!b) continue;
            const unsigned bid = b->getBlockID();
            if (!reachable.test(bid) || !in_init.test(bid)) continue;
            LambdaBlockState st = in_states[bid];
            llvm::DenseMap<const Expr*, LambdaBoolGuard> expr_guards;
            for (const CFGElement& elem : *b) {
                const auto cs = elem.getAs<CFGStmt>();
                if (!cs) continue;
                const Stmt* stmt = cs->getStmt();
                eval_stmt(eval_stmt, stmt, st, expr_guards, true, /*record_diag=*/true, 0);
                if (returns_bool) {
                    if (const auto* ret = dyn_cast<ReturnStmt>(stmt)) {
                        const Expr* rv = ret->getRetValue();
                        bool const_val = false;
                        LambdaBoolGuard ret_guard;
                        if (rv && !rv->isTypeDependent() && !rv->isValueDependent() &&
                            !rv->HasSideEffects(ctx) &&
                            rv->EvaluateAsBooleanCondition(const_val, ctx)) {
                            FieldVec& dst = const_val ? res.exit_on_true : res.exit_on_false;
                            for (unsigned i = 0; i < n_fields; ++i) dst[i] |= st.fields[i];
                        } else if (rv && extract_lambda_bool_guard(
                                             extract_lambda_bool_guard, rv, st, expr_guards,
                                             ret_guard, false)) {
                            FieldVec t_fields = st.fields;
                            FieldVec f_fields = st.fields;
                            bool t_ok = true;
                            bool f_ok = true;
                            for (unsigned fidx : ret_guard.field_indices) {
                                t_fields[fidx] &=
                                    ret_guard.true_means_owns
                                        ? LambdaCallOpSummary::MayOwn
                                        : static_cast<uint8_t>(~LambdaCallOpSummary::MayOwn);
                                f_fields[fidx] &=
                                    ret_guard.true_means_owns
                                        ? static_cast<uint8_t>(~LambdaCallOpSummary::MayOwn)
                                        : LambdaCallOpSummary::MayOwn;
                                if (t_fields[fidx] == 0) t_ok = false;
                                if (f_fields[fidx] == 0) f_ok = false;
                            }
                            if (t_ok) {
                                for (unsigned i = 0; i < n_fields; ++i) {
                                    res.exit_on_true[i] |= t_fields[i];
                                }
                            }
                            if (f_ok) {
                                for (unsigned i = 0; i < n_fields; ++i) {
                                    res.exit_on_false[i] |= f_fields[i];
                                }
                            }
                        } else {
                            for (unsigned i = 0; i < n_fields; ++i) {
                                res.exit_on_true[i] |= st.fields[i];
                                res.exit_on_false[i] |= st.fields[i];
                            }
                        }
                    }
                }
            }
        }

        const unsigned exit_id = cfg->getExit().getBlockID();
        if (in_init.test(exit_id)) {
            res.exit_reachable = true;
            res.exit_bits = in_states[exit_id].fields;
        }
        return res;
    };

    const PassResult owns_res = run_pass(LambdaCallOpSummary::MayOwn);
    const PassResult not_owns_res = run_pass(LambdaCallOpSummary::MayUnlocked);

    if (owns_res.exit_reachable || not_owns_res.exit_reachable) {
        summary.exit_reachable = true;
        summary.has_bool_return = returns_bool;
        summary.lock_slots = lock_slots;
        for (unsigned i = 0; i < n_fields; ++i) {
            LambdaCallOpSummary::FieldEffect fe;
            fe.from_owns.exit_bits = owns_res.exit_bits[i];
            fe.from_owns.exit_on_true = owns_res.exit_on_true[i];
            fe.from_owns.exit_on_false = owns_res.exit_on_false[i];
            fe.from_owns.may_blocking_lock = owns_res.may_blocking_lock[i];
            fe.from_owns.internal_double_lock = owns_res.internal_double_lock[i];

            fe.from_not_owns.exit_bits = not_owns_res.exit_bits[i];
            fe.from_not_owns.exit_on_true = not_owns_res.exit_on_true[i];
            fe.from_not_owns.exit_on_false = not_owns_res.exit_on_false[i];
            fe.from_not_owns.may_blocking_lock = not_owns_res.may_blocking_lock[i];
            fe.from_not_owns.internal_double_lock = not_owns_res.internal_double_lock[i];

            summary.slot_effects[all_slots[i]] = fe;
        }
    }
    return summary;
}

// Conservative AST check for whether invoking a lambda call operator may call
// `.release()` on a lock guard or escape a lock capture by non-const
// reference/pointer (avoiding mutual recursion with CFG summaries).
bool lambda_call_op_may_release_lock(const CXXMethodDecl* md, unsigned depth = 0) {
    if (!md || depth > 4) return false;
    const CXXRecordDecl* lrd = md->getParent();
    if (!lrd || !lrd->isLambda()) return false;
    if (lambda_call_op_is_const_self(md) && !lambda_record_may_hold_indirect_capture(lrd)) {
        return false;
    }
    const FunctionDecl* def = md->getDefinition();
    if (!def || !def->hasBody() || !def->getBody()) return true;
    struct ReleaseScan : public RecursiveASTVisitor<ReleaseScan> {
        unsigned depth;
        bool may_release = false;

        explicit ReleaseScan(unsigned d) : depth(d) {}

        bool TraverseLambdaExpr(LambdaExpr* le) {
            for (Expr* init : le->capture_inits()) {
                if (init) TraverseStmt(init);
            }
            return true;
        }
        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseRequiresExpr(RequiresExpr*) { return true; }
        bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
            if (!e->isPotentiallyEvaluated() || e->isTypeOperand()) return true;
            return TraverseStmt(e->getExprOperand());
        }
        bool VisitCXXMemberCallExpr(const CXXMemberCallExpr* mce) {
            const CXXMethodDecl* m = mce->getMethodDecl();
            if (m && is_unique_or_shared_lock_record(m->getParent()) && m->getIdentifier() &&
                m->getName() == "release") {
                may_release = true;
            } else if (m && m->getParent() && m->getParent()->isLambda() &&
                       m->getOverloadedOperator() == OO_Call &&
                       lambda_call_op_may_release_lock(m, depth + 1)) {
                may_release = true;
            }
            return !may_release;
        }
        bool VisitCallExpr(const CallExpr* call) {
            const FunctionDecl* fn = call->getDirectCallee();
            if (!fn) {
                may_release = true;
                return false;
            }
            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
                op && op->getOperator() == OO_Call) {
                if (const auto* m = dyn_cast<CXXMethodDecl>(fn);
                    m && m->getParent() && m->getParent()->isLambda() &&
                    lambda_call_op_may_release_lock(m, depth + 1)) {
                    may_release = true;
                    return false;
                }
            }
            if (fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext())) {
                const llvm::StringRef name = fn->getName();
                if (name == "move" || name == "forward" || name == "as_const" ||
                    name == "ref" || name == "cref") {
                    return true;
                }
                if ((name == "invoke" || name == "invoke_r") && call->getNumArgs() >= 1) {
                    // Conservatively treat invoke inside a mutable lambda as potentially releasing
                    // unless proven otherwise.
                    may_release = true;
                    return false;
                }
            }
            const unsigned arg_offset = call_expr_param_arg_offset(call, fn);
            const bool explicit_obj_mce = isa<CXXMemberCallExpr>(call) &&
                                          isa<CXXMethodDecl>(fn) &&
                                          cast<CXXMethodDecl>(fn)->isExplicitObjectMemberFunction();
            for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                const unsigned pidx = (i - arg_offset) + (explicit_obj_mce ? 1u : 0u);
                if (pidx >= fn->getNumParams()) break;
                const QualType pty = fn->getParamDecl(pidx)->getType();
                if (pty->isReferenceType() && !pty.getNonReferenceType().isConstQualified() &&
                    is_unique_or_shared_lock_type(pty)) {
                    may_release = true;
                    return false;
                }
                if (pty->isPointerType() && !pty->getPointeeType().isConstQualified() &&
                    is_unique_or_shared_lock_type(pty->getPointeeType())) {
                    may_release = true;
                    return false;
                }
            }
            return !may_release;
        }
    };
    ReleaseScan scan(depth);
    scan.TraverseStmt(def->getBody());
    return scan.may_release;
}

bool is_known_std_rvalue_param_effect(const FunctionDecl* fn,
                                      unsigned param_idx,
                                      RValueParamEffect& out) {
    if (!fn || param_idx >= fn->getNumParams()) return false;
    if (const auto* cd = dyn_cast<CXXConstructorDecl>(fn)) {
        if (cd->isMoveConstructor()) return false;
        const CXXRecordDecl* parent = cd->getParent();
        if (is_std_thread_record(parent)) {
            out = RValueParamEffect::ConsumedAndFreed;
            return true;
        }
        if (is_std_callable_wrapper_record(parent)) {
            if (cd->getNumParams() > 0) {
                const CXXRecordDecl* p0_rd =
                    cd->getParamDecl(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
                if (is_std_record_named(p0_rd, "in_place_type_t")) {
                    return false;
                }
                if (is_std_record_named(p0_rd, "allocator_arg_t")) {
                    if (param_idx == 2) {
                        out = RValueParamEffect::MovedIntoThis;
                        return true;
                    }
                    return false;
                }
            }
            if (param_idx == 0) {
                out = RValueParamEffect::MovedIntoThis;
                return true;
            }
        }
        return false;
    }
    if (fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext())) {
        const llvm::StringRef name = fn->getName();
        if (name == "async") {
            out = RValueParamEffect::ConsumedAndFreed;
            return true;
        }
        if (name == "move" || name == "forward" || name == "addressof" || name == "as_const" ||
            name == "ref" || name == "cref") {
            out = RValueParamEffect::None;
            return true;
        }
    }
    return false;
}

RValueParamEffect analyze_rvalue_param_effect_impl(
    ASTContext& ctx,
    const FunctionDecl* callee,
    unsigned param_idx,
    llvm::DenseMap<std::pair<const FunctionDecl*, unsigned>, RValueParamEffect>& cache,
    llvm::DenseSet<std::pair<const FunctionDecl*, unsigned>>& visiting,
    unsigned depth) {
    if (!callee || param_idx >= callee->getNumParams()) return RValueParamEffect::None;
    const QualType pty = callee->getParamDecl(param_idx)->getType();
    if (!pty->isRValueReferenceType() || pty.getNonReferenceType().isConstQualified()) {
        return RValueParamEffect::None;
    }

    const FunctionDecl* def = callee->getDefinition();
    const FunctionDecl* key_fn = def ? def : callee->getCanonicalDecl();
    const std::pair<const FunctionDecl*, unsigned> key{key_fn, param_idx};
    if (auto it = cache.find(key); it != cache.end()) {
        return it->second;
    }

    RValueParamEffect known = RValueParamEffect::None;
    if (is_known_std_rvalue_param_effect(key_fn, param_idx, known)) {
        cache[key] = known;
        return known;
    }

    if (!def || !def->hasBody() || !def->getBody()) {
        cache[key] = RValueParamEffect::None;
        return RValueParamEffect::None;
    }
    if (depth > 8 || !visiting.insert(key).second) {
        return RValueParamEffect::None;
    }

    struct VisitGuard {
        llvm::DenseSet<std::pair<const FunctionDecl*, unsigned>>& set;
        std::pair<const FunctionDecl*, unsigned> k;
        ~VisitGuard() { set.erase(k); }
    } guard{visiting, key};

    const VarDecl* target_param = def->getParamDecl(param_idx)->getCanonicalDecl();
    const bool param_is_lock = is_unique_or_shared_lock_type(target_param->getType());
    const auto* ctor_def = dyn_cast<CXXConstructorDecl>(def);
    Stmt* body = def->getBody();

    auto collect_direct_ctors = [](const Expr* e,
                                   auto&& on_ctor) {
        auto walk = [&](auto& self, const Expr* cur, unsigned d) -> void {
            if (!cur || d > 16) return;
            while (cur) {
                if (const auto* ewc = dyn_cast<ExprWithCleanups>(cur)) {
                    cur = ewc->getSubExpr();
                } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(cur)) {
                    cur = bte->getSubExpr();
                } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(cur)) {
                    cur = mte->getSubExpr();
                } else if (const auto* p = dyn_cast<ParenExpr>(cur)) {
                    cur = p->getSubExpr();
                } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(cur);
                           ice && (ice->getCastKind() == CK_NoOp ||
                                   ice->getCastKind() == CK_ConstructorConversion)) {
                    cur = ice->getSubExpr();
                } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(cur);
                           fce && (fce->getCastKind() == CK_NoOp ||
                                   fce->getCastKind() == CK_ConstructorConversion)) {
                    cur = fce->getSubExpr();
                } else if (const auto* ece = dyn_cast<ExplicitCastExpr>(cur);
                           ece && ece->getCastKind() == CK_NoOp) {
                    cur = ece->getSubExpr();
                } else if (const auto* bo = dyn_cast<BinaryOperator>(cur);
                           bo && bo->getOpcode() == BO_Comma) {
                    cur = bo->getRHS();
                } else {
                    break;
                }
            }
            if (!cur) return;
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(cur)) {
                on_ctor(ctor);
                const CXXConstructorDecl* cd = ctor->getConstructor();
                if (cd && cd->isCopyOrMoveConstructor() && ctor->getNumArgs() == 1) {
                    self(self, ctor->getArg(0), d + 1);
                }
                return;
            }
            if (const auto* co = dyn_cast<ConditionalOperator>(cur)) {
                self(self, co->getTrueExpr(), d + 1);
                self(self, co->getFalseExpr(), d + 1);
                return;
            }
            if (const auto* bco = dyn_cast<BinaryConditionalOperator>(cur)) {
                self(self, bco->getCommon(), d + 1);
                self(self, bco->getFalseExpr(), d + 1);
                return;
            }
            if (const auto* ile = dyn_cast<InitListExpr>(cur)) {
                const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                if (sem) {
                    for (const Expr* elem : sem->inits()) {
                        self(self, elem, d + 1);
                    }
                }
                return;
            }
            if (const auto* plie = dyn_cast<CXXParenListInitExpr>(cur)) {
                for (const Expr* elem : plie->getInitExprs()) {
                    self(self, elem, d + 1);
                }
                return;
            }
            if (const auto* le = dyn_cast<LambdaExpr>(cur)) {
                auto cap_it = le->capture_begin();
                auto cap_end = le->capture_end();
                for (const Expr* cap_init : le->capture_inits()) {
                    const LambdaCapture* cap = (cap_it != cap_end) ? &(*cap_it++) : nullptr;
                    if (cap && cap->getCaptureKind() == LCK_ByRef) continue;
                    self(self, cap_init, d + 1);
                }
                return;
            }
        };
        walk(walk, e, 0);
    };

    auto is_clean_auto_local = [](const VarDecl* vd) -> bool {
        return vd && vd->hasLocalStorage() && !vd->isStaticLocal() && !isa<ParmVarDecl>(vd) &&
               !vd->getType()->isReferenceType();
    };

    struct ParamPreScan : public RecursiveASTVisitor<ParamPreScan> {
        const ASTContext& ctx;
        const VarDecl* target_param;
        bool mentions_param = false;
        bool has_any_release = false;
        llvm::DenseSet<const VarDecl*> unsafe_locals;
        llvm::DenseMap<const VarDecl*, llvm::SmallVector<const VarDecl*, 2>> var_flows_from;
        llvm::DenseSet<const CXXConstructExpr*> return_or_new_ctors;
        llvm::DenseSet<const CXXConstructExpr*> ctor_init_direct_ctors;
        llvm::DenseMap<const CXXConstructExpr*, const VarDecl*> var_init_ctor_to_vd;

        ParamPreScan(const ASTContext& c, const VarDecl* tp) : ctx(c), target_param(tp) {}

        void collect_vars_in_expr(const Stmt* s, llvm::SmallVectorImpl<const VarDecl*>& out) {
            if (!s) return;
            if (isa<UnaryExprOrTypeTraitExpr>(s) || isa<CXXNoexceptExpr>(s) ||
                isa<RequiresExpr>(s)) {
                return;
            }
            if (const auto* dre = dyn_cast<DeclRefExpr>(s)) {
                if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                    out.push_back(vd->getCanonicalDecl());
                }
                return;
            }
            if (const auto* le = dyn_cast<LambdaExpr>(s)) {
                for (const Expr* init : le->capture_inits()) {
                    collect_vars_in_expr(init, out);
                }
                return;
            }
            for (const Stmt* ch : s->children()) {
                collect_vars_in_expr(ch, out);
            }
        }

        void mark_all_vars_in_expr_unsafe(const Stmt* s) {
            llvm::SmallVector<const VarDecl*, 4> vars;
            collect_vars_in_expr(s, vars);
            for (const VarDecl* vd : vars) {
                unsafe_locals.insert(vd);
            }
        }

        void mark_expr_base_unsafe(const Expr* e) {
            while (e) {
                e = strip_wrappers(e);
                if (!e) return;
                if (const auto* ece = dyn_cast<ExplicitCastExpr>(e);
                    ece && ece->getCastKind() == CK_NoOp) {
                    e = ece->getSubExpr();
                    continue;
                }
                if (const auto* call = dyn_cast<CallExpr>(e)) {
                    if (const FunctionDecl* fn = call->getDirectCallee();
                        fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
                        call->getNumArgs() == 1) {
                        const llvm::StringRef name = fn->getName();
                        if (name == "move" || name == "forward" || name == "addressof") {
                            e = call->getArg(0);
                            continue;
                        }
                    }
                }
                if (const auto* me = dyn_cast<MemberExpr>(e); me && !me->isArrow()) {
                    e = me->getBase();
                    continue;
                }
                if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
                    e = ase->getBase();
                    continue;
                }
                break;
            }
            if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(e)) {
                if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                    unsafe_locals.insert(vd->getCanonicalDecl());
                }
            }
        }

        bool TraverseLambdaExpr(LambdaExpr* le) {
            for (Expr* init : le->capture_inits()) {
                if (init) TraverseStmt(init);
            }
            return true;
        }
        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseRequiresExpr(RequiresExpr*) { return true; }
        bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
            if (!e->isPotentiallyEvaluated() || e->isTypeOperand()) return true;
            return TraverseStmt(e->getExprOperand());
        }

        bool VisitDeclRefExpr(const DeclRefExpr* dre) {
            if (dre->getDecl()->getCanonicalDecl() == target_param) {
                mentions_param = true;
            }
            return true;
        }

        bool VisitVarDecl(const VarDecl* vd) {
            if (!vd) return true;
            const VarDecl* canon = vd->getCanonicalDecl();
            if (!vd->hasLocalStorage() || vd->isStaticLocal() || isa<ParmVarDecl>(vd) ||
                vd->getType()->isReferenceType()) {
                unsafe_locals.insert(canon);
            }
            if (vd->hasInit()) {
                collect_vars_in_expr(vd->getInit(), var_flows_from[canon]);
            }
            if (vd->getType()->isReferenceType() &&
                !vd->getType().getNonReferenceType().isConstQualified() && vd->hasInit()) {
                mark_expr_base_unsafe(vd->getInit());
            }
            return true;
        }

        bool VisitReturnStmt(const ReturnStmt* rs) {
            if (const Expr* rv = rs->getRetValue()) {
                mark_all_vars_in_expr_unsafe(rv);
            }
            return true;
        }

        bool VisitCXXNewExpr(const CXXNewExpr* ne) {
            if (const Expr* init = ne->getInitializer()) {
                mark_all_vars_in_expr_unsafe(init);
            }
            return true;
        }

        bool VisitUnaryOperator(const UnaryOperator* uo) {
            if (uo->getOpcode() == UO_AddrOf) {
                mark_expr_base_unsafe(uo->getSubExpr());
            }
            return true;
        }

        bool VisitCXXMemberCallExpr(const CXXMemberCallExpr* mce) {
            const CXXMethodDecl* md = resolve_definite_member_call_method(ctx, mce);
            if (!md) {
                mark_expr_base_unsafe(get_member_call_receiver(mce));
                return true;
            }
            if (is_unique_or_shared_lock_record(md->getParent()) && md->getIdentifier() &&
                md->getName() == "release") {
                has_any_release = true;
            }
            if (md->getParent() && md->getParent()->isLambda() &&
                md->getOverloadedOperator() == OO_Call) {
                if (lambda_call_op_may_release_lock(md)) {
                    has_any_release = true;
                    mark_expr_base_unsafe(get_member_call_receiver(mce));
                }
                return true;
            }
            if (!md->isConst()) {
                const bool is_lock_unlock = is_unique_or_shared_lock_record(md->getParent()) &&
                                            md->getIdentifier() && md->getName() == "unlock";
                if (!is_lock_unlock) {
                    mark_expr_base_unsafe(get_member_call_receiver(mce));
                }
            }
            return true;
        }

        bool VisitCallExpr(const CallExpr* call) {
            if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, call);
                assign.call && assign.lhs && assign.rhs) {
                // Moving a local into a non-local destination escapes it.
                const Expr* lhs_stripped = strip_wrappers(assign.lhs);
                const auto* lhs_dre = dyn_cast_or_null<DeclRefExpr>(lhs_stripped);
                const auto* lhs_vd = lhs_dre ? dyn_cast<VarDecl>(lhs_dre->getDecl()) : nullptr;
                const bool lhs_is_auto = lhs_vd && lhs_vd->hasLocalStorage() &&
                                         !lhs_vd->isStaticLocal() && !isa<ParmVarDecl>(lhs_vd) &&
                                         !lhs_vd->getType()->isReferenceType();
                if (!lhs_is_auto) {
                    mark_expr_base_unsafe(assign.rhs);
                } else {
                    collect_vars_in_expr(assign.rhs, var_flows_from[lhs_vd->getCanonicalDecl()]);
                }
            }
            const FunctionDecl* fn = call->getDirectCallee();
            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
                op && op->getOperator() == OO_Call && op->getNumArgs() >= 1) {
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(fn);
                    md && md->getParent() && md->getParent()->isLambda()) {
                    if (lambda_call_op_may_release_lock(md)) {
                        has_any_release = true;
                        mark_expr_base_unsafe(op->getArg(0));
                    }
                } else if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(fn);
                           md && !md->isConst()) {
                    mark_expr_base_unsafe(op->getArg(0));
                }
            }
            if (!fn) {
                for (const Expr* a : call->arguments()) {
                    mark_expr_base_unsafe(a);
                }
                return true;
            }
            if (fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext())) {
                const llvm::StringRef name = fn->getName();
                if (name == "move" || name == "forward" || name == "as_const") {
                    return true;
                }
                if (name == "addressof" && call->getNumArgs() == 1) {
                    mark_expr_base_unsafe(call->getArg(0));
                    return true;
                }
                if ((name == "invoke" || name == "invoke_r") && call->getNumArgs() >= 2) {
                    if (const CXXMethodDecl* rmd =
                            resolve_definite_const_method(ctx, call->getArg(0))) {
                        if (is_unique_or_shared_lock_record(rmd->getParent()) &&
                            rmd->getIdentifier() && rmd->getName() == "release") {
                            has_any_release = true;
                        }
                    }
                }
            }
            const unsigned arg_offset = call_expr_param_arg_offset(call, fn);
            const bool explicit_obj_mce = isa<CXXMemberCallExpr>(call) &&
                                          isa<CXXMethodDecl>(fn) &&
                                          cast<CXXMethodDecl>(fn)->isExplicitObjectMemberFunction();
            for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                const unsigned pidx = (i - arg_offset) + (explicit_obj_mce ? 1u : 0u);
                if (pidx >= fn->getNumParams()) break;
                const QualType pty = fn->getParamDecl(pidx)->getType();
                if (pty->isReferenceType() && !pty.getNonReferenceType().isConstQualified()) {
                    mark_expr_base_unsafe(call->getArg(i));
                }
            }
            return true;
        }
    };

    ParamPreScan pre(ctx, target_param);
    if (ctor_def) {
        for (const CXXCtorInitializer* ci : ctor_def->inits()) {
            if (!ci || !ci->getInit()) continue;
            pre.TraverseStmt(ci->getInit());
            const bool is_owned_member_init =
                (ci->isMemberInitializer() && ci->getMember() &&
                 !ci->getMember()->getType()->isReferenceType()) ||
                ci->isBaseInitializer() || ci->isDelegatingInitializer();
            if (is_owned_member_init) {
                collect_direct_ctors(ci->getInit(), [&](const CXXConstructExpr* c) {
                    pre.ctor_init_direct_ctors.insert(c);
                });
            }
        }
    }
    pre.TraverseStmt(body);
    if (!pre.mentions_param) {
        cache[key] = RValueParamEffect::None;
        return RValueParamEffect::None;
    }

    // Propagate unsafe status backwards along local variable dataflow edges
    // (e.g., `auto l1 = std::move(f); auto l2 = std::move(l1); return l2;`).
    llvm::SmallVector<const VarDecl*, 8> unsafe_work(pre.unsafe_locals.begin(),
                                                     pre.unsafe_locals.end());
    while (!unsafe_work.empty()) {
        const VarDecl* dst = unsafe_work.pop_back_val();
        if (auto it = pre.var_flows_from.find(dst); it != pre.var_flows_from.end()) {
            for (const VarDecl* src : it->second) {
                if (pre.unsafe_locals.insert(src).second) {
                    unsafe_work.push_back(src);
                }
            }
        }
    }

    // Collect return_or_new_ctors and var_init_ctor_to_vd from the body.
    struct DirectCtorCollector : public RecursiveASTVisitor<DirectCtorCollector> {
        ParamPreScan& pre;
        decltype(collect_direct_ctors)& collect;

        DirectCtorCollector(ParamPreScan& p, decltype(collect_direct_ctors)& c)
            : pre(p), collect(c) {}

        bool TraverseLambdaExpr(LambdaExpr* le) {
            for (Expr* init : le->capture_inits()) {
                if (init) TraverseStmt(init);
            }
            return true;
        }
        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseRequiresExpr(RequiresExpr*) { return true; }

        bool VisitReturnStmt(const ReturnStmt* rs) {
            if (const Expr* rv = rs->getRetValue()) {
                collect(rv, [&](const CXXConstructExpr* c) { pre.return_or_new_ctors.insert(c); });
            }
            return true;
        }
        bool VisitCXXNewExpr(const CXXNewExpr* ne) {
            if (const Expr* init = ne->getInitializer()) {
                collect(init,
                        [&](const CXXConstructExpr* c) { pre.return_or_new_ctors.insert(c); });
            }
            return true;
        }
        bool VisitVarDecl(const VarDecl* vd) {
            if (vd && vd->hasInit() && !vd->getType()->isReferenceType()) {
                const VarDecl* canon = vd->getCanonicalDecl();
                collect(vd->getInit(), [&](const CXXConstructExpr* c) {
                    pre.var_init_ctor_to_vd[c] = canon;
                });
            }
            return true;
        }
    };
    DirectCtorCollector dcc{pre, collect_direct_ctors};
    dcc.TraverseStmt(body);

    CFG::BuildOptions opts;
    opts.AddImplicitDtors = false;
    opts.AddTemporaryDtors = false;
    opts.AddLifetime = false;
    opts.AddInitializers = (ctor_def != nullptr);

    const std::unique_ptr<CFG> cfg = CFG::buildCFG(def, body, &ctx, opts);
    if (!cfg || cfg->getNumBlockIDs() == 0 || cfg->getNumBlockIDs() > 4096) {
        cache[key] = RValueParamEffect::None;
        return RValueParamEffect::None;
    }

    const unsigned num_blocks = cfg->getNumBlockIDs();
    llvm::BitVector reachable(num_blocks, false);
    llvm::SmallVector<const CFGBlock*, 64> rstack;
    rstack.push_back(&cfg->getEntry());
    reachable.set(cfg->getEntry().getBlockID());
    while (!rstack.empty()) {
        const CFGBlock* b = rstack.pop_back_val();
        const auto* consteval_if = dyn_cast_or_null<IfStmt>(b->getTerminatorStmt());
        const bool skip_consteval = consteval_if && consteval_if->isConsteval();
        const unsigned active_idx =
            (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;
        unsigned succ_idx = 0;
        for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
            if (skip_consteval && succ_idx != active_idx) {
                ++succ_idx;
                continue;
            }
            const CFGBlock* sb = succ.getReachableBlock();
            if (sb && !reachable.test(sb->getBlockID())) {
                reachable.set(sb->getBlockID());
                rstack.push_back(sb);
            }
            ++succ_idx;
        }
    }

    llvm::DenseSet<const Stmt*> cfg_stmts;
    for (const CFGBlock* b : *cfg) {
        if (!b || !reachable.test(b->getBlockID())) continue;
        for (const CFGElement& elem : *b) {
            if (const auto cs = elem.getAs<CFGStmt>()) {
                cfg_stmts.insert(cs->getStmt());
            }
        }
    }
    llvm::DenseSet<const Stmt*> unevaluated_stmts;
    collect_unevaluated_stmts(body, unevaluated_stmts);

    auto expr_is_target_param = [&](auto& self, const Expr* e, bool require_xvalue,
                                    unsigned d) -> bool {
        if (!e || d > 16) return false;
        bool saw_xvalue = e->isXValue();
        while (e) {
            e = strip_wrappers(e);
            if (!e) return false;
            saw_xvalue = saw_xvalue || e->isXValue();
            if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e);
                fce && fce->getCastKind() == CK_NoOp) {
                e = fce->getSubExpr();
                continue;
            }
            if (const auto* ece = dyn_cast<ExplicitCastExpr>(e);
                ece && ece->getCastKind() == CK_NoOp) {
                e = ece->getSubExpr();
                continue;
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext()) &&
                    call->getNumArgs() == 1) {
                    const llvm::StringRef name = fn->getName();
                    if (name == "move" || (name == "forward" && call->isXValue())) {
                        saw_xvalue = true;
                        e = call->getArg(0);
                        continue;
                    }
                }
            }
            break;
        }
        if (!e || (require_xvalue && !saw_xvalue)) return false;
        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (dre->getDecl()->getCanonicalDecl() == target_param) return true;
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
                vd && !isa<ParmVarDecl>(vd) && vd->getType()->isReferenceType() && vd->hasInit()) {
                return self(self, vd->getInit(), /*require_xvalue=*/false, d + 1);
            }
        }
        return false;
    };

    static constexpr uint8_t StillInParam = 1u << 0;
    static constexpr uint8_t Freed = 1u << 1;
    static constexpr uint8_t MovedToThis = 1u << 2;
    static constexpr uint8_t EscapedOrKept = 1u << 3;

    auto move_still_to = [](uint8_t& bits, uint8_t dst_bit) {
        if (bits & StillInParam) {
            bits = static_cast<uint8_t>((bits & ~StillInParam) | dst_bit);
        }
    };

    auto apply_ctor_destination = [&](const CXXConstructExpr* ctor, uint8_t& bits) {
        if (pre.ctor_init_direct_ctors.count(ctor)) {
            move_still_to(bits, MovedToThis);
            return;
        }
        if (pre.return_or_new_ctors.count(ctor)) {
            move_still_to(bits, EscapedOrKept);
            return;
        }
        if (auto it = pre.var_init_ctor_to_vd.find(ctor); it != pre.var_init_ctor_to_vd.end()) {
            if (!pre.has_any_release && !pre.unsafe_locals.count(it->second)) {
                move_still_to(bits, Freed);
            } else {
                move_still_to(bits, EscapedOrKept);
            }
            return;
        }
        // Temporary or by-value call argument destroyed before callee returns.
        if (!pre.has_any_release) {
            move_still_to(bits, Freed);
        } else {
            move_still_to(bits, EscapedOrKept);
        }
    };

    auto eval_param_stmt = [&](auto& self, const Stmt* s, uint8_t& bits, bool is_top,
                               unsigned default_depth) -> void {
        if (!s) return;
        if (!is_top && cfg_stmts.count(s)) return;
        if (unevaluated_stmts.count(s)) return;
        if (isa<UnaryExprOrTypeTraitExpr>(s) || isa<CXXNoexceptExpr>(s) || isa<RequiresExpr>(s)) {
            return;
        }
        if (const auto* te = dyn_cast<CXXTypeidExpr>(s)) {
            if (!te->isPotentiallyEvaluated() || te->isTypeOperand()) return;
            self(self, te->getExprOperand(), bits, false, default_depth);
            return;
        }
        if (const auto* le = dyn_cast<LambdaExpr>(s)) {
            for (const Expr* cap_init : le->capture_inits()) {
                self(self, cap_init, bits, false, default_depth);
            }
            return;
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            if (default_depth < 8 && dae->getExpr()) {
                self(self, dae->getExpr(), bits, false, default_depth + 1);
            }
            return;
        }
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
            if (default_depth < 8 && die->getExpr()) {
                self(self, die->getExpr(), bits, false, default_depth + 1);
            }
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(s); bo && bo->isLogicalOp()) {
            if (cfg_stmts.count(s)) return;
            self(self, bo->getLHS(), bits, false, default_depth);
            uint8_t rhs_bits = bits;
            self(self, bo->getRHS(), rhs_bits, false, default_depth);
            bits |= rhs_bits;
            return;
        }
        if (const auto* co = dyn_cast<ConditionalOperator>(s)) {
            if (cfg_stmts.count(s)) return;
            self(self, co->getCond(), bits, false, default_depth);
            uint8_t t_bits = bits;
            uint8_t f_bits = bits;
            self(self, co->getTrueExpr(), t_bits, false, default_depth);
            self(self, co->getFalseExpr(), f_bits, false, default_depth);
            bits = static_cast<uint8_t>(t_bits | f_bits);
            return;
        }
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(s)) {
            if (cfg_stmts.count(s)) return;
            self(self, bco->getCommon(), bits, false, default_depth);
            uint8_t f_bits = bits;
            self(self, bco->getFalseExpr(), f_bits, false, default_depth);
            bits |= f_bits;
            return;
        }

        if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&ctx, s);
            assign.call) {
            if (assign.is_invoke) {
                self(self, assign.call->getCallee(), bits, false, default_depth);
                for (const Expr* a : assign.call->arguments()) {
                    self(self, a, bits, false, default_depth);
                }
            } else if (const auto* mce = dyn_cast<CXXMemberCallExpr>(assign.call)) {
                self(self, assign.lhs, bits, false, default_depth);
                self(self, assign.rhs, bits, false, default_depth);
            } else {
                self(self, assign.rhs, bits, false, default_depth);
                self(self, assign.lhs, bits, false, default_depth);
            }
            if (expr_is_target_param(expr_is_target_param, assign.lhs,
                                     /*require_xvalue=*/false, 0)) {
                if (bits & Freed) {
                    bits = static_cast<uint8_t>((bits & ~Freed) | StillInParam);
                }
                return;
            }
            const bool is_move_like_assign =
                assign.method &&
                (assign.method->isMoveAssignmentOperator() ||
                 (is_std_callable_wrapper_record(assign.lhs_record) &&
                  assign.method->getNumParams() == 1 &&
                  assign.method->getParamDecl(0)->getType()->isRValueReferenceType() &&
                  !assign.method->getParamDecl(0)->getType().getNonReferenceType().isConstQualified()));
            if (is_move_like_assign &&
                expr_is_target_param(expr_is_target_param, assign.rhs,
                                     /*require_xvalue=*/true, 0)) {
                const Expr* lhs_stripped = strip_wrappers(assign.lhs);
                if (const auto* lhs_dre = dyn_cast_or_null<DeclRefExpr>(lhs_stripped)) {
                    if (const auto* lhs_vd = dyn_cast<VarDecl>(lhs_dre->getDecl())) {
                        const VarDecl* canon = lhs_vd->getCanonicalDecl();
                        if (is_clean_auto_local(canon) && !pre.has_any_release &&
                            !pre.unsafe_locals.count(canon)) {
                            move_still_to(bits, Freed);
                            return;
                        }
                    }
                } else if (ctor_def) {
                    if (const auto* lhs_me = dyn_cast_or_null<MemberExpr>(lhs_stripped);
                        lhs_me && isa_and_nonnull<CXXThisExpr>(strip_wrappers(lhs_me->getBase()))) {
                        if (const auto* fd = dyn_cast<FieldDecl>(lhs_me->getMemberDecl());
                            fd && !fd->getType()->isReferenceType()) {
                            move_still_to(bits, MovedToThis);
                            return;
                        }
                    }
                }
                move_still_to(bits, EscapedOrKept);
                return;
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            for (const Expr* a : ctor->arguments()) {
                self(self, a, bits, false, default_depth);
            }
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (!cd) return;
            if (cd->isMoveConstructor() && ctor->getNumArgs() == 1) {
                if (expr_is_target_param(expr_is_target_param, ctor->getArg(0),
                                         /*require_xvalue=*/true, 0)) {
                    apply_ctor_destination(ctor, bits);
                }
                return;
            }
            if (!cd->isMoveConstructor()) {
                for (unsigned i = 0; i < ctor->getNumArgs() && i < cd->getNumParams(); ++i) {
                    const QualType arg_pty = cd->getParamDecl(i)->getType();
                    if (!arg_pty->isRValueReferenceType() ||
                        arg_pty.getNonReferenceType().isConstQualified()) {
                        continue;
                    }
                    if (!expr_is_target_param(expr_is_target_param, ctor->getArg(i),
                                              /*require_xvalue=*/true, 0)) {
                        continue;
                    }
                    const RValueParamEffect sub_eff =
                        analyze_rvalue_param_effect_impl(ctx, cd, i, cache, visiting, depth + 1);
                    if (sub_eff == RValueParamEffect::ConsumedAndFreed) {
                        move_still_to(bits, pre.has_any_release ? EscapedOrKept : Freed);
                    } else if (sub_eff == RValueParamEffect::MovedIntoThis) {
                        apply_ctor_destination(ctor, bits);
                    }
                }
            }
            return;
        }

        if (const auto* mce = dyn_cast<CXXMemberCallExpr>(s)) {
            const Expr* recv = get_member_call_receiver(mce);
            self(self, recv, bits, false, default_depth);
            for (const Expr* a : mce->arguments()) {
                self(self, a, bits, false, default_depth);
            }
            const CXXMethodDecl* md = resolve_definite_member_call_method(ctx, mce);
            if (!md) return;
            if (param_is_lock && is_unique_or_shared_lock_record(md->getParent()) &&
                md->getIdentifier() &&
                expr_is_target_param(expr_is_target_param, recv, /*require_xvalue=*/false, 0)) {
                const llvm::StringRef mname = md->getName();
                if (mname == "unlock") {
                    move_still_to(bits, pre.has_any_release ? EscapedOrKept : Freed);
                } else if (mname == "release") {
                    move_still_to(bits, EscapedOrKept);
                } else if (mname == "lock" || mname == "try_lock" || mname == "try_lock_for" ||
                           mname == "try_lock_until" || mname == "swap") {
                    if (bits & Freed) {
                        bits = static_cast<uint8_t>((bits & ~Freed) | StillInParam);
                    }
                }
                return;
            }
            const auto* me = dyn_cast_or_null<MemberExpr>(strip_wrappers(mce->getCallee()));
            const bool devirt = !md->isVirtual() || is_effectively_final_method(md) ||
                                (me && me->hasQualifier());
            if (!devirt) return;
            const unsigned arg_offset = call_expr_param_arg_offset(mce, md);
            const bool explicit_obj_mce = md->isExplicitObjectMemberFunction();
            for (unsigned i = arg_offset; i < mce->getNumArgs(); ++i) {
                const unsigned pidx = (i - arg_offset) + (explicit_obj_mce ? 1u : 0u);
                if (pidx >= md->getNumParams()) break;
                const QualType arg_pty = md->getParamDecl(pidx)->getType();
                if (!arg_pty->isRValueReferenceType() ||
                    arg_pty.getNonReferenceType().isConstQualified()) {
                    continue;
                }
                if (!expr_is_target_param(expr_is_target_param, mce->getArg(i),
                                          /*require_xvalue=*/true, 0)) {
                    continue;
                }
                const RValueParamEffect sub_eff =
                    analyze_rvalue_param_effect_impl(ctx, md, pidx, cache, visiting, depth + 1);
                if (sub_eff == RValueParamEffect::ConsumedAndFreed) {
                    move_still_to(bits, pre.has_any_release ? EscapedOrKept : Freed);
                }
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(s)) {
            self(self, call->getCallee(), bits, false, default_depth);
            for (const Expr* a : call->arguments()) {
                self(self, a, bits, false, default_depth);
            }
            const FunctionDecl* fn = call->getDirectCallee();
            if (!fn) return;
            if (param_is_lock && fn->getIdentifier() &&
                is_in_std_namespace(fn->getDeclContext())) {
                const llvm::StringRef fname = fn->getName();
                if (fname == "swap" || fname == "lock" || fname == "try_lock") {
                    for (const Expr* a : call->arguments()) {
                        if (expr_is_target_param(expr_is_target_param, a,
                                                 /*require_xvalue=*/false, 0)) {
                            if (bits & Freed) {
                                bits = static_cast<uint8_t>((bits & ~Freed) | StillInParam);
                            }
                        }
                    }
                    return;
                }
            }
            const auto* md = dyn_cast<CXXMethodDecl>(fn);
            if (md && md->isVirtual() && !is_effectively_final_method(md)) return;
            const unsigned arg_offset = call_expr_param_arg_offset(call, fn);
            for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                const unsigned pidx = i - arg_offset;
                if (pidx >= fn->getNumParams()) break;
                const QualType arg_pty = fn->getParamDecl(pidx)->getType();
                if (!arg_pty->isRValueReferenceType() ||
                    arg_pty.getNonReferenceType().isConstQualified()) {
                    continue;
                }
                if (!expr_is_target_param(expr_is_target_param, call->getArg(i),
                                          /*require_xvalue=*/true, 0)) {
                    continue;
                }
                const RValueParamEffect sub_eff =
                    analyze_rvalue_param_effect_impl(ctx, fn, pidx, cache, visiting, depth + 1);
                if (sub_eff == RValueParamEffect::ConsumedAndFreed) {
                    move_still_to(bits, pre.has_any_release ? EscapedOrKept : Freed);
                }
            }
            return;
        }

        for (const Stmt* ch : s->children()) {
            if (ch) self(self, ch, bits, false, default_depth);
        }
    };

    std::vector<uint8_t> in_states(num_blocks, 0);
    llvm::BitVector in_init(num_blocks, false);
    const unsigned entry_id = cfg->getEntry().getBlockID();
    in_states[entry_id] = StillInParam;
    in_init.set(entry_id);

    std::deque<const CFGBlock*> worklist;
    llvm::BitVector in_queue(num_blocks, false);
    worklist.push_back(&cfg->getEntry());
    in_queue.set(entry_id);

    unsigned steps = 0;
    const unsigned max_steps = std::max(num_blocks * 16u, 512u);
    while (!worklist.empty() && steps < max_steps) {
        const CFGBlock* b = worklist.front();
        worklist.pop_front();
        const unsigned bid = b->getBlockID();
        in_queue.reset(bid);
        ++steps;

        uint8_t bits = in_states[bid];
        for (const CFGElement& elem : *b) {
            if (const auto cs = elem.getAs<CFGStmt>()) {
                eval_param_stmt(eval_param_stmt, cs->getStmt(), bits, true, 0);
            } else if (const auto init_elem = elem.getAs<CFGInitializer>()) {
                if (const CXXCtorInitializer* ci = init_elem->getInitializer()) {
                    if (const Expr* init_expr = ci->getInit()) {
                        eval_param_stmt(eval_param_stmt, init_expr, bits, false, 0);
                    }
                }
            }
        }

        const Stmt* term = b->getTerminatorStmt();
        const auto* consteval_if = dyn_cast_or_null<IfStmt>(term);
        const bool skip_consteval = consteval_if && consteval_if->isConsteval();
        const unsigned active_idx =
            (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;

        unsigned succ_idx = 0;
        for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
            const unsigned cur_succ_idx = succ_idx++;
            if (skip_consteval && cur_succ_idx != active_idx) continue;
            const CFGBlock* sb = succ.getReachableBlock();
            if (!sb) continue;
            const unsigned sbid = sb->getBlockID();
            if (!reachable.test(sbid)) continue;

            if (!in_init.test(sbid)) {
                in_states[sbid] = bits;
                in_init.set(sbid);
                if (!in_queue.test(sbid)) {
                    worklist.push_back(sb);
                    in_queue.set(sbid);
                }
            } else {
                const uint8_t merged = static_cast<uint8_t>(in_states[sbid] | bits);
                if (merged != in_states[sbid]) {
                    in_states[sbid] = merged;
                    if (!in_queue.test(sbid)) {
                        worklist.push_back(sb);
                        in_queue.set(sbid);
                    }
                }
            }
        }
    }

    RValueParamEffect result = RValueParamEffect::None;
    const unsigned exit_id = cfg->getExit().getBlockID();
    if (in_init.test(exit_id)) {
        const uint8_t exit_bits = in_states[exit_id];
        if (exit_bits == Freed) {
            result = RValueParamEffect::ConsumedAndFreed;
        } else if (ctor_def && exit_bits == MovedToThis && !pre.has_any_release) {
            result = RValueParamEffect::MovedIntoThis;
        }
    }
    cache[key] = result;
    return result;
}

RValueParamEffect analyze_rvalue_param_effect(
    ASTContext& ctx,
    const FunctionDecl* callee,
    unsigned param_idx,
    llvm::DenseMap<std::pair<const FunctionDecl*, unsigned>, RValueParamEffect>* cache) {
    llvm::DenseMap<std::pair<const FunctionDecl*, unsigned>, RValueParamEffect> local_cache;
    auto& active_cache = cache ? *cache : local_cache;
    llvm::DenseSet<std::pair<const FunctionDecl*, unsigned>> visiting;
    return analyze_rvalue_param_effect_impl(ctx, callee, param_idx, active_cache, visiting,
                                            /*depth=*/0);
}

// ---------------------------------------------------------------------------
// Main visitor
// ---------------------------------------------------------------------------

class ConcurrencyGateVisitor : public RecursiveASTVisitor<ConcurrencyGateVisitor> {
    struct ArgStackProv {
        bool lval_local = false;
        bool ptr_local = false;
        bool rw_local = false;
        bool agg_local = false;
    };

    ASTContext& context;
    std::string checkout;
    llvm::DenseSet<std::pair<unsigned, unsigned>> reported;
    llvm::SmallPtrSet<const CXXConstructExpr*, 16> detached_thread_ctors;
    llvm::SmallPtrSet<const FunctionDecl*, 32> signal_handlers;
    llvm::DenseSet<const FunctionDecl*> analyzed_thread_cfg_fns;
    llvm::DenseSet<const FunctionDecl*> analyzed_stack_cfg_fns;
    llvm::DenseSet<const FunctionDecl*> analyzed_cfg_fns;
    llvm::DenseSet<const FunctionDecl*> visited_lambda_specs;
    llvm::DenseMap<const Expr*, ArgStackProv> cfg_arg_prov;
    llvm::DenseSet<const CXXRecordDecl*> cfg_analyzed_lambdas;
    llvm::DenseSet<std::pair<const CXXRecordDecl*, unsigned>> lambda_cap_escapes_stack;
    llvm::DenseMap<const CXXMethodDecl*, LambdaCallOpSummary> lambda_call_op_summaries;
    llvm::DenseMap<std::pair<const FunctionDecl*, unsigned>, RValueParamEffect> rvalue_param_cache;

    RValueParamEffect get_rvalue_param_effect(const FunctionDecl* callee, unsigned param_idx) {
        return analyze_rvalue_param_effect(context, callee, param_idx, &rvalue_param_cache);
    }

    const LambdaCallOpSummary& get_lambda_call_op_summary(const CXXMethodDecl* md) {
        const CXXMethodDecl* key =
            md ? cast<CXXMethodDecl>(md->getCanonicalDecl()) : nullptr;
        auto [it, inserted] = lambda_call_op_summaries.try_emplace(key);
        if (inserted) {
            it->second = analyze_lambda_call_op_guard_effects(context, md);
        }
        return it->second;
    }

    void report(SourceLocation loc, SourceRange range, DiagKind kind, llvm::StringRef message) {
        if (loc.isInvalid()) return;
        const auto& sm = context.getSourceManager();
        const SourceLocation exp_loc = sm.getExpansionLoc(loc);
        if (!safecpp_plugin::is_in_scope(context, checkout, exp_loc)) return;
        if (!reported.insert({exp_loc.getRawEncoding(), static_cast<unsigned>(kind)}).second) {
            return;
        }
        warnings.report(context, exp_loc, message, sm.getExpansionRange(range));
    }

    // -----------------------------------------------------------------------
    // Check (a) implementation
    // -----------------------------------------------------------------------

    void check_record_lambda_fields(QualType ty,
                                    SourceLocation loc,
                                    SourceRange range,
                                    bool check_stack,
                                    llvm::SmallPtrSetImpl<const CXXRecordDecl*>& visited_lambdas,
                                    llvm::SmallPtrSetImpl<const RecordDecl*>& visited_records) {
        if (ty.isNull() || ty->isDependentType()) return;
        ty = unwrap_array_type(context, ty.getNonReferenceType());
        if (ty->isPointerType() || ty->isReferenceType()) return;

        const RecordDecl* rd = ty->getAsRecordDecl();
        if (!rd) return;
        const RecordDecl* def = rd->getDefinition();
        const RecordDecl* key = def ? def : cast<RecordDecl>(rd->getCanonicalDecl());
        if (const auto* cxx = dyn_cast_or_null<CXXRecordDecl>(def); cxx && cxx->isLambda()) {
            check_lambda_closure(cxx, loc, range, /*is_inline_lambda=*/false, check_stack,
                                 visited_lambdas);
            return;
        }
        if (!visited_records.insert(key).second) return;

        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            QualType handle_elem;
            const StdSharedHandleKind handle_kind = classify_std_shared_handle(cxx, handle_elem);
            if (handle_kind == StdSharedHandleKind::NonOwningBorrow) {
                return;
            }
            if (handle_kind == StdSharedHandleKind::SharedOwnership) {
                if (!handle_elem->isPointerType() && !handle_elem->isReferenceType()) {
                    check_record_lambda_fields(handle_elem, loc, range, check_stack,
                                               visited_lambdas, visited_records);
                }
                return;
            }
            llvm::SmallVector<QualType, 4> owning_args;
            if (collect_std_owning_type_args(cxx, owning_args)) {
                for (QualType elem : owning_args) {
                    if (!elem->isPointerType() && !elem->isReferenceType()) {
                        check_record_lambda_fields(elem, loc, range, check_stack, visited_lambdas,
                                                   visited_records);
                    }
                }
                return;
            }
        }

        if (!def) return;
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(def)) {
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                check_record_lambda_fields(base.getType(), loc, range, check_stack, visited_lambdas,
                                           visited_records);
            }
        }
        for (const FieldDecl* field : def->fields()) {
            QualType fty = field->getType();
            if (!fty->isPointerType() && !fty->isReferenceType()) {
                check_record_lambda_fields(fty, loc, range, check_stack, visited_lambdas,
                                           visited_records);
            }
        }
    }

    void check_lambda_closure(const CXXRecordDecl* rd,
                              SourceLocation spawn_loc,
                              SourceRange spawn_range,
                              bool is_inline_lambda,
                              bool check_stack,
                              llvm::SmallPtrSetImpl<const CXXRecordDecl*>& visited) {
        if (!rd || !rd->isLambda()) return;
        if (visited.size() >= 16) return;
        const CXXRecordDecl* canon = rd->getCanonicalDecl();
        if (!visited.insert(canon).second) return;
        const bool has_cfg_caps = cfg_analyzed_lambdas.count(canon) > 0;
        unsigned cap_idx = 0;
        for (const LambdaCapture& cap : rd->captures()) {
            const unsigned cur_cap_idx = cap_idx++;
            const bool use_cap_loc = is_inline_lambda && cap.getLocation().isValid();
            const SourceLocation loc = use_cap_loc ? cap.getLocation() : spawn_loc;
            const SourceRange range = use_cap_loc ? SourceRange(loc, loc) : spawn_range;
            const LambdaCaptureKind kind = cap.getCaptureKind();

            if (kind == LCK_ByCopy && cap.capturesVariable()) {
                const ValueDecl* vd = cap.getCapturedVar();
                if (!vd) continue;
                const QualType vty = vd->getType().getNonReferenceType();
                // Recursively inspect captured lambda closures (direct, copied/moved,
                // init-captured, or nested) for Send/Sync and stack-escape violations.
                if (const CXXRecordDecl* cap_rd = vty->getAsCXXRecordDecl();
                    cap_rd && cap_rd->isLambda()) {
                    check_lambda_closure(cap_rd, loc, range, /*is_inline_lambda=*/false,
                                         check_stack, visited);
                    continue;
                }
                if (type_is_not_send(context, vty)) {
                    report(loc, range, DiagKind::NotSend, kDiagNotSend);
                }
                // Captured pointer (init-capture or ordinary by-value local pointer)
                // or reference_wrapper or shared_ptr
                if (vty->isPointerType()) {
                    if (type_shares_not_sync(context, vty->getPointeeType())) {
                        report(loc, range, DiagKind::NotSync, kDiagNotSync);
                    }
                    if (check_stack) {
                        if (has_cfg_caps) {
                            if (lambda_cap_escapes_stack.count({canon, cur_cap_idx})) {
                                report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                            }
                        } else if (const auto* var = dyn_cast<VarDecl>(vd);
                                   var && !isa<ParmVarDecl>(var) &&
                                   (var->isInitCapture() || var->hasLocalStorage()) &&
                                   expr_points_to_local_stack(var->getInit(), context)) {
                            report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                        }
                    }
                } else if (auto inner = get_std_template_first_type_arg(vty, "reference_wrapper")) {
                    if (type_shares_not_sync(context, *inner)) {
                        report(loc, range, DiagKind::NotSync, kDiagNotSync);
                    }
                    if (check_stack) {
                        if (has_cfg_caps) {
                            if (lambda_cap_escapes_stack.count({canon, cur_cap_idx})) {
                                report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                            }
                        } else if (const auto* var = dyn_cast<VarDecl>(vd);
                                   var && !isa<ParmVarDecl>(var) &&
                                   (var->isInitCapture() || var->hasLocalStorage()) &&
                                   expr_ref_wrapper_targets_local_stack(var->getInit(), context)) {
                            report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                        }
                    }
                } else if (auto inner = get_std_template_first_type_arg(vty, "shared_ptr")) {
                    if (type_shares_not_sync(context, *inner)) {
                        report(loc, range, DiagKind::NotSync, kDiagNotSync);
                    }
                    llvm::SmallPtrSet<const RecordDecl*, 8> visited_records;
                    check_record_lambda_fields(*inner, loc, range, check_stack, visited,
                                               visited_records);
                } else {
                    if (record_shares_not_sync(context, vty)) {
                        report(loc, range, DiagKind::NotSync, kDiagNotSync);
                    }
                    if (check_stack && type_can_hold_stack_prov(context, vty)) {
                        if (has_cfg_caps) {
                            if (lambda_cap_escapes_stack.count({canon, cur_cap_idx})) {
                                report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                            }
                        } else if (const auto* var = dyn_cast<VarDecl>(vd);
                                   var && !isa<ParmVarDecl>(var) &&
                                   (var->isInitCapture() || var->hasLocalStorage()) &&
                                   expr_agg_carries_local_stack(var->getInit(), context)) {
                            report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                        }
                    }
                    llvm::SmallPtrSet<const RecordDecl*, 8> visited_records;
                    check_record_lambda_fields(vty, loc, range, check_stack, visited,
                                               visited_records);
                }
            } else if (kind == LCK_ByRef && cap.capturesVariable()) {
                const ValueDecl* vd = cap.getCapturedVar();
                if (!vd) continue;
                const QualType vty = vd->getType().getNonReferenceType();
                if (type_shares_not_sync(context, vty)) {
                    report(loc, range, DiagKind::NotSync, kDiagNotSync);
                }
                if (check_stack) {
                    if (has_cfg_caps) {
                        if (lambda_cap_escapes_stack.count({canon, cur_cap_idx})) {
                            report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                        }
                    } else if (is_local_stack_var(vd)) {
                        report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                    } else if (const auto* var = dyn_cast<VarDecl>(vd);
                               var && !isa<ParmVarDecl>(var) &&
                               (var->isInitCapture() || var->hasLocalStorage()) &&
                               var->getType()->isReferenceType() &&
                               expr_is_local_stack_lvalue(var->getInit(), context)) {
                        report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                    }
                }
            } else if (kind == LCK_This) {
                QualType pointee_ty;
                llvm::DenseMap<const ValueDecl*, FieldDecl*> capture_fields;
                FieldDecl* this_capture = nullptr;
                rd->getCaptureFields(capture_fields, this_capture);
                if (this_capture && this_capture->getType()->isPointerType()) {
                    pointee_ty = this_capture->getType()->getPointeeType();
                } else {
                    for (const DeclContext* dc = rd->getDeclContext(); dc; dc = dc->getParent()) {
                        if (const auto* method = dyn_cast<CXXMethodDecl>(dc)) {
                            const CXXRecordDecl* enclosing = method->getParent();
                            if (enclosing && !enclosing->isLambda()) {
                                pointee_ty = context.getCanonicalTagType(enclosing);
                                break;
                            }
                        } else if (const auto* parent_rd = dyn_cast<CXXRecordDecl>(dc);
                                   parent_rd && !parent_rd->isLambda()) {
                            pointee_ty = context.getCanonicalTagType(parent_rd);
                            break;
                        }
                    }
                }
                if (!pointee_ty.isNull() &&
                    (type_is_not_sync(context, pointee_ty) ||
                     record_shares_not_sync(context, pointee_ty))) {
                    report(loc, range, DiagKind::NotSync, kDiagNotSync);
                }
            } else if (kind == LCK_StarThis) {
                QualType enclosing_ty;
                llvm::DenseMap<const ValueDecl*, FieldDecl*> capture_fields;
                FieldDecl* this_capture = nullptr;
                rd->getCaptureFields(capture_fields, this_capture);
                if (this_capture) {
                    enclosing_ty = this_capture->getType().getNonReferenceType();
                } else {
                    for (const DeclContext* dc = rd->getDeclContext(); dc; dc = dc->getParent()) {
                        if (const auto* method = dyn_cast<CXXMethodDecl>(dc)) {
                            const CXXRecordDecl* enclosing = method->getParent();
                            if (enclosing && !enclosing->isLambda()) {
                                enclosing_ty = context.getCanonicalTagType(enclosing);
                                break;
                            }
                        } else if (const auto* parent_rd = dyn_cast<CXXRecordDecl>(dc);
                                   parent_rd && !parent_rd->isLambda()) {
                            enclosing_ty = context.getCanonicalTagType(parent_rd);
                            break;
                        }
                    }
                }
                if (!enclosing_ty.isNull()) {
                    if (type_is_not_send(context, enclosing_ty)) {
                        report(loc, range, DiagKind::NotSend, kDiagNotSend);
                    }
                    if (record_shares_not_sync(context, enclosing_ty)) {
                        report(loc, range, DiagKind::NotSync, kDiagNotSync);
                    }
                    llvm::SmallPtrSet<const RecordDecl*, 8> visited_records;
                    check_record_lambda_fields(enclosing_ty, loc, range, check_stack, visited,
                                               visited_records);
                }
            }
        }
        visited.erase(canon);
    }

    void check_lambda_closure(const CXXRecordDecl* rd,
                              SourceLocation spawn_loc,
                              SourceRange spawn_range,
                              bool is_inline_lambda,
                              bool check_stack) {
        llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited;
        check_lambda_closure(rd, spawn_loc, spawn_range, is_inline_lambda, check_stack, visited);
    }

    void check_thread_arg(const Expr* arg,
                          SourceLocation spawn_loc,
                          SourceRange spawn_range,
                          bool check_stack,
                          bool is_pthread_arg,
                          bool param_is_lval_ref,
                          bool force_loc = false,
                          unsigned depth = 0) {
        if (!arg || depth > 8 || arg->isTypeDependent() || arg->isValueDependent()) return;

        bool is_default_expr = force_loc;
        SourceLocation loc = spawn_loc;
        SourceRange range = spawn_range;
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(arg)) {
            is_default_expr = true;
            if (!force_loc && dae->getUsedLocation().isValid()) {
                loc = dae->getUsedLocation();
            }
            arg = dae->getExpr();
            if (!arg || arg->isTypeDependent() || arg->isValueDependent()) return;
        } else if (const auto* die = dyn_cast<CXXDefaultInitExpr>(arg)) {
            is_default_expr = true;
            arg = die->getExpr();
            if (!arg || arg->isTypeDependent() || arg->isValueDependent()) return;
        } else if (!force_loc) {
            if (arg->getExprLoc().isValid()) loc = arg->getExprLoc();
            if (arg->getSourceRange().isValid()) range = arg->getSourceRange();
        }

        const auto cfg_it = cfg_arg_prov.find(arg);
        const bool has_cfg_prov = cfg_it != cfg_arg_prov.end();

        const Expr* stripped = is_pthread_arg ? strip_void_ptr_casts(arg) : strip_wrappers(arg);
        if (!stripped || stripped->isTypeDependent()) return;
        const QualType ty = stripped->getType().getNonReferenceType();

        // Explicit lvalue-reference parameter on SAFECPP_SPAWN_THREAD function:
        // verify the referenced variable's lifetime and Sync-ness BEFORE any
        // std::ref/pointer/handle/lambda value branch can return early, while still
        // inspecting any pointee/handle/lambda properties below.
        if (param_is_lval_ref) {
            if (type_shares_not_sync(context, ty)) {
                report(loc, range, DiagKind::NotSync, kDiagNotSync);
            }
            if (check_stack &&
                (has_cfg_prov ? (cfg_it->second.lval_local || cfg_it->second.agg_local)
                              : (expr_is_local_stack_lvalue(arg, context) ||
                                 expr_agg_carries_local_stack(stripped, context)))) {
                report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
            }
        }

        // 1. std::ref(x) / std::cref(x)
        const Expr* ref_inner = nullptr;
        if (is_std_ref_or_cref_call(arg, ref_inner)) {
            if (ref_inner && !ref_inner->isTypeDependent()) {
                QualType inner_ty = ref_inner->getType();
                if (auto wrapped = get_std_template_first_type_arg(inner_ty, "reference_wrapper")) {
                    inner_ty = *wrapped;
                }
                if (type_shares_not_sync(context, inner_ty)) {
                    report(loc, range, DiagKind::NotSync, kDiagNotSync);
                }
                if (check_stack &&
                    (has_cfg_prov ? cfg_it->second.rw_local
                                  : expr_ref_wrapper_targets_local_stack(arg, context))) {
                    report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                }
            }
            return;
        }

        // 2. Lambda expression or variable holding a lambda closure.
        if (const CXXRecordDecl* rd = ty->getAsCXXRecordDecl(); rd && rd->isLambda()) {
            const bool is_inline = !is_default_expr && isa<LambdaExpr>(stripped);
            check_lambda_closure(rd, loc, range, is_inline, check_stack);
            return;
        }

        // 3. std::reference_wrapper<T>
        if (auto inner = get_std_template_first_type_arg(ty, "reference_wrapper")) {
            if (type_shares_not_sync(context, *inner)) {
                report(loc, range, DiagKind::NotSync, kDiagNotSync);
            }
            if (check_stack &&
                (has_cfg_prov ? cfg_it->second.rw_local
                              : expr_ref_wrapper_targets_local_stack(stripped, context))) {
                report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
            }
            return;
        }

        // 4. std::shared_ptr<T>
        if (auto inner = get_std_template_first_type_arg(ty, "shared_ptr")) {
            if (type_shares_not_sync(context, *inner)) {
                report(loc, range, DiagKind::NotSync, kDiagNotSync);
            }
            if (type_is_not_send(context, *inner)) {
                report(loc, range, DiagKind::NotSend, kDiagNotSend);
            }
            llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_lambdas;
            llvm::SmallPtrSet<const RecordDecl*, 8> visited_records;
            check_record_lambda_fields(*inner, loc, range, check_stack, visited_lambdas,
                                       visited_records);
            return;
        }

        // 5. Pointer argument (including &x, local array decay, or void* in pthread_create)
        if (ty->isPointerType() || ty->isArrayType()) {
            const QualType pointee =
                ty->isPointerType() ? ty->getPointeeType() : unwrap_array_type(context, ty);
            if (type_shares_not_sync(context, pointee)) {
                report(loc, range, DiagKind::NotSync, kDiagNotSync);
            }
            if (is_pthread_arg && type_is_not_send(context, pointee)) {
                report(loc, range, DiagKind::NotSend, kDiagNotSend);
            }
            if (check_stack &&
                (has_cfg_prov ? cfg_it->second.ptr_local
                              : expr_points_to_local_stack(arg, context))) {
                report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
            }
            return;
        }

        // 6. Explicit lvalue-reference parameter already checked above; do not
        // apply by-value transfer (NotSend) rules to a borrowed reference.
        if (param_is_lval_ref) {
            return;
        }

        // 7. Value / move / copy transfer across thread boundary
        if (type_is_not_send(context, ty)) {
            report(loc, range, DiagKind::NotSend, kDiagNotSend);
        }
        if (record_shares_not_sync(context, ty)) {
            report(loc, range, DiagKind::NotSync, kDiagNotSync);
        }
        if (check_stack &&
            (has_cfg_prov ? cfg_it->second.agg_local
                          : expr_agg_carries_local_stack(stripped, context))) {
            report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
        }
        llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_lambdas;
        llvm::SmallPtrSet<const RecordDecl*, 8> visited_records;
        check_record_lambda_fields(ty, loc, range, check_stack, visited_lambdas, visited_records);

        // Inspect aggregate initializers (including CXXDefaultInitExpr for omitted
        // fields) so type-erased pointer fields (e.g. `void* p = &global_cell;`)
        // or local stack addresses embedded in aggregate args are also checked.
        const Expr* init_expr = stripped;
        while (const auto* fce = dyn_cast_or_null<CXXFunctionalCastExpr>(init_expr)) {
            init_expr = strip_wrappers(fce->getSubExpr());
        }
        if (const auto* ile = dyn_cast_or_null<InitListExpr>(init_expr)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (sem) {
                const RecordDecl* agg_rd = sem->getType()->getAsRecordDecl();
                if (agg_rd && !agg_rd->isUnion()) {
                    unsigned idx = 0;
                    if (const auto* cxx_agg = dyn_cast<CXXRecordDecl>(agg_rd)) {
                        for (unsigned b = 0; b < cxx_agg->getNumBases() && idx < sem->getNumInits();
                             ++b, ++idx) {
                            check_thread_arg(sem->getInit(idx), loc, range, check_stack,
                                             /*is_pthread_arg=*/false,
                                             /*param_is_lval_ref=*/false,
                                             /*force_loc=*/true, depth + 1);
                        }
                    }
                    for (const FieldDecl* fd : agg_rd->fields()) {
                        if (fd->isUnnamedBitField()) continue;
                        if (idx >= sem->getNumInits()) break;
                        const bool field_ref = fd->getType()->isReferenceType();
                        check_thread_arg(sem->getInit(idx), loc, range, check_stack,
                                         /*is_pthread_arg=*/false, field_ref,
                                         /*force_loc=*/true, depth + 1);
                        ++idx;
                    }
                    for (; idx < sem->getNumInits(); ++idx) {
                        check_thread_arg(sem->getInit(idx), loc, range, check_stack,
                                         /*is_pthread_arg=*/false, /*param_is_lval_ref=*/false,
                                         /*force_loc=*/true, depth + 1);
                    }
                } else if (agg_rd && agg_rd->isUnion()) {
                    const FieldDecl* ufd = sem->getInitializedFieldInUnion();
                    const bool field_ref = ufd && ufd->getType()->isReferenceType();
                    for (const Expr* elem : sem->inits()) {
                        check_thread_arg(elem, loc, range, check_stack,
                                         /*is_pthread_arg=*/false, field_ref,
                                         /*force_loc=*/true, depth + 1);
                    }
                } else {
                    for (const Expr* elem : sem->inits()) {
                        check_thread_arg(elem, loc, range, check_stack,
                                         /*is_pthread_arg=*/false, /*param_is_lval_ref=*/false,
                                         /*force_loc=*/true, depth + 1);
                    }
                }
                if (const Expr* filler = sem->getArrayFiller()) {
                    check_thread_arg(filler, loc, range, check_stack,
                                     /*is_pthread_arg=*/false, /*param_is_lval_ref=*/false,
                                     /*force_loc=*/true, depth + 1);
                }
            }
        }
    }

    // Model target-parameter conversions for arguments forwarded through
    // `std::invoke` / `std::invoke_r` (whose inner `std::__invoke_impl`
    // conversions are intentionally not traversed).
    void check_invoked_thread_arg(const Expr* arg,
                                  const FunctionDecl* target_fn,
                                  unsigned param_idx,
                                  SourceLocation spawn_loc,
                                  SourceRange spawn_range,
                                  bool check_stack,
                                  bool is_pthread_arg) {
        if (!arg || arg->isTypeDependent() || arg->isValueDependent()) return;
        if (!target_fn || param_idx >= target_fn->getNumParams()) {
            check_thread_arg(arg, spawn_loc, spawn_range, check_stack, is_pthread_arg,
                             /*param_is_lval_ref=*/false);
            return;
        }
        const ParmVarDecl* param = target_fn->getParamDecl(param_idx);
        if (!param || param->getType().isNull() || param->getType()->isDependentType()) {
            check_thread_arg(arg, spawn_loc, spawn_range, check_stack, is_pthread_arg,
                             /*param_is_lval_ref=*/false);
            return;
        }

        const QualType param_ty = param->getType();
        const bool param_ref = !is_pthread_arg && param_is_explicit_ref(target_fn, param_idx);
        const QualType target_ty = param_ty.getNonReferenceType();

        SourceLocation loc = spawn_loc;
        SourceRange range = spawn_range;
        if (arg->getExprLoc().isValid()) loc = arg->getExprLoc();
        if (arg->getSourceRange().isValid()) range = arg->getSourceRange();

        const Expr* stripped = is_pthread_arg ? strip_void_ptr_casts(arg) : strip_wrappers(arg);
        if (!stripped || stripped->isTypeDependent()) return;
        const QualType arg_ty = stripped->getType().getNonReferenceType();
        const auto arg_rw_inner = get_std_template_first_type_arg(arg_ty, "reference_wrapper");
        const auto target_rw_inner =
            get_std_template_first_type_arg(target_ty, "reference_wrapper");

        const auto cfg_it = cfg_arg_prov.find(arg);
        const bool has_cfg_prov = cfg_it != cfg_arg_prov.end();

        // Case A: Target parameter is an explicit reference (T&, const T&, or non-forwarding T&&).
        if (param_ref) {
            const bool target_is_rval_ref = param_ty->isRValueReferenceType();

            // Subcase A1: Argument is a std::reference_wrapper<U> converting via operator U&()
            // to bind a reference parameter that is not itself a reference to reference_wrapper.
            if (arg_rw_inner && !types_are_reference_compatible(context, target_ty, arg_ty)) {
                const QualType unwrapped_ty = arg_rw_inner->getNonReferenceType();
                const bool ref_compat =
                    types_are_reference_compatible(context, target_ty, unwrapped_ty);
                const bool materializes_temp =
                    target_is_rval_ref
                        ? !has_ref_compatible_conversion_op(context, target_ty, unwrapped_ty,
                                                            /*target_is_rval_ref=*/true)
                        : (!ref_compat &&
                           !has_ref_compatible_conversion_op(context, target_ty, unwrapped_ty,
                                                             /*target_is_rval_ref=*/false));
                if (materializes_temp && check_stack) {
                    report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                }
                if (!ref_compat && type_shares_not_sync(context, target_ty)) {
                    report(loc, range, DiagKind::NotSync, kDiagNotSync);
                }
                if (const Expr* inner_expr = unwrap_inline_ref_wrapper(arg)) {
                    check_thread_arg(inner_expr, loc, range, check_stack,
                                     /*is_pthread_arg=*/false, /*param_is_lval_ref=*/true,
                                     /*force_loc=*/true);
                    return;
                }
                if (type_shares_not_sync(context, unwrapped_ty)) {
                    report(loc, range, DiagKind::NotSync, kDiagNotSync);
                }
                if (check_stack) {
                    const Expr* ref_inner = nullptr;
                    const Expr* rw_expr = is_std_ref_or_cref_call(arg, ref_inner) ? arg : stripped;
                    const bool rw_local =
                        has_cfg_prov ? cfg_it->second.rw_local
                                     : expr_ref_wrapper_targets_local_stack(rw_expr, context);
                    if (rw_local) {
                        report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                    }
                }
                if (const CXXRecordDecl* rd = unwrapped_ty->getAsCXXRecordDecl();
                    rd && rd->isLambda()) {
                    check_lambda_closure(rd, loc, range, /*is_inline_lambda=*/false, check_stack);
                } else if (auto sp_inner =
                               get_std_template_first_type_arg(unwrapped_ty, "shared_ptr")) {
                    if (type_shares_not_sync(context, *sp_inner)) {
                        report(loc, range, DiagKind::NotSync, kDiagNotSync);
                    }
                    if (type_is_not_send(context, *sp_inner)) {
                        report(loc, range, DiagKind::NotSend, kDiagNotSend);
                    }
                    llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_lambdas;
                    llvm::SmallPtrSet<const RecordDecl*, 8> visited_records;
                    check_record_lambda_fields(*sp_inner, loc, range, check_stack, visited_lambdas,
                                               visited_records);
                }
                return;
            }

            // Subcase A2: Direct reference binding to `arg` (or to reference_wrapper itself).
            const bool ref_compat = types_are_reference_compatible(context, target_ty, arg_ty);
            bool materializes_temp = false;
            if (!ref_compat) {
                materializes_temp = !has_ref_compatible_conversion_op(context, target_ty, arg_ty,
                                                                      target_is_rval_ref);
            } else if (target_is_rval_ref && arg->isLValue()) {
                materializes_temp = !has_ref_compatible_conversion_op(context, target_ty, arg_ty,
                                                                      /*target_is_rval_ref=*/true);
            } else if (!arg->isGLValue()) {
                materializes_temp = true;
            }
            if (materializes_temp && check_stack) {
                report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
            }
            if (!ref_compat && type_shares_not_sync(context, target_ty)) {
                report(loc, range, DiagKind::NotSync, kDiagNotSync);
            }
            check_thread_arg(arg, spawn_loc, spawn_range, check_stack, /*is_pthread_arg=*/false,
                             /*param_is_lval_ref=*/true);
            return;
        }

        // Deduced forwarding reference parameter (e.g. template <class T> void spawn(T&&)):
        // preserve existing forwarding semantics.
        if (param_ty->isReferenceType()) {
            check_thread_arg(arg, spawn_loc, spawn_range, check_stack, is_pthread_arg,
                             /*param_is_lval_ref=*/false);
            return;
        }

        // Case B: Non-reference by-value target parameter `target_ty`.
        const Expr* cur_arg = arg;
        const Expr* cur_stripped = stripped;
        QualType cur_ty = arg_ty;
        bool unwrapped_from_ref = false;

        if (arg_rw_inner && !target_rw_inner) {
            if (const Expr* inner_expr = unwrap_inline_ref_wrapper(arg)) {
                cur_arg = inner_expr;
                cur_stripped = is_pthread_arg ? strip_void_ptr_casts(cur_arg)
                                              : strip_wrappers(cur_arg);
                if (!cur_stripped || cur_stripped->isTypeDependent()) return;
                cur_ty = cur_stripped->getType().getNonReferenceType();
                unwrapped_from_ref = true;
            } else {
                // Non-inline std::reference_wrapper<U> variable converted to by-value `target_ty`.
                const QualType u_ty = arg_rw_inner->getNonReferenceType();
                if (const CXXRecordDecl* rd = u_ty->getAsCXXRecordDecl(); rd && rd->isLambda()) {
                    check_lambda_closure(rd, loc, range, /*is_inline_lambda=*/false, check_stack);
                } else if (auto sp_inner =
                               get_std_template_first_type_arg(u_ty, "shared_ptr")) {
                    if (type_shares_not_sync(context, *sp_inner)) {
                        report(loc, range, DiagKind::NotSync, kDiagNotSync);
                    }
                    if (type_is_not_send(context, *sp_inner)) {
                        report(loc, range, DiagKind::NotSend, kDiagNotSend);
                    }
                    llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_lambdas;
                    llvm::SmallPtrSet<const RecordDecl*, 8> visited_records;
                    check_record_lambda_fields(*sp_inner, loc, range, check_stack, visited_lambdas,
                                               visited_records);
                } else if (u_ty->isPointerType() || u_ty->isArrayType()) {
                    const QualType pointee = u_ty->isPointerType()
                                                 ? u_ty->getPointeeType()
                                                 : unwrap_array_type(context, u_ty);
                    if (type_shares_not_sync(context, pointee)) {
                        report(loc, range, DiagKind::NotSync, kDiagNotSync);
                    }
                    if (is_pthread_arg && type_is_not_send(context, pointee)) {
                        report(loc, range, DiagKind::NotSend, kDiagNotSend);
                    }
                } else {
                    if (type_is_not_send(context, u_ty) || type_is_not_send(context, target_ty)) {
                        report(loc, range, DiagKind::NotSend, kDiagNotSend);
                    }
                    if (record_shares_not_sync(context, u_ty) ||
                        record_shares_not_sync(context, target_ty)) {
                        report(loc, range, DiagKind::NotSync, kDiagNotSync);
                    }
                    llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_lambdas;
                    llvm::SmallPtrSet<const RecordDecl*, 8> visited_records;
                    check_record_lambda_fields(u_ty, loc, range, check_stack, visited_lambdas,
                                               visited_records);
                }
                if (auto sp_t = get_std_template_first_type_arg(target_ty, "shared_ptr")) {
                    if (type_shares_not_sync(context, *sp_t)) {
                        report(loc, range, DiagKind::NotSync, kDiagNotSync);
                    }
                    if (type_is_not_send(context, *sp_t)) {
                        report(loc, range, DiagKind::NotSend, kDiagNotSend);
                    }
                }
                if (check_stack &&
                    ((is_tracked_view_type(target_ty) && !is_tracked_view_type(u_ty) &&
                      (u_ty->isRecordType() || u_ty->isArrayType())) ||
                     (record_has_reference_field(context, target_ty) &&
                      !types_are_reference_compatible(context, target_ty, u_ty)))) {
                    const Expr* ref_inner = nullptr;
                    const Expr* rw_expr = is_std_ref_or_cref_call(arg, ref_inner) ? arg : stripped;
                    const bool rw_local =
                        has_cfg_prov ? cfg_it->second.rw_local
                                     : expr_ref_wrapper_targets_local_stack(rw_expr, context);
                    if (rw_local) {
                        report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
                    }
                }
                return;
            }
        }

        // Check converted target value type properties (e.g. implicit conversion to NotSend,
        // non-Sync-sharing record, or shared_ptr<NotSend/NotSync>).
        if (!types_are_reference_compatible(context, target_ty, cur_ty)) {
            if (auto sp_t = get_std_template_first_type_arg(target_ty, "shared_ptr")) {
                if (type_shares_not_sync(context, *sp_t)) {
                    report(loc, range, DiagKind::NotSync, kDiagNotSync);
                }
                if (type_is_not_send(context, *sp_t)) {
                    report(loc, range, DiagKind::NotSend, kDiagNotSend);
                }
            } else {
                if (type_is_not_send(context, target_ty)) {
                    report(loc, range, DiagKind::NotSend, kDiagNotSend);
                }
                if (record_shares_not_sync(context, target_ty)) {
                    report(loc, range, DiagKind::NotSync, kDiagNotSync);
                }
            }
        }

        const auto cur_cfg_it = cfg_arg_prov.find(cur_arg);
        const bool cur_has_cfg_prov = cur_cfg_it != cfg_arg_prov.end();
        auto cur_lval_is_local = [&]() -> bool {
            return cur_has_cfg_prov ? cur_cfg_it->second.lval_local
                                    : expr_is_local_stack_lvalue(cur_arg, context);
        };

        // Non-owning view parameter (std::string_view / std::span) initialized from a local
        // owning record (e.g. local std::string / std::vector / std::array or temporary).
        if (check_stack && is_tracked_view_type(target_ty) && !is_tracked_view_type(cur_ty) &&
            cur_ty->isRecordType() && cur_lval_is_local()) {
            report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
        }

        // Record parameter containing reference fields initialized by converting from a local.
        if (check_stack && record_has_reference_field(context, target_ty) &&
            !is_tracked_view_type(target_ty) && !target_rw_inner &&
            !types_are_reference_compatible(context, target_ty, cur_ty) && cur_lval_is_local()) {
            report(loc, range, DiagKind::StackAddr, kDiagStackAddr);
        }

        // Converting a stack pointer/array (e.g. `char local_buf[8]`) into an owning record
        // that cannot retain stack provenance (e.g. `std::string`) copies the data rather than
        // escaping the stack address. Still check lambda closures normally.
        const bool cur_is_lambda =
            cur_ty->getAsCXXRecordDecl() && cur_ty->getAsCXXRecordDecl()->isLambda();
        const bool owning_copy_suppresses_stack =
            !cur_is_lambda && target_ty->isRecordType() &&
            !type_can_hold_stack_prov(context, target_ty) &&
            !types_are_reference_compatible(context, target_ty, cur_ty);

        check_thread_arg(cur_arg, unwrapped_from_ref ? loc : spawn_loc,
                         unwrapped_from_ref ? range : spawn_range,
                         check_stack && !owning_copy_suppresses_stack, is_pthread_arg,
                         /*param_is_lval_ref=*/false, /*force_loc=*/unwrapped_from_ref);
    }

    // -----------------------------------------------------------------------
    // Check (b) implementation
    // -----------------------------------------------------------------------

    void check_atomic_load_order(const CallExpr* call, unsigned order_idx) {
        if (order_idx >= call->getNumArgs()) return;
        const auto order = extract_memory_order(context, call->getArg(order_idx));
        if (!order) return;
        if (*order == MemOrder::Release || *order == MemOrder::AcqRel) {
            report(call->getExprLoc(), call->getSourceRange(), DiagKind::AtomicLoad,
                   kDiagAtomicLoad);
        }
    }

    void check_atomic_store_order(const CallExpr* call, unsigned order_idx) {
        if (order_idx >= call->getNumArgs()) return;
        const auto order = extract_memory_order(context, call->getArg(order_idx));
        if (!order) return;
        if (*order == MemOrder::Consume || *order == MemOrder::Acquire ||
            *order == MemOrder::AcqRel) {
            report(call->getExprLoc(), call->getSourceRange(), DiagKind::AtomicStore,
                   kDiagAtomicStore);
        }
    }

    void check_atomic_cmpxchg_order(const CallExpr* call,
                                    unsigned succ_idx,
                                    unsigned fail_idx) {
        if (fail_idx >= call->getNumArgs()) return;
        const auto fail = extract_memory_order(context, call->getArg(fail_idx));
        if (!fail) return;
        if (*fail == MemOrder::Release || *fail == MemOrder::AcqRel) {
            report(call->getExprLoc(), call->getSourceRange(), DiagKind::AtomicCmpXchg,
                   kDiagAtomicCmpXchg);
            return;
        }
        if (context.getLangOpts().CPlusPlus17) return;
        const auto succ = extract_memory_order(context, call->getArg(succ_idx));
        if (!succ) return;
        if (is_invalid_cmpxchg_failure_order(*succ, *fail, /*is_cpp17_or_later=*/false)) {
            report(call->getExprLoc(), call->getSourceRange(), DiagKind::AtomicCmpXchg,
                   kDiagAtomicCmpXchg);
        }
    }

    void check_atomic_fence_order(const CallExpr* call, unsigned order_idx) {
        if (order_idx >= call->getNumArgs()) return;
        const auto order = extract_memory_order(context, call->getArg(order_idx));
        if (!order) return;
        if (*order == MemOrder::Relaxed) {
            report(call->getExprLoc(), call->getSourceRange(), DiagKind::RelaxedFence,
                   kDiagRelaxedFence);
        }
    }

    // -----------------------------------------------------------------------
    // Check (c) implementation: Signal handler async-signal-safety
    // -----------------------------------------------------------------------

    bool scan_type_destructor(QualType ty,
                              unsigned depth,
                              SourceLocation rloc,
                              SourceRange rrange,
                              llvm::SmallPtrSetImpl<const FunctionDecl*>& active,
                              llvm::SmallPtrSetImpl<const CXXRecordDecl*>& visited_records) {
        if (ty.isNull() || ty->isDependentType()) return false;
        ty = unwrap_array_type(context, ty);
        if (ty.isNull() || ty->isPointerType() || ty->isReferenceType()) return false;

        const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def || !def->hasNonTrivialDestructor()) return false;
        if (!visited_records.insert(def).second) return false;

        if (const CXXDestructorDecl* dtor = def->getDestructor()) {
            if (!dtor->isTrivial() && depth < 4) {
                if (scan_signal_callee(dtor, depth + 1, rloc, rrange, active)) {
                    return true;
                }
            }
        }

        for (const CXXBaseSpecifier& base : def->bases()) {
            if (scan_type_destructor(base.getType(), depth, rloc, rrange, active,
                                     visited_records)) {
                return true;
            }
        }

        if (!def->isUnion()) {
            for (const FieldDecl* field : def->fields()) {
                QualType fty = field->getType();
                if (!fty->isPointerType() && !fty->isReferenceType()) {
                    if (scan_type_destructor(fty, depth, rloc, rrange, active,
                                             visited_records)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    bool scan_signal_callee(const FunctionDecl* fn,
                            unsigned depth,
                            SourceLocation root_loc,
                            SourceRange root_range,
                            llvm::SmallPtrSetImpl<const FunctionDecl*>& active) {
        if (!fn || depth > 4) return false;
        const FunctionDecl* def = fn->getDefinition();
        if (!def) return false;
        const auto* ctor_def = dyn_cast<CXXConstructorDecl>(def);
        const bool has_ctor_inits = ctor_def && ctor_def->getNumCtorInitializers() > 0;
        if (!def->hasBody() && !has_ctor_inits) return false;
        if (!active.insert(def).second) return false;

        struct BodyScanner : public RecursiveASTVisitor<BodyScanner> {
            ConcurrencyGateVisitor& owner;
            unsigned depth;
            bool use_root_loc;
            SourceLocation root_loc;
            SourceRange root_range;
            llvm::SmallPtrSetImpl<const FunctionDecl*>& active;
            llvm::SmallPtrSet<const Expr*, 8> handled_temps;
            llvm::SmallPtrSet<const FieldDecl*, 8> active_default_inits;
            llvm::SmallPtrSet<const VarDecl*, 8> active_default_args;
            bool found_unsafe = false;

            BodyScanner(ConcurrencyGateVisitor& owner,
                        unsigned depth,
                        SourceLocation root_loc,
                        SourceRange root_range,
                        llvm::SmallPtrSetImpl<const FunctionDecl*>& active)
                : owner(owner),
                  depth(depth),
                  use_root_loc(depth > 0),
                  root_loc(root_loc),
                  root_range(root_range),
                  active(active) {}

            // Scan lambda capture initializers (which execute immediately when the
            // closure is constructed), while skipping the uninvoked lambda body and
            // local class declarations.
            bool TraverseLambdaExpr(LambdaExpr* le) {
                if (!le) return true;
                auto cap_it = le->capture_begin();
                auto cap_end = le->capture_end();
                for (Expr* init : le->capture_inits()) {
                    const LambdaCapture* cap = (cap_it != cap_end) ? &(*cap_it++) : nullptr;
                    if (!init) continue;
                    if (cap && (cap->getCaptureKind() == LCK_ByCopy ||
                                cap->getCaptureKind() == LCK_StarThis)) {
                        QualType field_ty;
                        if (cap->capturesVariable()) {
                            if (const ValueDecl* vd = cap->getCapturedVar()) {
                                field_ty = vd->getType().getNonReferenceType();
                            }
                        } else if (cap->getCaptureKind() == LCK_StarThis) {
                            field_ty = init->getType().getNonReferenceType();
                        }
                        if (!field_ty.isNull() &&
                            field_ty.getCanonicalType().getUnqualifiedType() ==
                                init->getType().getCanonicalType().getUnqualifiedType()) {
                            mark_elided_temp_init(init);
                        }
                    }
                    if (!TraverseStmt(init)) return false;
                }
                return true;
            }
            bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }

            // Skip unevaluated operands (sizeof, alignof, noexcept, decltype, typeof,
            // requires-expressions, static_assert, and non-polymorphic typeid).
            bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
            bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
            bool TraverseCXXTypeidExpr(CXXTypeidExpr* te) {
                if (!te || !te->isPotentiallyEvaluated()) return true;
                return TraverseStmt(te->getExprOperand());
            }
            bool TraverseRequiresExpr(RequiresExpr*) { return true; }
            bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
            bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
            bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
            bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }
            bool TraverseStaticAssertDecl(StaticAssertDecl*) { return true; }

            // Skip discarded `if constexpr` branches and compile-time-only `if consteval`
            // branches (a signal handler only ever executes at runtime).
            bool TraverseIfStmt(IfStmt* s) {
                if (!s) return true;
                if (s->isConsteval()) {
                    Stmt* active_branch = s->isNegatedConsteval() ? s->getThen() : s->getElse();
                    return active_branch ? TraverseStmt(active_branch) : true;
                }
                if (s->isConstexpr()) {
                    if (std::optional<Stmt*> non_discarded =
                            s->getNondiscardedCase(owner.context)) {
                        if (Stmt* init = s->getInit()) {
                            if (!TraverseStmt(init)) return false;
                        }
                        if (DeclStmt* cond_var = s->getConditionVariableDeclStmt()) {
                            if (!TraverseStmt(cond_var)) return false;
                        }
                        if (*non_discarded) {
                            if (!TraverseStmt(*non_discarded)) return false;
                        }
                        return true;
                    }
                }
                return RecursiveASTVisitor<BodyScanner>::TraverseIfStmt(s);
            }

            // Traverse the semantic form of InitListExpr (plus any array filler) so
            // omitted fields' CXXDefaultInitExpr and implicit CXXConstructExpr are
            // inspected alongside explicitly written initializers.
            bool TraverseInitListExpr(InitListExpr* ile) {
                if (!ile) return true;
                InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                if (!sem) {
                    return RecursiveASTVisitor<BodyScanner>::TraverseInitListExpr(ile);
                }
                if (!RecursiveASTVisitor<BodyScanner>::TraverseSynOrSemInitListExpr(sem)) {
                    return false;
                }
                if (Expr* filler = sem->getArrayFiller()) {
                    const bool prev_use_root = use_root_loc;
                    const SourceLocation prev_loc = root_loc;
                    const SourceRange prev_range = root_range;
                    const bool prev_found = found_unsafe;
                    if (!use_root_loc) {
                        use_root_loc = true;
                        if (ile->getBeginLoc().isValid()) {
                            root_loc = ile->getBeginLoc();
                            root_range = ile->getSourceRange();
                        }
                        found_unsafe = false;
                    }
                    const bool cont = TraverseStmt(filler);
                    const bool sub_found = found_unsafe;
                    if (!prev_use_root) {
                        use_root_loc = false;
                        root_loc = prev_loc;
                        root_range = prev_range;
                        found_unsafe = prev_found || sub_found;
                    }
                    return prev_use_root ? cont : true;
                }
                return true;
            }

            // RecursiveASTVisitor does not traverse CXXDefaultInitExpr::getExpr() by
            // default; descend into it while attributing any depth-0 finding to the
            // initialization site inside the signal handler.
            bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
                if (!die) return true;
                const Expr* sub = die->getExpr();
                if (!sub) return true;
                const FieldDecl* field = die->getField();
                if (field && !active_default_inits.insert(field->getCanonicalDecl()).second) {
                    return true;
                }
                const bool prev_use_root = use_root_loc;
                const SourceLocation prev_loc = root_loc;
                const SourceRange prev_range = root_range;
                const bool prev_found = found_unsafe;
                if (!use_root_loc) {
                    use_root_loc = true;
                    if (die->getBeginLoc().isValid()) {
                        root_loc = die->getBeginLoc();
                        root_range = die->getSourceRange();
                    }
                    found_unsafe = false;
                }
                const bool cont = TraverseStmt(const_cast<Expr*>(sub));
                const bool sub_found = found_unsafe;
                if (!prev_use_root) {
                    use_root_loc = false;
                    root_loc = prev_loc;
                    root_range = prev_range;
                    found_unsafe = prev_found || sub_found;
                }
                if (field) {
                    active_default_inits.erase(field->getCanonicalDecl());
                }
                return prev_use_root ? cont : true;
            }

            // Likewise descend into default argument expressions evaluated at call sites.
            bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* dae) {
                if (!dae) return true;
                const Expr* sub = dae->getExpr();
                if (!sub) return true;
                const ParmVarDecl* param = dae->getParam();
                if (param && !active_default_args.insert(param->getCanonicalDecl()).second) {
                    return true;
                }
                const bool prev_use_root = use_root_loc;
                const SourceLocation prev_loc = root_loc;
                const SourceRange prev_range = root_range;
                const bool prev_found = found_unsafe;
                if (!use_root_loc) {
                    use_root_loc = true;
                    if (dae->getUsedLocation().isValid()) {
                        root_loc = dae->getUsedLocation();
                        root_range = dae->getSourceRange();
                    }
                    found_unsafe = false;
                }
                const bool cont = TraverseStmt(const_cast<Expr*>(sub));
                const bool sub_found = found_unsafe;
                if (!prev_use_root) {
                    use_root_loc = false;
                    root_loc = prev_loc;
                    root_range = prev_range;
                    found_unsafe = prev_found || sub_found;
                }
                if (param) {
                    active_default_args.erase(param->getCanonicalDecl());
                }
                return prev_use_root ? cont : true;
            }

            bool report_unsafe(SourceLocation loc, SourceRange range) {
                found_unsafe = true;
                if (!use_root_loc) {
                    owner.report(loc, range, DiagKind::SignalUnsafe, kDiagSignalUnsafe);
                    return true;
                }
                owner.report(root_loc, root_range, DiagKind::SignalUnsafe, kDiagSignalUnsafe);
                return false;  // One report per top-level call site in handler.
            }

            void mark_elided_temp_init(const Expr* e) {
                while (e) {
                    if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                        e = ewc->getSubExpr();
                    } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
                        e = p->getSubExpr();
                    } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e);
                               fce && fce->getCastKind() == CK_NoOp) {
                        e = fce->getSubExpr();
                    } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(e);
                               ice && ice->getCastKind() == CK_NoOp) {
                        e = ice->getSubExpr();
                    } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                        handled_temps.insert(bte);
                        e = bte->getSubExpr();
                    } else if (const auto* toe = dyn_cast<CXXTemporaryObjectExpr>(e)) {
                        handled_temps.insert(toe);
                        break;
                    } else {
                        break;
                    }
                }
            }

            bool check_dtor_for_type(QualType ty, SourceLocation loc, SourceRange range) {
                const SourceLocation rloc = use_root_loc ? root_loc : loc;
                const SourceRange rrange = use_root_loc ? root_range : range;
                llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_records;
                if (owner.scan_type_destructor(ty, depth, rloc, rrange, active, visited_records)) {
                    found_unsafe = true;
                    if (use_root_loc) return false;
                }
                return true;
            }

            bool VisitVarDecl(const VarDecl* vd) {
                if (!vd || !vd->hasLocalStorage() || vd->getType()->isReferenceType()) {
                    return true;
                }
                if (const Expr* init = vd->getInit()) {
                    if (vd->getType().getCanonicalType().getUnqualifiedType() ==
                        init->getType().getCanonicalType().getUnqualifiedType()) {
                        mark_elided_temp_init(init);
                    }
                }
                return check_dtor_for_type(vd->getType(), vd->getLocation(), vd->getSourceRange());
            }

            bool VisitMaterializeTemporaryExpr(const MaterializeTemporaryExpr* mte) {
                if (!mte) return true;
                mark_elided_temp_init(mte->getSubExpr());
                return check_dtor_for_type(mte->getType(), mte->getBeginLoc(),
                                           mte->getSourceRange());
            }

            bool VisitCXXBindTemporaryExpr(const CXXBindTemporaryExpr* bte) {
                if (!bte || handled_temps.count(bte)) return true;
                mark_elided_temp_init(bte->getSubExpr());
                return check_dtor_for_type(bte->getType(), bte->getBeginLoc(),
                                           bte->getSourceRange());
            }

            bool VisitCXXTemporaryObjectExpr(const CXXTemporaryObjectExpr* toe) {
                if (!toe || handled_temps.count(toe)) return true;
                return check_dtor_for_type(toe->getType(), toe->getBeginLoc(),
                                           toe->getSourceRange());
            }

            bool VisitCXXNewExpr(const CXXNewExpr* ne) {
                if (is_reserved_placement_operator(ne->getOperatorNew())) return true;
                return report_unsafe(ne->getBeginLoc(), ne->getSourceRange());
            }

            bool VisitCXXDeleteExpr(const CXXDeleteExpr* de) {
                return report_unsafe(de->getBeginLoc(), de->getSourceRange());
            }

            bool VisitCXXConstructExpr(const CXXConstructExpr* ctor) {
                const CXXConstructorDecl* cd = ctor->getConstructor();
                if (!cd) return true;
                if (is_std_lock_guard_record(cd->getParent())) {
                    bool is_defer = false;
                    for (const Expr* a : ctor->arguments()) {
                        bool a_adopt = false;
                        bool a_defer = false;
                        if (a && is_adopt_or_defer_lock_tag(a->getType(), a_adopt, a_defer)) {
                            if (a_defer) {
                                is_defer = true;
                                break;
                            }
                        }
                    }
                    if (!is_defer && ctor->getNumArgs() > 0) {
                        return report_unsafe(ctor->getBeginLoc(), ctor->getSourceRange());
                    }
                }
                if (depth < 4) {
                    const SourceLocation rloc = use_root_loc ? root_loc : ctor->getBeginLoc();
                    const SourceRange rrange = use_root_loc ? root_range : ctor->getSourceRange();
                    if (owner.scan_signal_callee(cd, depth + 1, rloc, rrange, active)) {
                        found_unsafe = true;
                        if (use_root_loc) return false;
                    }
                }
                return true;
            }

            bool VisitCXXInheritedCtorInitExpr(const CXXInheritedCtorInitExpr* icie) {
                if (!icie) return true;
                const CXXConstructorDecl* cd = icie->getConstructor();
                if (!cd) return true;
                if (depth < 4) {
                    const SourceLocation rloc = use_root_loc ? root_loc : icie->getLocation();
                    const SourceRange rrange = use_root_loc ? root_range : icie->getSourceRange();
                    if (owner.scan_signal_callee(cd, depth + 1, rloc, rrange, active)) {
                        found_unsafe = true;
                        if (use_root_loc) return false;
                    }
                }
                return true;
            }

            bool check_callee(const FunctionDecl* callee,
                              SourceLocation call_loc,
                              SourceRange call_range,
                              bool& flagged_this_call) {
                if (!callee) return true;

                // Explicit destructor call (e.g. `p->~T()`): inspect both body and subobjects.
                if (const auto* dtor = dyn_cast<CXXDestructorDecl>(callee)) {
                    const bool prev_found = found_unsafe;
                    const bool cont = check_dtor_for_type(
                        owner.context.getCanonicalTagType(dtor->getParent()), call_loc, call_range);
                    if (found_unsafe && !prev_found) flagged_this_call = true;
                    return cont;
                }

                // Explicit allocation/deallocation operator calls (`operator new`, `operator new[]`,
                // `operator delete`, `operator delete[]`, global or class-specific) have no
                // identifier and library declarations have no body to scan. Reject them
                // consistently with `VisitCXXNewExpr`/`VisitCXXDeleteExpr`, while retaining the
                // exemption for the standard reserved non-allocating placement operators.
                if (is_allocation_or_deallocation_operator(callee)) {
                    if (is_reserved_placement_operator(callee)) {
                        return true;
                    }
                    flagged_this_call = true;
                    return report_unsafe(call_loc, call_range);
                }

                // Check std::*mutex*, std::unique_lock/shared_lock, and std::allocator methods.
                if (const auto* md = dyn_cast<CXXMethodDecl>(callee)) {
                    bool is_rec = false;
                    if (md->getIdentifier()) {
                        const llvm::StringRef mname = md->getName();
                        const bool is_unsafe_mutex_op =
                            is_std_mutex_record(md->getParent(), is_rec) &&
                            (mname == "lock" || mname == "try_lock" || mname == "try_lock_for" ||
                             mname == "try_lock_until" || mname == "unlock" ||
                             mname == "lock_shared" || mname == "try_lock_shared" ||
                             mname == "try_lock_shared_for" || mname == "try_lock_shared_until" ||
                             mname == "unlock_shared");
                        const bool is_unsafe_guard_op =
                            is_unique_or_shared_lock_record(md->getParent()) &&
                            (mname == "lock" || mname == "try_lock" || mname == "try_lock_for" ||
                             mname == "try_lock_until" || mname == "unlock");
                        const bool is_unsafe_allocator_op =
                            is_std_record_named(md->getParent(), "allocator") &&
                            (mname == "allocate" || mname == "allocate_at_least" ||
                             mname == "deallocate");
                        if (is_unsafe_mutex_op || is_unsafe_guard_op || is_unsafe_allocator_op) {
                            flagged_this_call = true;
                            return report_unsafe(call_loc, call_range);
                        }
                    }
                } else if (callee->getIdentifier() &&
                           is_global_or_std_context(callee->getDeclContext())) {
                    const llvm::StringRef fname = callee->getName();
                    if (is_non_async_signal_safe_fn(fname) ||
                        (is_in_std_namespace(callee->getDeclContext()) &&
                         (fname == "lock" || fname == "try_lock" || fname == "call_once"))) {
                        flagged_this_call = true;
                        return report_unsafe(call_loc, call_range);
                    }
                }

                // Recurse into callees in the same TU up to depth 4.
                if (depth < 4) {
                    const SourceLocation rloc = use_root_loc ? root_loc : call_loc;
                    const SourceRange rrange = use_root_loc ? root_range : call_range;
                    if (owner.scan_signal_callee(callee, depth + 1, rloc, rrange, active)) {
                        found_unsafe = true;
                        flagged_this_call = true;
                        if (use_root_loc) return false;
                    }
                }
                return true;
            }

            bool VisitCallExpr(const CallExpr* call) {
                const SourceLocation call_loc = call->getExprLoc();
                const SourceRange call_range = call->getSourceRange();
                const FunctionDecl* callee = call->getDirectCallee();
                if (!callee) {
                    for (const FunctionDecl* target :
                         extract_handler_functions(owner.context, call->getCallee())) {
                        bool flagged = false;
                        if (!check_callee(target, call_loc, call_range, flagged)) {
                            return false;
                        }
                        if (flagged) break;
                    }
                    return true;
                }

                // Unwrap std::invoke / std::invoke_r so constant function-pointer,
                // member-function-pointer, and lambda callees are checked directly
                // rather than being hidden behind template parameters.
                if (callee->getIdentifier() &&
                    (callee->getName() == "invoke" || callee->getName() == "invoke_r") &&
                    is_in_std_namespace(callee->getDeclContext()) && call->getNumArgs() >= 1) {
                    const Expr* fn_arg = call->getArg(0);
                    const Expr* ref_inner = nullptr;
                    if (is_std_ref_or_cref_call(fn_arg, ref_inner) && ref_inner) {
                        fn_arg = ref_inner;
                    }
                    llvm::SmallVector<const FunctionDecl*, 2> targets =
                        extract_handler_functions(owner.context, fn_arg);
                    if (targets.empty()) {
                        if (const Expr* stripped = strip_wrappers(fn_arg)) {
                            const QualType arg_ty = stripped->getType().getNonReferenceType();
                            if (const CXXRecordDecl* rd = arg_ty->getAsCXXRecordDecl();
                                rd && rd->isLambda()) {
                                if (const CXXMethodDecl* call_op =
                                        resolve_invoked_record_call_op(owner.context, call, rd);
                                    call_op && !call_op->isDependentContext()) {
                                    targets.push_back(call_op->getDefinition()
                                                          ? call_op->getDefinition()
                                                          : call_op->getCanonicalDecl());
                                }
                            }
                        }
                    }
                    for (const FunctionDecl* target : targets) {
                        bool flagged = false;
                        if (!check_callee(target, call_loc, call_range, flagged)) {
                            return false;
                        }
                        if (flagged) return true;
                    }
                }

                bool flagged = false;
                return check_callee(callee, call_loc, call_range, flagged);
            }
        };

        BodyScanner scanner(*this, depth, root_loc, root_range, active);
        if (ctor_def) {
            for (const CXXCtorInitializer* init : ctor_def->inits()) {
                if (!init) continue;
                if (const Expr* init_expr = init->getInit()) {
                    scanner.TraverseStmt(const_cast<Expr*>(init_expr));
                    if (scanner.found_unsafe && depth > 0) break;
                }
            }
        }
        if ((!scanner.found_unsafe || depth == 0) && def->hasBody()) {
            scanner.TraverseStmt(def->getBody());
        }
        if (!scanner.found_unsafe && depth > 0) {
            for (const ParmVarDecl* param : def->parameters()) {
                if (!param || param->getType()->isReferenceType()) continue;
                llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_records;
                if (scan_type_destructor(param->getType(), depth, root_loc, root_range, active,
                                         visited_records)) {
                    scanner.found_unsafe = true;
                    break;
                }
            }
        }
        active.erase(def);
        return scanner.found_unsafe;
    }

    // -----------------------------------------------------------------------
    // Check (d.1) implementation: Unnamed temporary lock guard statements
    // -----------------------------------------------------------------------

    void check_discarded_stmt_for_temp_lock(const Stmt* s) {
        if (!s) return;
        const auto* expr = dyn_cast<Expr>(s);
        if (!expr) return;
        while (expr) {
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(expr)) {
                expr = ewc->getSubExpr();
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
                expr = bte->getSubExpr();
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(expr)) {
                expr = mte->getSubExpr();
            } else if (const auto* p = dyn_cast<ParenExpr>(expr)) {
                expr = p->getSubExpr();
            } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(expr)) {
                expr = ice->getSubExpr();
            } else if (const auto* ece = dyn_cast<ExplicitCastExpr>(expr)) {
                if (ece->getType()->isVoidType()) {
                    expr = ece->getSubExpr();
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        if (!expr) return;

        bool is_temp_lock_expr = false;
        if (isa<CXXTemporaryObjectExpr>(expr)) {
            is_temp_lock_expr = true;
        } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(expr)) {
            is_temp_lock_expr = true;
            (void)fce;
        }
        if (!is_temp_lock_expr) return;

        const CXXRecordDecl* rd = expr->getType()->getAsCXXRecordDecl();
        if (is_std_lock_guard_record(rd)) {
            report(expr->getBeginLoc(), expr->getSourceRange(), DiagKind::TempLockGuard,
                   kDiagTempLockGuard);
        }
    }

    // -----------------------------------------------------------------------
    // Check (d.2) implementation: CFG raw mutex lock/unlock analysis
    // -----------------------------------------------------------------------

    static LockVal get_lock_val(const MutexCfgState& state,
                                const MutexKey& key,
                                bool is_rec) {
        auto it = state.locks.find(key);
        if (it != state.locks.end()) {
            LockVal val = it->second;
            val.is_recursive = val.is_recursive || is_rec;
            return val;
        }
        return LockVal::unlocked(is_rec);
    }

    static LockVal get_effective_lock_val(const MutexCfgState& state,
                                          const MutexKey& key,
                                          bool is_rec) {
        LockVal val = get_lock_val(state, key, is_rec);
        for (const auto& [bte, tg] : state.temp_guards) {
            if (auto it = tg.acquired_guard.targets.find(key);
                it != tg.acquired_guard.targets.end()) {
                if (it->second.bits & AdoptedGuard::Owns) {
                    val.is_recursive = val.is_recursive || it->second.is_recursive;
                    for (uint8_t i = 0; i < it->second.own_count; ++i) {
                        val = val.on_lock(it->second.is_shared);
                    }
                }
            }
        }
        return val;
    }

    static void invalidate_temp_moved_from(MutexCfgState& state, const VarDecl* vd) {
        if (!vd) return;
        for (auto& [bte, tg] : state.temp_guards) {
            tg.moved_from_guards.erase(vd);
        }
    }

    static void discard_unconstructed_temp_guard(MutexCfgState& state,
                                                 const CXXBindTemporaryExpr* bte) {
        if (!bte) return;
        auto it = state.temp_guards.find(bte);
        if (it == state.temp_guards.end()) return;
        if (!it->second.adopted_guard.targets.empty() && it->second.has_absent) {
            for (const auto& [key, absent_val] : it->second.absent_locks) {
                state.locks[key] = absent_val;
            }
            for (auto& [src, amg] : it->second.moved_from_guards) {
                if (amg.has_absent) {
                    state.adopted_guards[src] = std::move(amg.guard);
                } else {
                    state.adopted_guards.erase(src);
                }
            }
        }
        state.temp_guards.erase(it);
    }

    static void eval_mutex_temp_dtor(
        const CXXBindTemporaryExpr* bte,
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards) {
        if (!bte) return;
        auto it = state.temp_guards.find(bte);
        if (it == state.temp_guards.end()) return;
        if (!it->second.adopted_guard.targets.empty()) {
            apply_guard_unlock(state, expr_guards, it->second.adopted_guard);
        }
        state.temp_guards.erase(it);
    }

    static void commit_temp_acquired_locks(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const AdoptedGuard& acquired) {
        for (const auto& [key, target] : acquired.targets) {
            if (!(target.bits & AdoptedGuard::Owns)) continue;
            LockVal lv = get_lock_val(state, key, target.is_recursive);
            for (uint8_t i = 0; i < target.own_count; ++i) {
                lv = lv.on_lock(target.is_shared);
            }
            mark_unlocked_guards_released(state, key);
            invalidate_guards_for_mutex(state, expr_guards, key);
            state.locks[key] = lv;
            if (!target.wrapped_guards.empty()) {
                mark_wrapped_guards_acquired(
                    state, key, target.wrapped_guards,
                    (target.bits & AdoptedGuard::UnlockedByGuard) != 0);
            }
        }
    }

    static void invalidate_guards_for_mutex(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const MutexKey& key) {
        auto prune_entries = [&key](TryLockGuard& g) {
            g.entries.erase(std::remove_if(g.entries.begin(), g.entries.end(),
                                           [&key](const TryLockEntry& e) { return e.key == key; }),
                            g.entries.end());
            return g.entries.empty();
        };
        llvm::SmallVector<const VarDecl*, 4> drop_vars;
        for (auto& [vd, g] : state.bool_guards) {
            if (prune_entries(g)) drop_vars.push_back(vd);
        }
        for (const VarDecl* vd : drop_vars) {
            state.bool_guards.erase(vd);
        }
        llvm::SmallVector<const FieldDecl*, 4> drop_fields;
        for (auto& [fd, g] : state.field_bool_guards) {
            if (prune_entries(g)) drop_fields.push_back(fd);
        }
        for (const FieldDecl* fd : drop_fields) {
            state.field_bool_guards.erase(fd);
        }
        llvm::SmallVector<const CallExpr*, 4> drop_exprs;
        for (auto& [ce, g] : expr_guards) {
            if (prune_entries(g)) drop_exprs.push_back(ce);
        }
        for (const CallExpr* ce : drop_exprs) {
            expr_guards.erase(ce);
        }
        for (auto& [vd, ag] : state.adopted_guards) {
            if (auto it = ag.targets.find(key); it != ag.targets.end()) {
                it->second.has_branch_vals = false;
            }
        }
        for (auto& [bte, tg] : state.temp_guards) {
            tg.absent_locks.erase(key);
            for (auto& [src, amg] : tg.moved_from_guards) {
                if (amg.has_absent) {
                    if (auto it = amg.guard.targets.find(key); it != amg.guard.targets.end()) {
                        it->second.has_branch_vals = false;
                    }
                }
            }
        }
    }

    static void merge_adopted_guard_into(AdoptedGuard& dst, const AdoptedGuard& add) {
        for (const auto& [key, at] : add.targets) {
            auto [it, inserted] = dst.targets.try_emplace(key, at);
            if (inserted) continue;
            AdoptedTarget& dt = it->second;
            const bool d_owns = (dt.bits & AdoptedGuard::Owns) != 0;
            const bool a_owns = (at.bits & AdoptedGuard::Owns) != 0;
            if (!a_owns) continue;
            if (!d_owns) {
                dt = at;
                continue;
            }
            dt.is_recursive |= at.is_recursive;
            dt.is_shared |= at.is_shared;
            dt.has_branch_vals = false;
            if (dt.owner_path != at.owner_path) {
                dt.owner_path.clear();
            }
            for (const WrappedGuardRef& wg : at.wrapped_guards) {
                add_wrapped_guard(dt.wrapped_guards, wg);
            }
            if ((dt.bits & AdoptedGuard::Released) || (at.bits & AdoptedGuard::Released)) {
                dt.bits |= AdoptedGuard::Released;
                dt.bits &= ~AdoptedGuard::UnlockedByGuard;
            }
            if (dt.bits == AdoptedGuard::Owns && at.bits == AdoptedGuard::Owns) {
                const unsigned sum = static_cast<unsigned>(dt.own_count) + at.own_count;
                dt.own_count = static_cast<uint8_t>(
                    std::min<unsigned>(sum, LockVal::MaxExactDepth + 1));
            }
        }
    }

    static AdoptedGuard extract_targets_for_path(AdoptedGuard& src,
                                                 const GuardSubobjectPath& path) {
        AdoptedGuard out;
        if (path.empty()) return out;
        for (auto it = src.targets.begin(); it != src.targets.end();) {
            if (it->second.owner_path.starts_with(path)) {
                AdoptedTarget t = std::move(it->second);
                t.owner_path = t.owner_path.strip_prefix(path);
                t.has_branch_vals = false;
                out.targets.emplace(it->first, std::move(t));
                it = src.targets.erase(it);
            } else {
                ++it;
            }
        }
        return out;
    }

    static AdoptedGuard make_adopted_guard(llvm::ArrayRef<ClassifiedGuardTarget> targets,
                                           uint8_t default_bits) {
        AdoptedGuard g;
        for (const ClassifiedGuardTarget& ct : targets) {
            const uint8_t bits =
                (ct.is_multi_target_inner && default_bits == AdoptedGuard::Owns)
                    ? static_cast<uint8_t>(AdoptedGuard::Owns | AdoptedGuard::UnlockedByGuard)
                    : default_bits;
            AdoptedTarget t{ct.is_recursive, ct.is_shared, bits, /*own_count=*/1};
            add_wrapped_guard(t.wrapped_guards, ct.wrapped_guard);
            auto [it, inserted] = g.targets.try_emplace(ct.key, std::move(t));
            if (!inserted) {
                it->second.is_recursive |= ct.is_recursive;
                it->second.is_shared |= ct.is_shared;
                it->second.bits |= bits;
                add_wrapped_guard(it->second.wrapped_guards, ct.wrapped_guard);
                if (it->second.own_count <= LockVal::MaxExactDepth) ++it->second.own_count;
            }
        }
        return g;
    }

    static AdoptedGuard make_deferred_guard(const MutexCfgState& state,
                                            llvm::ArrayRef<ClassifiedGuardTarget> targets) {
        AdoptedGuard g;
        for (const ClassifiedGuardTarget& ct : targets) {
            const LockVal prev = get_lock_val(state, ct.key, ct.is_recursive);
            const uint8_t bits = (!ct.is_recursive && prev.may_be_locked())
                                     ? AdoptedGuard::Released
                                     : AdoptedGuard::UnlockedByGuard;
            AdoptedTarget t{ct.is_recursive, ct.is_shared, bits, /*own_count=*/1};
            add_wrapped_guard(t.wrapped_guards, ct.wrapped_guard);
            auto [it, inserted] = g.targets.try_emplace(ct.key, std::move(t));
            if (!inserted) {
                it->second.is_recursive |= ct.is_recursive;
                it->second.is_shared |= ct.is_shared;
                it->second.bits |= bits;
                add_wrapped_guard(it->second.wrapped_guards, ct.wrapped_guard);
            }
        }
        return g;
    }

    static bool is_local_auto_guard(const VarDecl* vd) {
        if (!vd || !vd->hasLocalStorage() || isa<ParmVarDecl>(vd)) return false;
        if (!vd->getType()->isReferenceType()) return true;
        return is_lifetime_extended_guard_ref(vd);
    }

    static void invalidate_escaped_ptrs(MutexCfgState& state) {
        for (const VarDecl* vd : state.escaped_ptrs) {
            state.ptr_aliases.erase(vd);
        }
    }

    static void invalidate_escaped_bool_guards(MutexCfgState& state) {
        for (const VarDecl* vd : state.escaped_bool_guards) {
            state.bool_guards.erase(vd);
        }
        llvm::SmallVector<const VarDecl*, 4> non_local;
        for (const auto& [vd, g] : state.bool_guards) {
            if (!vd->hasLocalStorage()) {
                non_local.push_back(vd);
            }
        }
        for (const VarDecl* vd : non_local) {
            state.bool_guards.erase(vd);
        }
        if (state.escaped_this) {
            state.field_bool_guards.clear();
        } else {
            for (const FieldDecl* fd : state.escaped_field_bool_guards) {
                state.field_bool_guards.erase(fd);
            }
        }
    }

    static bool is_non_const_bool_guard_target(const BoolGuardTarget& target) {
        if (target.var) {
            return !target.var->getType().getNonReferenceType().isConstQualified();
        }
        if (target.field) {
            return !target.field->getType().getNonReferenceType().isConstQualified();
        }
        return false;
    }

    static void escape_bool_guard_target(const BoolGuardTarget& target,
                                         MutexCfgState& state,
                                         bool erase_now) {
        if (target.var) {
            if (erase_now) state.bool_guards.erase(target.var);
            if (is_non_const_bool_guard_target(target)) {
                state.escaped_bool_guards.insert(target.var);
            }
            if (erase_now && target.var->getType()->isReferenceType()) {
                invalidate_escaped_bool_guards(state);
            }
        } else if (target.field) {
            if (erase_now) state.field_bool_guards.erase(target.field);
            if (is_non_const_bool_guard_target(target)) {
                state.escaped_field_bool_guards.insert(target.field);
            }
        }
    }

    static void escape_bool_guard_expr(const Expr* expr,
                                       MutexCfgState& state,
                                       bool erase_now = false,
                                       unsigned depth = 0) {
        if (!expr || depth > 8) return;
        const BoolGuardTarget target = resolve_bool_guard_target(expr);
        if (target.is_valid()) {
            escape_bool_guard_target(target, state, erase_now);
            return;
        }
        const Expr* stripped = strip_wrappers(expr);
        if (const auto* co = dyn_cast_or_null<ConditionalOperator>(stripped)) {
            escape_bool_guard_expr(co->getTrueExpr(), state, erase_now, depth + 1);
            escape_bool_guard_expr(co->getFalseExpr(), state, erase_now, depth + 1);
        } else if (const auto* bco = dyn_cast_or_null<BinaryConditionalOperator>(stripped)) {
            escape_bool_guard_expr(bco->getCommon(), state, erase_now, depth + 1);
            escape_bool_guard_expr(bco->getFalseExpr(), state, erase_now, depth + 1);
        }
    }

    static bool expr_is_this_ref_or_ptr(const Expr* e) {
        while (e) {
            e = strip_wrappers(e);
            if (!e) return false;
            if (const auto* uo = dyn_cast<UnaryOperator>(e);
                uo && (uo->getOpcode() == UO_Deref || uo->getOpcode() == UO_AddrOf)) {
                e = uo->getSubExpr();
                continue;
            }
            if (const auto* cc = dyn_cast<CXXConstCastExpr>(e)) {
                e = cc->getSubExpr();
                continue;
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->getIdentifier() &&
                    (fn->getName() == "addressof" || fn->getName() == "move" ||
                     fn->getName() == "forward") &&
                    is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                    e = call->getArg(0);
                    continue;
                }
            }
            break;
        }
        return isa_and_nonnull<CXXThisExpr>(e);
    }

    static void invalidate_call_arg_mutability(const Expr* arg,
                                               QualType pty,
                                               bool known_param,
                                               MutexCfgState& state) {
        if (!arg) return;
        const bool is_non_const_ref =
            !known_param ||
            (pty->isReferenceType() && !pty.getNonReferenceType().isConstQualified());
        const bool is_non_const_ptr =
            !known_param ||
            (pty->isPointerType() && !pty->getPointeeType().isConstQualified());
        if (is_non_const_ref) {
            if (const VarDecl* ptr_vd = resolve_local_mutex_ptr_var(arg)) {
                state.ptr_aliases.erase(ptr_vd);
                state.escaped_ptrs.insert(ptr_vd);
            }
            escape_bool_guard_expr(arg, state, /*erase_now=*/true);
        }
        if ((is_non_const_ref || is_non_const_ptr) && expr_is_this_ref_or_ptr(arg)) {
            state.field_bool_guards.clear();
            state.escaped_this = true;
        }
    }

    static void invalidate_call_mutated_ptrs(const CallExpr* call, MutexCfgState& state) {
        if (!call) return;
        invalidate_escaped_ptrs(state);
        invalidate_escaped_bool_guards(state);
        if (const auto* mce = dyn_cast<CXXMemberCallExpr>(call)) {
            if (isa_and_nonnull<CXXThisExpr>(strip_wrappers(mce->getImplicitObjectArgument()))) {
                const CXXMethodDecl* md = mce->getMethodDecl();
                if (!md || !md->isConst()) {
                    state.field_bool_guards.clear();
                } else {
                    llvm::SmallVector<const FieldDecl*, 4> drop_mutable;
                    for (const auto& [fd, g] : state.field_bool_guards) {
                        if (fd->isMutable()) drop_mutable.push_back(fd);
                    }
                    for (const FieldDecl* fd : drop_mutable) {
                        state.field_bool_guards.erase(fd);
                    }
                }
            }
        }
        if (const FunctionDecl* callee = call->getDirectCallee()) {
            const unsigned arg_offset = call_expr_param_arg_offset(call, callee);
            for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                const unsigned param_idx = i - arg_offset;
                if (param_idx >= callee->getNumParams()) {
                    // C-style variadic `...` arguments are passed by value (never by reference);
                    // taking `&ok` already marks `ok` escaped at UO_AddrOf, while passing `this`
                    // as a non-const pointer still escapes `this`.
                    const Expr* arg = call->getArg(i);
                    if (arg && arg->getType()->isPointerType() &&
                        !arg->getType()->getPointeeType().isConstQualified() &&
                        expr_is_this_ref_or_ptr(arg)) {
                        state.field_bool_guards.clear();
                        state.escaped_this = true;
                    }
                    continue;
                }
                const QualType pty = callee->getParamDecl(param_idx)->getType();
                invalidate_call_arg_mutability(call->getArg(i), pty, /*known_param=*/true, state);
            }
        } else {
            const FunctionProtoType* fpt = nullptr;
            if (const Expr* callee_expr = call->getCallee()) {
                QualType cty = callee_expr->getType().getNonReferenceType();
                if (cty->isPointerType()) cty = cty->getPointeeType();
                fpt = cty->getAs<FunctionProtoType>();
            }
            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                if (fpt && i < fpt->getNumParams()) {
                    invalidate_call_arg_mutability(call->getArg(i), fpt->getParamType(i),
                                                   /*known_param=*/true, state);
                } else {
                    invalidate_call_arg_mutability(call->getArg(i), QualType(),
                                                   /*known_param=*/false, state);
                }
            }
        }
    }

    static void swap_guard_slots_in_try_guards(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const VarDecl* v1,
        const GuardSubobjectPath& p1,
        const VarDecl* v2,
        const GuardSubobjectPath& p2) {
        if (!v1 || !v2 || (v1 == v2 && p1 == p2)) return;
        auto remap = [v1, &p1, v2, &p2](TryLockGuard& g) {
            for (TryLockEntry& e : g.entries) {
                if (!e.guard_var) continue;
                if (e.guard_var == v1 && e.guard_path.starts_with(p1)) {
                    e.guard_var = v2;
                    e.guard_path = e.guard_path.strip_prefix(p1).prepend(p2);
                } else if (e.guard_var == v2 && e.guard_path.starts_with(p2)) {
                    e.guard_var = v1;
                    e.guard_path = e.guard_path.strip_prefix(p2).prepend(p1);
                }
            }
        };
        for (auto& [vd, g] : state.bool_guards) remap(g);
        for (auto& [fd, g] : state.field_bool_guards) remap(g);
        for (auto& [ce, g] : expr_guards) remap(g);
    }

    static void swap_guard_vars_in_try_guards(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const VarDecl* g1,
        const VarDecl* g2) {
        swap_guard_slots_in_try_guards(state, expr_guards, g1, GuardSubobjectPath{}, g2,
                                       GuardSubobjectPath{});
    }

    static void detach_guard_slot_from_try_guards(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const VarDecl* target,
        const GuardSubobjectPath& path) {
        if (!target) return;
        auto detach = [target, &path](TryLockGuard& g) {
            for (TryLockEntry& e : g.entries) {
                if (e.guard_var == target && e.guard_path.starts_with(path)) {
                    e.guard_var = nullptr;
                    e.guard_path.clear();
                }
            }
        };
        for (auto& [vd, g] : state.bool_guards) detach(g);
        for (auto& [fd, g] : state.field_bool_guards) detach(g);
        for (auto& [ce, g] : expr_guards) detach(g);
    }

    static void detach_guard_var_from_try_guards(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const VarDecl* target) {
        detach_guard_slot_from_try_guards(state, expr_guards, target, GuardSubobjectPath{});
    }

    static void remap_guard_slot_in_try_guards(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const VarDecl* from,
        const GuardSubobjectPath& from_path,
        const VarDecl* to,
        const GuardSubobjectPath& to_path) {
        if (!from || (from == to && from_path == to_path)) return;
        auto remap = [from, &from_path, to, &to_path](TryLockGuard& g) {
            for (TryLockEntry& e : g.entries) {
                if (e.guard_var == from && e.guard_path.starts_with(from_path)) {
                    e.guard_var = to;
                    e.guard_path = e.guard_path.strip_prefix(from_path).prepend(to_path);
                }
            }
        };
        for (auto& [vd, g] : state.bool_guards) remap(g);
        for (auto& [fd, g] : state.field_bool_guards) remap(g);
        for (auto& [ce, g] : expr_guards) remap(g);
    }

    static void remap_guard_var_in_try_guards(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const VarDecl* from,
        const VarDecl* to) {
        remap_guard_slot_in_try_guards(state, expr_guards, from, GuardSubobjectPath{}, to,
                                       GuardSubobjectPath{});
    }

    static void mark_wrapped_guards_acquired(MutexCfgState& state,
                                             const MutexKey& key,
                                             llvm::ArrayRef<WrappedGuardRef> wrapped,
                                             bool is_multi_target) {
        if (wrapped.empty()) return;
        llvm::SmallVector<WrappedGuardRef, 4> worklist(wrapped.begin(), wrapped.end());
        llvm::SmallVector<WrappedGuardRef, 4> visited;
        while (!worklist.empty()) {
            const WrappedGuardRef wg = worklist.pop_back_val();
            if (!wg.is_valid()) continue;
            if (std::find(visited.begin(), visited.end(), wg) != visited.end()) continue;
            visited.push_back(wg);
            invalidate_temp_moved_from(state, wg.var);
            auto it = state.adopted_guards.find(wg.var);
            if (it == state.adopted_guards.end()) continue;
            auto tit = it->second.targets.find(key);
            if (tit == it->second.targets.end()) continue;
            if (!wg.path.empty() && !tit->second.owner_path.empty() &&
                tit->second.owner_path != wg.path) {
                continue;
            }
            unsigned wg_matches = 0;
            if (wg.path.empty()) {
                wg_matches = it->second.targets.size();
            } else {
                for (const auto& [k, t] : it->second.targets) {
                    if (t.owner_path == wg.path) ++wg_matches;
                }
            }
            const bool multi = is_multi_target || (wg_matches > 1);
            tit->second.bits = multi ? static_cast<uint8_t>(AdoptedGuard::Owns |
                                                            AdoptedGuard::UnlockedByGuard)
                                     : AdoptedGuard::Owns;
            tit->second.has_branch_vals = false;
            for (const WrappedGuardRef& nested : tit->second.wrapped_guards) {
                worklist.push_back(nested);
            }
        }
    }

    static void mark_wrapped_guards_try_acquired(MutexCfgState& state,
                                                 const MutexKey& key,
                                                 llvm::ArrayRef<WrappedGuardRef> wrapped,
                                                 bool is_recursive,
                                                 bool is_shared,
                                                 const LockVal& prev,
                                                 bool allow_branch_vals) {
        if (wrapped.empty()) return;
        llvm::SmallVector<WrappedGuardRef, 4> worklist(wrapped.begin(), wrapped.end());
        llvm::SmallVector<WrappedGuardRef, 4> visited;
        while (!worklist.empty()) {
            const WrappedGuardRef wg = worklist.pop_back_val();
            if (!wg.is_valid()) continue;
            if (std::find(visited.begin(), visited.end(), wg) != visited.end()) continue;
            visited.push_back(wg);
            invalidate_temp_moved_from(state, wg.var);
            auto it = state.adopted_guards.find(wg.var);
            if (it == state.adopted_guards.end()) continue;
            auto tit = it->second.targets.find(key);
            if (tit == it->second.targets.end()) continue;
            if (!wg.path.empty() && !tit->second.owner_path.empty() &&
                tit->second.owner_path != wg.path) {
                continue;
            }
            unsigned wg_matches = 0;
            if (wg.path.empty()) {
                wg_matches = it->second.targets.size();
            } else {
                for (const auto& [k, t] : it->second.targets) {
                    if (t.owner_path == wg.path) ++wg_matches;
                }
            }
            const bool already_released =
                prev.may_be_locked() &&
                (!is_recursive || (tit->second.bits & AdoptedGuard::Released) != 0);
            const uint8_t not_own_bits =
                already_released ? AdoptedGuard::Released : AdoptedGuard::UnlockedByGuard;
            tit->second.bits = static_cast<uint8_t>(AdoptedGuard::Owns | not_own_bits);
            if (allow_branch_vals && wg_matches == 1 &&
                (wg.path.empty() || tit->second.owner_path == wg.path)) {
                tit->second.has_branch_vals = true;
                tit->second.on_owns = prev.on_lock(is_shared);
                tit->second.on_not_owns = prev;
            } else {
                tit->second.has_branch_vals = false;
            }
            for (const WrappedGuardRef& nested : tit->second.wrapped_guards) {
                worklist.push_back(nested);
            }
        }
    }

    static void mark_wrapped_guards_unlocked(MutexCfgState& state,
                                             const MutexKey& key,
                                             llvm::ArrayRef<WrappedGuardRef> wrapped,
                                             bool may_be_released) {
        if (wrapped.empty()) return;
        llvm::SmallVector<std::pair<WrappedGuardRef, bool>, 4> worklist;
        for (const WrappedGuardRef& wg : wrapped) {
            worklist.push_back({wg, may_be_released});
        }
        llvm::SmallVector<WrappedGuardRef, 4> visited;
        while (!worklist.empty()) {
            const auto [wg, cur_released] = worklist.pop_back_val();
            if (!wg.is_valid()) continue;
            if (std::find(visited.begin(), visited.end(), wg) != visited.end()) continue;
            visited.push_back(wg);
            invalidate_temp_moved_from(state, wg.var);
            auto it = state.adopted_guards.find(wg.var);
            if (it == state.adopted_guards.end()) continue;
            auto tit = it->second.targets.find(key);
            if (tit == it->second.targets.end()) continue;
            if (!wg.path.empty() && !tit->second.owner_path.empty() &&
                tit->second.owner_path != wg.path) {
                continue;
            }
            const bool next_released =
                cur_released || ((tit->second.bits & AdoptedGuard::Released) != 0);
            if (!cur_released) {
                tit->second.bits = (tit->second.bits & AdoptedGuard::Released)
                                       ? AdoptedGuard::Released
                                       : AdoptedGuard::UnlockedByGuard;
            } else {
                tit->second.bits |= (tit->second.bits & AdoptedGuard::Released)
                                        ? AdoptedGuard::Released
                                        : AdoptedGuard::UnlockedByGuard;
            }
            tit->second.has_branch_vals = false;
            for (const WrappedGuardRef& nested : tit->second.wrapped_guards) {
                worklist.push_back({nested, next_released});
            }
        }
    }

    static void apply_guard_unlock(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const AdoptedGuard& guard) {
        for (const auto& [key, target] : guard.targets) {
            if (!(target.bits & AdoptedGuard::Owns)) continue;
            const LockVal prev = get_lock_val(state, key, target.is_recursive);
            invalidate_guards_for_mutex(state, expr_guards, key);
            LockVal unlocked = prev;
            for (uint8_t i = 0; i < target.own_count; ++i) {
                unlocked = unlocked.on_unlock(target.is_shared);
            }
            const bool may_be_released = (target.bits & AdoptedGuard::Released) != 0;
            if (!may_be_released) {
                state.locks[key] = unlocked;
            } else {
                LockVal after = prev;
                after.join_from(unlocked);
                state.locks[key] = after;
            }
            if (!target.wrapped_guards.empty()) {
                mark_wrapped_guards_unlocked(state, key, target.wrapped_guards, may_be_released);
            }
        }
    }

    AdoptedGuard apply_acquire_guard_targets(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        llvm::ArrayRef<ClassifiedGuardTarget> targets,
        SourceLocation diag_loc,
        SourceRange diag_range,
        bool diagnose,
        SourceLocation override_loc,
        SourceRange override_range) {
        for (const ClassifiedGuardTarget& ct : targets) {
            const LockVal prev = get_lock_val(state, ct.key, ct.is_recursive);
            const LockVal eff = get_effective_lock_val(state, ct.key, ct.is_recursive);
            if (diagnose && !ct.is_recursive && eff.may_be_locked()) {
                if (override_loc.isValid()) {
                    report(override_loc, override_range, DiagKind::DoubleLock, kDiagDoubleLock);
                } else {
                    report(diag_loc, diag_range, DiagKind::DoubleLock, kDiagDoubleLock);
                }
            }
            mark_unlocked_guards_released(state, ct.key);
            invalidate_guards_for_mutex(state, expr_guards, ct.key);
            state.locks[ct.key] = ct.is_multi_target_inner ? prev.on_try_lock(ct.is_shared)
                                                           : prev.on_lock(ct.is_shared);
            if (ct.wrapped_guard.is_valid()) {
                mark_wrapped_guards_acquired(state, ct.key, ct.wrapped_guard,
                                             ct.is_multi_target_inner);
            }
        }
        return make_adopted_guard(targets, AdoptedGuard::Owns);
    }

    static void mark_unlocked_guards_released(MutexCfgState& state, const MutexKey& key) {
        for (auto& [vd, g] : state.adopted_guards) {
            auto it = g.targets.find(key);
            if (it == g.targets.end()) continue;
            if (!(it->second.bits & AdoptedGuard::UnlockedByGuard)) continue;
            it->second.bits = static_cast<uint8_t>(
                (it->second.bits & ~AdoptedGuard::UnlockedByGuard) | AdoptedGuard::Released);
            it->second.has_branch_vals = false;
        }
        for (auto& [bte, tg] : state.temp_guards) {
            for (auto& [src, amg] : tg.moved_from_guards) {
                if (!amg.has_absent) continue;
                auto it = amg.guard.targets.find(key);
                if (it == amg.guard.targets.end()) continue;
                if (!(it->second.bits & AdoptedGuard::UnlockedByGuard)) continue;
                it->second.bits = static_cast<uint8_t>(
                    (it->second.bits & ~AdoptedGuard::UnlockedByGuard) | AdoptedGuard::Released);
                it->second.has_branch_vals = false;
            }
        }
    }

    static void apply_try_to_lock_guard_ctor(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const VarDecl* guard_var,
        llvm::ArrayRef<ClassifiedGuardTarget> targets,
        const GuardSubobjectPath& owner_path = {},
        bool merge_into_owner = false) {
        AdoptedGuard g;
        for (const ClassifiedGuardTarget& ct : targets) {
            const LockVal prev = get_lock_val(state, ct.key, ct.is_recursive);
            uint8_t bits =
                static_cast<uint8_t>(AdoptedGuard::Owns | AdoptedGuard::UnlockedByGuard);
            if (!ct.is_recursive && prev.may_be_locked()) {
                bits = static_cast<uint8_t>(AdoptedGuard::Owns | AdoptedGuard::Released);
            }
            AdoptedTarget target{ct.is_recursive, ct.is_shared, bits, /*own_count=*/1};
            target.owner_path = owner_path;
            add_wrapped_guard(target.wrapped_guards, ct.wrapped_guard);
            const bool allow_branch =
                !merge_into_owner && targets.size() == 1 && !ct.is_multi_target_inner;
            if (allow_branch) {
                target.has_branch_vals = true;
                target.on_owns = prev.on_lock(ct.is_shared);
                target.on_not_owns = prev;
            }
            mark_unlocked_guards_released(state, ct.key);
            invalidate_guards_for_mutex(state, expr_guards, ct.key);
            state.locks[ct.key] = prev.on_try_lock(ct.is_shared);
            if (ct.wrapped_guard.is_valid()) {
                mark_wrapped_guards_try_acquired(state, ct.key, ct.wrapped_guard, ct.is_recursive,
                                                 ct.is_shared, prev, allow_branch);
            }
            auto [it, inserted] = g.targets.try_emplace(ct.key, std::move(target));
            if (!inserted) {
                it->second.is_recursive |= ct.is_recursive;
                it->second.is_shared |= ct.is_shared;
                it->second.bits |= bits;
                it->second.has_branch_vals = false;
                add_wrapped_guard(it->second.wrapped_guards, ct.wrapped_guard);
            }
        }
        if (merge_into_owner) {
            merge_adopted_guard_into(state.adopted_guards[guard_var], g);
        } else {
            state.adopted_guards[guard_var] = std::move(g);
        }
    }

    void swap_guard_vars(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const VarDecl* g1,
        const VarDecl* g2) {
        if (g1 && g2 && g1 == g2) return;
        invalidate_temp_moved_from(state, g1);
        invalidate_temp_moved_from(state, g2);
        const bool local1 = is_local_auto_guard(g1) || is_local_auto_owner(context, g1);
        const bool local2 = is_local_auto_guard(g2) || is_local_auto_owner(context, g2);
        if (local1 && local2) {
            auto it1 = state.adopted_guards.find(g1);
            auto it2 = state.adopted_guards.find(g2);
            const bool has1 = (it1 != state.adopted_guards.end());
            const bool has2 = (it2 != state.adopted_guards.end());
            if (has1 && has2) {
                std::swap(it1->second, it2->second);
            } else if (has1) {
                AdoptedGuard moved = std::move(it1->second);
                state.adopted_guards.erase(it1);
                state.adopted_guards[g2] = std::move(moved);
            } else if (has2) {
                AdoptedGuard moved = std::move(it2->second);
                state.adopted_guards.erase(it2);
                state.adopted_guards[g1] = std::move(moved);
            }
            swap_guard_vars_in_try_guards(state, expr_guards, g1, g2);
        } else if (local1) {
            if (auto it = state.adopted_guards.find(g1); it != state.adopted_guards.end()) {
                apply_guard_unlock(state, expr_guards, it->second);
                state.adopted_guards.erase(it);
            }
            detach_guard_var_from_try_guards(state, expr_guards, g1);
        } else if (local2) {
            if (auto it = state.adopted_guards.find(g2); it != state.adopted_guards.end()) {
                apply_guard_unlock(state, expr_guards, it->second);
                state.adopted_guards.erase(it);
            }
            detach_guard_var_from_try_guards(state, expr_guards, g2);
        }
    }

    void swap_guard_slots(
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const VarDecl* g1,
        const MemberGuardRef& m1,
        const VarDecl* g2,
        const MemberGuardRef& m2) {
        if (!m1.owner_var && !m2.owner_var) {
            swap_guard_vars(state, expr_guards, g1, g2);
            return;
        }
        const VarDecl* v1 = g1 ? g1 : (m1.is_exact() ? m1.owner_var : nullptr);
        const VarDecl* v2 = g2 ? g2 : (m2.is_exact() ? m2.owner_var : nullptr);
        const GuardSubobjectPath p1 = g1 ? GuardSubobjectPath{} : m1.path;
        const GuardSubobjectPath p2 = g2 ? GuardSubobjectPath{} : m2.path;
        if (v1 && v2 && v1 == v2 && p1 == p2) return;

        const bool local1 =
            v1 && (p1.empty() ? (is_local_auto_guard(v1) || is_local_auto_owner(context, v1))
                              : is_local_auto_owner(context, v1));
        const bool local2 =
            v2 && (p2.empty() ? (is_local_auto_guard(v2) || is_local_auto_owner(context, v2))
                              : is_local_auto_owner(context, v2));
        if (v1 && p1.empty()) invalidate_temp_moved_from(state, v1);
        if (v2 && p2.empty()) invalidate_temp_moved_from(state, v2);

        auto take_slot = [&](const VarDecl* v, const GuardSubobjectPath& p) -> AdoptedGuard {
            AdoptedGuard out;
            auto it = state.adopted_guards.find(v);
            if (it == state.adopted_guards.end()) return out;
            if (p.empty()) {
                out = std::move(it->second);
                state.adopted_guards.erase(it);
            } else {
                out = extract_targets_for_path(it->second, p);
                if (it->second.targets.empty()) {
                    state.adopted_guards.erase(it);
                }
            }
            return out;
        };

        auto put_slot = [&](const VarDecl* v, const GuardSubobjectPath& p, AdoptedGuard& g) {
            if (g.targets.empty()) return;
            for (auto& [k, t] : g.targets) {
                t.owner_path = p;
                t.has_branch_vals = false;
            }
            if (p.empty()) {
                state.adopted_guards[v] = std::move(g);
            } else {
                merge_adopted_guard_into(state.adopted_guards[v], g);
            }
        };

        if (local1 && local2) {
            AdoptedGuard a1 = take_slot(v1, p1);
            AdoptedGuard a2 = take_slot(v2, p2);
            put_slot(v2, p2, a1);
            put_slot(v1, p1, a2);
            swap_guard_slots_in_try_guards(state, expr_guards, v1, p1, v2, p2);
        } else if (local1) {
            AdoptedGuard a1 = take_slot(v1, p1);
            if (!a1.targets.empty()) {
                apply_guard_unlock(state, expr_guards, a1);
            }
            detach_guard_slot_from_try_guards(state, expr_guards, v1, p1);
        } else if (local2) {
            AdoptedGuard a2 = take_slot(v2, p2);
            if (!a2.targets.empty()) {
                apply_guard_unlock(state, expr_guards, a2);
            }
            detach_guard_slot_from_try_guards(state, expr_guards, v2, p2);
        }
    }

    void apply_lambda_call_op_summary(
        const CXXMethodDecl* md,
        const Expr* receiver,
        const CallExpr* call_expr,
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const llvm::DenseSet<const VarDecl*>& mutated_ptrs,
        bool diagnose,
        SourceLocation diag_loc,
        SourceRange diag_range) {
        if (!md || !md->getParent() || !md->getParent()->isLambda()) return;
        if (md->getOverloadedOperator() != OO_Call) return;
        if (!receiver) return;
        const Expr* raw_receiver = receiver;
        while (receiver) {
            receiver = strip_wrappers(receiver);
            if (!receiver) return;
            if (const auto* ece = dyn_cast<ExplicitCastExpr>(receiver); ece && ece->isGLValue()) {
                receiver = ece->getSubExpr();
                raw_receiver = receiver;
                continue;
            }
            if (const auto* call = dyn_cast<CallExpr>(receiver)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->getIdentifier() &&
                    (fn->getName() == "move" || fn->getName() == "forward") &&
                    is_in_std_namespace(fn->getDeclContext()) && call->getNumArgs() == 1) {
                    receiver = call->getArg(0);
                    raw_receiver = receiver;
                    continue;
                }
            }
            break;
        }
        const LambdaCallOpSummary& summary = get_lambda_call_op_summary(md);
        if (!summary.exit_reachable || summary.slot_effects.empty()) return;

        auto aggregate_lock_field_effect = [&]() -> std::optional<LambdaCallOpSummary::FieldEffect> {
            if (summary.lock_capture_fields.empty()) return std::nullopt;
            LambdaCallOpSummary::FieldEffect agg;
            for (const FieldDecl* lf : summary.lock_capture_fields) {
                auto fit = summary.slot_effects.find(LambdaCaptureSlot{lf, GuardSubobjectPath{}});
                if (fit != summary.slot_effects.end()) {
                    const auto& fe = fit->second;
                    agg.from_owns.exit_bits |= fe.from_owns.exit_bits;
                    agg.from_owns.exit_on_true |= fe.from_owns.exit_on_true;
                    agg.from_owns.exit_on_false |= fe.from_owns.exit_on_false;
                    agg.from_owns.may_blocking_lock |= fe.from_owns.may_blocking_lock;
                    agg.from_owns.internal_double_lock |= fe.from_owns.internal_double_lock;

                    agg.from_not_owns.exit_bits |= fe.from_not_owns.exit_bits;
                    agg.from_not_owns.exit_on_true |= fe.from_not_owns.exit_on_true;
                    agg.from_not_owns.exit_on_false |= fe.from_not_owns.exit_on_false;
                    agg.from_not_owns.may_blocking_lock |= fe.from_not_owns.may_blocking_lock;
                    agg.from_not_owns.internal_double_lock |=
                        fe.from_not_owns.internal_double_lock;
                } else {
                    agg.from_owns.exit_bits |= LambdaCallOpSummary::MayOwn;
                    agg.from_not_owns.exit_bits |= LambdaCallOpSummary::MayUnlocked;
                }
            }
            return agg;
        };

        const bool can_emit_try_guard =
            call_expr && call_expr->getType()->isBooleanType() && summary.has_bool_return;
        TryLockGuard pending_try_guard;
        pending_try_guard.true_means_locked = true;
        pending_try_guard.is_int_result = false;

        auto is_identity_effect = [&](const LambdaCallOpSummary::FieldEffect& fe) -> bool {
            if (fe.from_owns.exit_bits != LambdaCallOpSummary::MayOwn ||
                fe.from_not_owns.exit_bits != LambdaCallOpSummary::MayUnlocked ||
                fe.from_owns.may_blocking_lock || fe.from_owns.internal_double_lock ||
                fe.from_not_owns.may_blocking_lock || fe.from_not_owns.internal_double_lock) {
                return false;
            }
            if (can_emit_try_guard) {
                if (fe.from_owns.exit_on_true != fe.from_owns.exit_on_false ||
                    fe.from_not_owns.exit_on_true != fe.from_not_owns.exit_on_false) {
                    return false;
                }
            }
            return true;
        };

        // Apply a single FieldEffect to one target entry in `guard.targets`.
        // Returns true if the target was erased from `guard.targets`.
        auto apply_effect_to_target = [&](AdoptedGuard& guard,
                                          std::map<MutexKey, AdoptedTarget>::iterator& tit,
                                          const VarDecl* guard_owner_var,
                                          const LambdaCallOpSummary::FieldEffect& fe,
                                          bool is_multi_target,
                                          bool allow_try_entries) {
            const MutexKey key = tit->first;
            AdoptedTarget& target = tit->second;

            const bool in_may_own = (target.bits & AdoptedGuard::Owns) != 0;
            const bool in_may_not_own = (target.bits & ~AdoptedGuard::Owns) != 0;
            const bool in_may_released = (target.bits & AdoptedGuard::Released) != 0;
            if (!in_may_own && !in_may_not_own) {
                ++tit;
                return;
            }

            const LockVal prev = get_lock_val(state, key, target.is_recursive);
            const LockVal eff = get_effective_lock_val(state, key, target.is_recursive);

            LockVal prev_when_owns = prev;
            LockVal prev_when_not_owns = prev;
            LockVal eff_not_owns = eff;
            if (target.has_branch_vals) {
                prev_when_owns = target.on_owns;
                prev_when_not_owns = target.on_not_owns;
                eff_not_owns = target.on_not_owns;
            } else if (in_may_own && in_may_not_own && !in_may_released && !target.is_recursive) {
                const uint64_t own_bit =
                    target.is_shared ? LockVal::BitShared : LockVal::Bit1;
                if ((prev.bits & own_bit) != 0) {
                    prev_when_owns = LockVal::locked(false, target.is_shared);
                }
                prev_when_not_owns = LockVal::unlocked(false);
                eff_not_owns = LockVal::unlocked(false);
            }

            if (diagnose && !target.is_recursive) {
                const bool dl_from_owns = in_may_own && fe.from_owns.internal_double_lock;
                const bool dl_from_not_owns =
                    in_may_not_own &&
                    (fe.from_not_owns.internal_double_lock ||
                     (fe.from_not_owns.may_blocking_lock && eff_not_owns.may_be_locked()));
                if (dl_from_owns || dl_from_not_owns) {
                    report(diag_loc, diag_range, DiagKind::DoubleLock, kDiagDoubleLock);
                }
            }

            LockVal unlocked_from_owns = prev_when_owns;
            for (uint8_t i = 0; i < target.own_count; ++i) {
                unlocked_from_owns = unlocked_from_owns.on_unlock(target.is_shared);
            }

            struct Outcome {
                bool reachable = false;
                LockVal lock;
                uint8_t guard_bits = 0;
                bool detached_only = false;
                bool acquired_any = false;
                bool unlocked_any = false;
                bool released_any = false;
                bool has_owns_lock = false;
                LockVal owns_lock;
                bool has_not_owns_lock = false;
                LockVal not_owns_lock;
            };

            auto add_lock = [](LockVal& dst, bool& has, const LockVal& v) {
                if (!has) {
                    dst = v;
                    has = true;
                } else {
                    dst.join_from(v);
                }
            };

            auto compute_outcome = [&](uint8_t o_bits, uint8_t no_bits) -> Outcome {
                Outcome out;
                const uint8_t eff_o = in_may_own ? o_bits : 0;
                const uint8_t eff_no = in_may_not_own ? no_bits : 0;
                if (eff_o & LambdaCallOpSummary::MayOwn) {
                    add_lock(out.lock, out.reachable, prev_when_owns);
                    add_lock(out.owns_lock, out.has_owns_lock, prev_when_owns);
                    out.guard_bits |= AdoptedGuard::Owns;
                }
                if (eff_o & LambdaCallOpSummary::MayUnlocked) {
                    add_lock(out.lock, out.reachable, unlocked_from_owns);
                    add_lock(out.not_owns_lock, out.has_not_owns_lock, unlocked_from_owns);
                    out.guard_bits |=
                        in_may_released ? AdoptedGuard::Released
                                        : AdoptedGuard::UnlockedByGuard;
                    out.unlocked_any = true;
                }
                if (eff_o & LambdaCallOpSummary::MayReleased) {
                    add_lock(out.lock, out.reachable, prev_when_owns);
                    add_lock(out.not_owns_lock, out.has_not_owns_lock, prev_when_owns);
                    out.guard_bits |= AdoptedGuard::Released;
                    out.released_any = true;
                }

                if (eff_no & LambdaCallOpSummary::MayOwn) {
                    const LockVal acq =
                        is_multi_target ? prev_when_not_owns.on_try_lock(target.is_shared)
                                        : prev_when_not_owns.on_lock(target.is_shared);
                    add_lock(out.lock, out.reachable, acq);
                    add_lock(out.owns_lock, out.has_owns_lock, acq);
                    out.guard_bits |=
                        is_multi_target
                            ? static_cast<uint8_t>(AdoptedGuard::Owns |
                                                   AdoptedGuard::UnlockedByGuard)
                            : AdoptedGuard::Owns;
                    out.acquired_any = true;
                }
                if (eff_no & LambdaCallOpSummary::MayUnlocked) {
                    add_lock(out.lock, out.reachable, prev_when_not_owns);
                    add_lock(out.not_owns_lock, out.has_not_owns_lock, prev_when_not_owns);
                    const uint8_t not_own_bit =
                        (in_may_released ||
                         (!target.is_recursive && prev_when_not_owns.may_be_locked()))
                            ? AdoptedGuard::Released
                            : AdoptedGuard::UnlockedByGuard;
                    out.guard_bits |= not_own_bit;
                }
                if (eff_no & LambdaCallOpSummary::MayReleased) {
                    const LockVal acq =
                        is_multi_target ? prev_when_not_owns.on_try_lock(target.is_shared)
                                        : prev_when_not_owns.on_lock(target.is_shared);
                    add_lock(out.lock, out.reachable, acq);
                    add_lock(out.not_owns_lock, out.has_not_owns_lock, acq);
                    out.guard_bits |= AdoptedGuard::Released;
                    out.acquired_any = true;
                    out.released_any = true;
                }
                if (eff_no & LambdaCallOpSummary::MayDisassoc) {
                    add_lock(out.lock, out.reachable, prev_when_not_owns);
                    add_lock(out.not_owns_lock, out.has_not_owns_lock, prev_when_not_owns);
                    out.guard_bits |=
                        in_may_released ? AdoptedGuard::Released
                                        : AdoptedGuard::UnlockedByGuard;
                }
                const bool any_attached =
                    ((eff_o | eff_no) &
                     (LambdaCallOpSummary::MayOwn | LambdaCallOpSummary::MayUnlocked)) != 0;
                if (out.reachable && !any_attached) {
                    out.detached_only = true;
                    out.guard_bits = 0;
                }
                return out;
            };

            const Outcome overall =
                compute_outcome(fe.from_owns.exit_bits, fe.from_not_owns.exit_bits);
            if (!overall.reachable) {
                ++tit;
                return;
            }

            const bool state_changed = (overall.lock != prev) || overall.acquired_any ||
                                       overall.unlocked_any || overall.detached_only ||
                                       overall.guard_bits != target.bits;
            if (state_changed) {
                if (guard_owner_var) {
                    invalidate_temp_moved_from(state, guard_owner_var);
                }
                if (overall.acquired_any) {
                    mark_unlocked_guards_released(state, key);
                }
                if (overall.lock != prev || overall.acquired_any || overall.unlocked_any) {
                    invalidate_guards_for_mutex(state, expr_guards, key);
                    state.locks[key] = overall.lock;
                }
                if (!target.wrapped_guards.empty()) {
                    if (overall.acquired_any && (overall.guard_bits & AdoptedGuard::Owns)) {
                        if ((overall.guard_bits & ~AdoptedGuard::Owns) != 0) {
                            mark_wrapped_guards_try_acquired(
                                state, key, target.wrapped_guards, target.is_recursive,
                                target.is_shared, prev_when_not_owns,
                                /*allow_branch_vals=*/!is_multi_target);
                        } else {
                            mark_wrapped_guards_acquired(state, key, target.wrapped_guards,
                                                         is_multi_target);
                        }
                    } else if (overall.unlocked_any) {
                        mark_wrapped_guards_unlocked(
                            state, key, target.wrapped_guards,
                            overall.released_any || in_may_released);
                    }
                }
            }

            if (allow_try_entries && !is_multi_target) {
                const Outcome on_true = compute_outcome(fe.from_owns.exit_on_true,
                                                        fe.from_not_owns.exit_on_true);
                const Outcome on_false = compute_outcome(fe.from_owns.exit_on_false,
                                                         fe.from_not_owns.exit_on_false);
                if (on_true.reachable && on_false.reachable &&
                    (on_true.lock != on_false.lock ||
                     on_true.guard_bits != on_false.guard_bits)) {
                    pending_try_guard.entries.push_back(TryLockEntry{
                        key, target.is_recursive, on_true.lock, on_false.lock,
                        guard_owner_var,
                        guard_owner_var ? target.owner_path : GuardSubobjectPath{},
                        on_true.guard_bits, on_false.guard_bits});
                }
            }

            if (overall.detached_only) {
                if (guard_owner_var) {
                    detach_guard_slot_from_try_guards(state, expr_guards, guard_owner_var,
                                                      target.owner_path);
                }
                tit = guard.targets.erase(tit);
            } else {
                target.bits = overall.guard_bits;
                if (!is_multi_target && (overall.guard_bits & AdoptedGuard::Owns) &&
                    (overall.guard_bits & ~AdoptedGuard::Owns) && overall.has_owns_lock &&
                    overall.has_not_owns_lock) {
                    target.has_branch_vals = true;
                    target.on_owns = overall.owns_lock;
                    target.on_not_owns = overall.not_owns_lock;
                } else {
                    target.has_branch_vals = false;
                }
                ++tit;
            }
        };

        auto resolve_owned_slot_for_target =
            [&](const GuardSubobjectPath& owner_path,
                const GuardSubobjectPath& filter_owner_path) -> std::optional<LambdaCaptureSlot> {
            const GuardSubobjectPath rel = owner_path.strip_prefix(filter_owner_path);
            if (rel.empty() || !rel.steps.front().field) return std::nullopt;
            const FieldDecl* cap_field = rel.steps.front().field;
            if (summary.ref_capture_fields.count(cap_field)) return std::nullopt;
            GuardSubobjectPath sub;
            sub.steps.append(rel.steps.begin() + 1, rel.steps.end());
            LambdaCaptureSlot exact{cap_field, sub};
            if (summary.slot_effects.count(exact)) return exact;
            if (!sub.empty()) {
                LambdaCaptureSlot root{cap_field, GuardSubobjectPath{}};
                if (summary.slot_effects.count(root)) return root;
            }
            return std::nullopt;
        };

        auto apply_to_adopted_guard = [&](AdoptedGuard& guard,
                                          const VarDecl* guard_owner_var,
                                          const GuardSubobjectPath& filter_owner_path,
                                          bool use_aggregate_bits) {
            std::map<LambdaCaptureSlot, unsigned> slot_counts;
            if (!use_aggregate_bits) {
                for (const auto& [key, target] : guard.targets) {
                    if (!filter_owner_path.empty() &&
                        !target.owner_path.starts_with(filter_owner_path)) {
                        continue;
                    }
                    if (auto slot =
                            resolve_owned_slot_for_target(target.owner_path, filter_owner_path)) {
                        ++slot_counts[*slot];
                    }
                }
            }

            const bool allow_try_entries =
                can_emit_try_guard &&
                (!use_aggregate_bits || summary.lock_capture_fields.size() == 1);

            for (auto tit = guard.targets.begin(); tit != guard.targets.end();) {
                const AdoptedTarget& target = tit->second;
                if (!filter_owner_path.empty() &&
                    !target.owner_path.starts_with(filter_owner_path)) {
                    ++tit;
                    continue;
                }

                LambdaCallOpSummary::FieldEffect fe;
                bool is_multi_target = false;
                if (!use_aggregate_bits) {
                    if (auto slot = resolve_owned_slot_for_target(target.owner_path,
                                                                  filter_owner_path)) {
                        auto fit = summary.slot_effects.find(*slot);
                        if (fit == summary.slot_effects.end() ||
                            is_identity_effect(fit->second)) {
                            ++tit;
                            continue;
                        }
                        fe = fit->second;
                        is_multi_target = slot_counts[*slot] > 1;
                    } else if (std::optional<LambdaCallOpSummary::FieldEffect> agg =
                                   aggregate_lock_field_effect()) {
                        if (is_identity_effect(*agg)) {
                            ++tit;
                            continue;
                        }
                        fe = *agg;
                        is_multi_target = guard.targets.size() > 1;
                    } else {
                        ++tit;
                        continue;
                    }
                } else if (std::optional<LambdaCallOpSummary::FieldEffect> agg =
                               aggregate_lock_field_effect()) {
                    if (is_identity_effect(*agg)) {
                        ++tit;
                        continue;
                    }
                    fe = *agg;
                    is_multi_target = guard.targets.size() > 1;
                } else {
                    ++tit;
                    continue;
                }

                apply_effect_to_target(guard, tit, guard_owner_var, fe, is_multi_target,
                                       allow_try_entries);
            }
        };

        // 1. Owned by-value captures on the closure object (only mutable when the
        //    call operator's implicit/explicit object parameter is non-const).
        if (!lambda_call_op_is_const_self(md)) {
            if (const VarDecl* vd = extract_guard_var(receiver, &mutated_ptrs)) {
                if (auto it = state.adopted_guards.find(vd); it != state.adopted_guards.end()) {
                    apply_to_adopted_guard(it->second, vd, GuardSubobjectPath{},
                                           /*use_aggregate_bits=*/false);
                    if (it->second.targets.empty()) {
                        state.adopted_guards.erase(it);
                    }
                }
            } else if (const MemberGuardRef mref =
                           extract_member_guard(context, receiver, &mutated_ptrs);
                       mref.is_exact()) {
                if (auto it = state.adopted_guards.find(mref.owner_var);
                    it != state.adopted_guards.end()) {
                    apply_to_adopted_guard(it->second, mref.owner_var, mref.path,
                                           /*use_aggregate_bits=*/false);
                    if (it->second.targets.empty()) {
                        state.adopted_guards.erase(it);
                    }
                }
            } else if (const CXXBindTemporaryExpr* bte = extract_temp_guard_bte(raw_receiver)) {
                if (auto it = state.temp_guards.find(bte); it != state.temp_guards.end()) {
                    apply_to_adopted_guard(it->second.adopted_guard, nullptr, GuardSubobjectPath{},
                                           /*use_aggregate_bits=*/true);
                    if (std::optional<LambdaCallOpSummary::FieldEffect> agg =
                            aggregate_lock_field_effect()) {
                        const uint8_t exit_bits = agg->from_owns.exit_bits;
                        const bool may_own = (exit_bits & LambdaCallOpSummary::MayOwn) != 0;
                        const bool may_unlocked =
                            (exit_bits & LambdaCallOpSummary::MayUnlocked) != 0;
                        const bool may_released =
                            (exit_bits & LambdaCallOpSummary::MayReleased) != 0;
                        if (diagnose && agg->from_owns.internal_double_lock) {
                            for (const auto& [key, target] : it->second.acquired_guard.targets) {
                                if ((target.bits & AdoptedGuard::Owns) && !target.is_recursive) {
                                    report(diag_loc, diag_range, DiagKind::DoubleLock,
                                           kDiagDoubleLock);
                                    break;
                                }
                            }
                        }
                        if (may_released) {
                            for (const auto& [key, target] : it->second.acquired_guard.targets) {
                                if (!(target.bits & AdoptedGuard::Owns)) continue;
                                LockVal lv = get_lock_val(state, key, target.is_recursive);
                                for (uint8_t i = 0; i < target.own_count; ++i) {
                                    lv = lv.on_lock(target.is_shared);
                                }
                                mark_unlocked_guards_released(state, key);
                                invalidate_guards_for_mutex(state, expr_guards, key);
                                state.locks[key] = lv;
                                if (!target.wrapped_guards.empty()) {
                                    mark_wrapped_guards_acquired(
                                        state, key, target.wrapped_guards,
                                        (target.bits & AdoptedGuard::UnlockedByGuard) != 0);
                                }
                            }
                            if (!may_own) {
                                it->second.acquired_guard.targets.clear();
                            }
                        } else if (!may_own && may_unlocked) {
                            it->second.acquired_guard.targets.clear();
                        }
                    }
                    if (it->second.adopted_guard.targets.empty() &&
                        it->second.acquired_guard.targets.empty()) {
                        state.temp_guards.erase(it);
                    }
                }
            }
        }

        // 2. External reference / pointer / std::reference_wrapper captures.
        //    These can mutate enclosing tracked guards even when `operator()` is const,
        //    including across copies/moves of the closure and immediate invocations.
        if (!summary.ref_capture_fields.empty()) {
            struct EnclosingGuardBase {
                const VarDecl* owner_var = nullptr;
                GuardSubobjectPath base_path;
                bool has_dynamic = false;
            };

            auto collect_enclosing_bases = [&](auto& self, const Expr* e,
                                               llvm::SmallVectorImpl<EnclosingGuardBase>& out,
                                               bool& is_ambiguous, unsigned depth) -> void {
                if (!e || depth > 12) return;
                while (e) {
                    e = strip_wrappers(e);
                    if (!e) return;
                    const Expr* ref_inner = nullptr;
                    if (is_std_ref_or_cref_call(e, ref_inner) && ref_inner) {
                        e = ref_inner;
                        continue;
                    }
                    if (const auto* uo = dyn_cast<UnaryOperator>(e);
                        uo && (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref)) {
                        e = uo->getSubExpr();
                        continue;
                    }
                    if (const auto* call = dyn_cast<CallExpr>(e)) {
                        if (const FunctionDecl* fn = call->getDirectCallee();
                            fn && fn->getIdentifier() && fn->getName() == "addressof" &&
                            is_in_std_namespace(fn->getDeclContext()) &&
                            call->getNumArgs() == 1) {
                            e = call->getArg(0);
                            continue;
                        }
                    }
                    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(e)) {
                        const CXXMethodDecl* m = mce->getMethodDecl();
                        if (m && is_std_record_named(m->getParent(), "reference_wrapper") &&
                            mce->getNumArgs() == 0 &&
                            ((m->getIdentifier() && m->getName() == "get") ||
                             isa<CXXConversionDecl>(m))) {
                            e = get_member_call_receiver(mce);
                            continue;
                        }
                    }
                    break;
                }
                if (!e) return;
                if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
                    is_ambiguous = true;
                    self(self, co->getTrueExpr(), out, is_ambiguous, depth + 1);
                    self(self, co->getFalseExpr(), out, is_ambiguous, depth + 1);
                    return;
                }
                if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
                    is_ambiguous = true;
                    self(self, bco->getCommon(), out, is_ambiguous, depth + 1);
                    self(self, bco->getFalseExpr(), out, is_ambiguous, depth + 1);
                    return;
                }
                if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
                    if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
                        vd && !isa<ParmVarDecl>(vd) && vd->hasLocalStorage() &&
                        !mutated_ptrs.count(vd->getCanonicalDecl()) && vd->getAnyInitializer() &&
                        get_std_template_first_type_arg(vd->getType(), "reference_wrapper")) {
                        self(self, vd->getAnyInitializer(), out, is_ambiguous, depth + 1);
                        return;
                    }
                }
                if (const VarDecl* vd = extract_guard_var(e, &mutated_ptrs, 0, &context)) {
                    out.push_back(EnclosingGuardBase{vd, GuardSubobjectPath{}, false});
                    return;
                }
                if (const MemberGuardRef mref = extract_member_guard(context, e, &mutated_ptrs);
                    mref.owner_var) {
                    out.push_back(EnclosingGuardBase{mref.owner_var, mref.path,
                                                     mref.has_dynamic_index});
                }
            };

            llvm::SmallVector<const CXXRecordDecl*, 2> ref_owner_records;
            auto add_ref_owner = [&](const CXXRecordDecl* rd) {
                if (!rd || !rd->isLambda()) return;
                const CXXRecordDecl* canon_rd = rd->getCanonicalDecl();
                if (std::find(ref_owner_records.begin(), ref_owner_records.end(), canon_rd) ==
                    ref_owner_records.end()) {
                    ref_owner_records.push_back(canon_rd);
                }
            };
            add_ref_owner(md->getParent());
            for (const auto& [slot, fe] : summary.slot_effects) {
                if (summary.ref_capture_fields.count(slot.cap_field)) {
                    add_ref_owner(dyn_cast_or_null<CXXRecordDecl>(slot.cap_field->getParent()));
                }
            }

            for (const CXXRecordDecl* cap_rd : ref_owner_records) {
                llvm::DenseMap<const ValueDecl*, FieldDecl*> raw_captures;
                FieldDecl* this_field = nullptr;
                cap_rd->getCaptureFields(raw_captures, this_field);

                for (const LambdaCapture& cap : cap_rd->captures()) {
                if (!cap.capturesVariable()) continue;
                const ValueDecl* cap_val = cap.getCapturedVar();
                if (!cap_val) continue;
                const FieldDecl* raw_fd = raw_captures.lookup(cap_val);
                if (!raw_fd) continue;
                const FieldDecl* canon_fd = raw_fd->getCanonicalDecl();
                if (!summary.ref_capture_fields.count(canon_fd)) continue;

                llvm::SmallVector<EnclosingGuardBase, 2> bases;
                bool is_ambiguous = false;
                if (const auto* bd = dyn_cast<BindingDecl>(cap_val)) {
                    if (const Expr* binding = bd->getBinding()) {
                        collect_enclosing_bases(collect_enclosing_bases, binding, bases,
                                                is_ambiguous, 0);
                    }
                } else if (const auto* cap_vd = dyn_cast<VarDecl>(cap_val)) {
                    const VarDecl* canon_vd = cap_vd->getCanonicalDecl();
                    if (cap_vd->isInitCapture()) {
                        collect_enclosing_bases(collect_enclosing_bases, cap_vd->getInit(), bases,
                                                is_ambiguous, 0);
                    } else if (cap_vd->getType()->isReferenceType() &&
                               !is_lifetime_extended_local_ref(cap_vd)) {
                        if (const Expr* init = cap_vd->getAnyInitializer()) {
                            collect_enclosing_bases(collect_enclosing_bases, init, bases,
                                                    is_ambiguous, 0);
                        }
                    } else if (cap_vd->getType()->isPointerType()) {
                        if (cap_vd->hasLocalStorage() && !isa<ParmVarDecl>(cap_vd) &&
                            !mutated_ptrs.count(canon_vd)) {
                            if (const Expr* init = cap_vd->getAnyInitializer()) {
                                collect_enclosing_bases(collect_enclosing_bases, init, bases,
                                                        is_ambiguous, 0);
                            }
                        }
                    } else if (get_std_template_first_type_arg(cap_vd->getType(),
                                                               "reference_wrapper")) {
                        if (cap_vd->hasLocalStorage() && !isa<ParmVarDecl>(cap_vd) &&
                            !mutated_ptrs.count(canon_vd)) {
                            if (const Expr* init = cap_vd->getAnyInitializer()) {
                                collect_enclosing_bases(collect_enclosing_bases, init, bases,
                                                        is_ambiguous, 0);
                            }
                        }
                    } else {
                        bases.push_back(EnclosingGuardBase{canon_vd, GuardSubobjectPath{}, false});
                    }
                }
                if (bases.empty()) continue;

                // Collect exact lock slots and optional coarse aggregate fallback for `canon_fd`.
                llvm::SmallVector<std::pair<GuardSubobjectPath, LambdaCallOpSummary::FieldEffect>,
                                  2>
                    exact_slots;
                std::optional<LambdaCallOpSummary::FieldEffect> coarse_effect;
                for (const auto& [slot, fe] : summary.slot_effects) {
                    if (slot.cap_field != canon_fd) continue;
                    if (is_identity_effect(fe)) continue;
                    if (summary.lock_slots.count(slot)) {
                        exact_slots.push_back({slot.sub_path, fe});
                    } else if (slot.sub_path.empty()) {
                        coarse_effect = fe;
                    }
                }

                const bool weaken_effect = is_ambiguous || bases.size() > 1;
                for (const EnclosingGuardBase& base : bases) {
                    auto it = state.adopted_guards.find(base.owner_var);
                    if (it == state.adopted_guards.end()) continue;

                    std::set<GuardSubobjectPath> handled_exact_paths;
                    for (const auto& [sub_path, raw_fe] : exact_slots) {
                        LambdaCallOpSummary::FieldEffect fe = raw_fe;
                        const bool coarse_base = base.has_dynamic;
                        if (weaken_effect || coarse_base) {
                            fe.from_owns.exit_bits |= LambdaCallOpSummary::MayOwn;
                            fe.from_not_owns.exit_bits |= LambdaCallOpSummary::MayUnlocked;
                        }
                        const GuardSubobjectPath full_path = sub_path.prepend(base.base_path);
                        if (!coarse_base) {
                            handled_exact_paths.insert(full_path);
                        }
                        unsigned matched_count = 0;
                        for (const auto& [key, target] : it->second.targets) {
                            const bool matches =
                                coarse_base ? target.owner_path.starts_with(base.base_path)
                                            : (target.owner_path == full_path);
                            if (matches) ++matched_count;
                        }
                        if (matched_count == 0) continue;
                        const bool is_multi = coarse_base || weaken_effect || (matched_count > 1);
                        const bool allow_try = can_emit_try_guard && !is_multi;
                        for (auto tit = it->second.targets.begin();
                             tit != it->second.targets.end();) {
                            const bool matches =
                                coarse_base ? tit->second.owner_path.starts_with(base.base_path)
                                            : (tit->second.owner_path == full_path);
                            if (!matches) {
                                ++tit;
                                continue;
                            }
                            apply_effect_to_target(it->second, tit, base.owner_var, fe, is_multi,
                                                   allow_try);
                        }
                    }

                    if (coarse_effect) {
                        LambdaCallOpSummary::FieldEffect fe = *coarse_effect;
                        fe.from_owns.exit_bits |= LambdaCallOpSummary::MayOwn;
                        fe.from_not_owns.exit_bits |= LambdaCallOpSummary::MayUnlocked;
                        for (auto tit = it->second.targets.begin();
                             tit != it->second.targets.end();) {
                            if (!tit->second.owner_path.starts_with(base.base_path) ||
                                handled_exact_paths.count(tit->second.owner_path)) {
                                ++tit;
                                continue;
                            }
                            apply_effect_to_target(it->second, tit, base.owner_var, fe,
                                                   /*is_multi_target=*/true,
                                                   /*allow_try_entries=*/false);
                        }
                    }

                    if (it->second.targets.empty()) {
                        state.adopted_guards.erase(it);
                    }
                }
                }
            }
        }

        if (!pending_try_guard.entries.empty() && call_expr) {
            expr_guards[call_expr] = std::move(pending_try_guard);
        }
    }

    void apply_mutex_member_op(
        const CallExpr* call,
        llvm::StringRef mname,
        MutexKey key,
        bool is_rec,
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        bool diagnose,
        SourceLocation diag_loc,
        SourceRange diag_range) {
        const LockVal prev = get_lock_val(state, key, is_rec);
        if (mname == "lock" || mname == "lock_shared") {
            const bool is_shared = (mname == "lock_shared");
            const LockVal eff = get_effective_lock_val(state, key, is_rec);
            if (diagnose && !is_rec && eff.may_be_locked()) {
                report(diag_loc, diag_range, DiagKind::DoubleLock, kDiagDoubleLock);
            }
            mark_unlocked_guards_released(state, key);
            invalidate_guards_for_mutex(state, expr_guards, key);
            state.locks[key] = prev.on_lock(is_shared);
        } else if (mname == "unlock" || mname == "unlock_shared") {
            const bool is_shared = (mname == "unlock_shared");
            invalidate_guards_for_mutex(state, expr_guards, key);
            const LockVal next = prev.on_unlock(is_shared);
            state.locks[key] = next;
            if (!next.may_be_locked()) {
                for (auto& [vd, g] : state.adopted_guards) {
                    if (auto tit = g.targets.find(key); tit != g.targets.end()) {
                        if ((tit->second.bits & AdoptedGuard::Owns) == 0 &&
                            (tit->second.bits & AdoptedGuard::Released) != 0) {
                            tit->second.bits = AdoptedGuard::UnlockedByGuard;
                        }
                    }
                }
            }
        } else if (mname == "try_lock" || mname == "try_lock_for" || mname == "try_lock_until" ||
                   mname == "try_lock_shared" || mname == "try_lock_shared_for" ||
                   mname == "try_lock_shared_until") {
            const bool is_shared =
                (mname == "try_lock_shared" || mname == "try_lock_shared_for" ||
                 mname == "try_lock_shared_until");
            const LockVal on_success = prev.on_lock(is_shared);
            const LockVal on_failure = prev;
            mark_unlocked_guards_released(state, key);
            invalidate_guards_for_mutex(state, expr_guards, key);
            state.locks[key] = prev.on_try_lock(is_shared);
            if (call && call->getType()->isBooleanType()) {
                expr_guards[call] = TryLockGuard::make_single(
                    std::move(key), is_rec, /*true_means_locked=*/true, on_success, on_failure);
            }
        }
    }

    void apply_guard_member_op(
        const CallExpr* call,
        const CXXMethodDecl* md,
        const Expr* receiver,
        const Expr* swap_arg,
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        llvm::DenseMap<const CallExpr*, AdoptedMutex>& expr_mutex_ptrs,
        const llvm::DenseSet<const VarDecl*>& mutated_ptrs,
        bool diagnose,
        SourceLocation diag_loc,
        SourceRange diag_range) {
        if (!call || !md || !receiver) return;
        const auto* conv = dyn_cast<CXXConversionDecl>(md);
        const bool is_bool_conv =
            conv && conv->getConversionType().getCanonicalType()->isBooleanType();
        const llvm::StringRef gname =
            (!is_bool_conv && md->getIdentifier()) ? md->getName() : llvm::StringRef();

        if (gname == "swap" && swap_arg) {
            const VarDecl* lhs = extract_guard_var(receiver, &mutated_ptrs, 0, &context);
            const MemberGuardRef lhs_mref =
                lhs ? MemberGuardRef{} : extract_member_guard(context, receiver, &mutated_ptrs);
            const VarDecl* rhs = extract_guard_var(swap_arg, &mutated_ptrs, 0, &context);
            const MemberGuardRef rhs_mref =
                rhs ? MemberGuardRef{} : extract_member_guard(context, swap_arg, &mutated_ptrs);
            swap_guard_slots(state, expr_guards, lhs, lhs_mref, rhs, rhs_mref);
            return;
        }

        if (const VarDecl* vd = extract_guard_var(receiver, &mutated_ptrs, 0, &context)) {
            auto it = state.adopted_guards.find(vd);
            if (it != state.adopted_guards.end()) {
                if (is_bool_conv || gname == "owns_lock") {
                    if (it->second.targets.size() == 1 && call->getType()->isBooleanType()) {
                        const auto& [key, target] = *it->second.targets.begin();
                        const uint8_t bits = target.bits;
                        const bool may_own = (bits & AdoptedGuard::Owns) != 0;
                        const bool may_not_own = (bits & ~AdoptedGuard::Owns) != 0;
                        if (may_own && may_not_own) {
                            const LockVal cur = get_lock_val(state, key, target.is_recursive);
                            LockVal on_success = cur;
                            LockVal on_failure = cur;
                            if (target.has_branch_vals) {
                                on_success = target.on_owns;
                                on_failure = target.on_not_owns;
                            } else if (!target.is_recursive &&
                                       bits == (AdoptedGuard::Owns |
                                                AdoptedGuard::UnlockedByGuard)) {
                                on_success = LockVal::locked(false, target.is_shared);
                                on_failure = LockVal::unlocked(false);
                            } else if (!target.is_recursive &&
                                       (cur.bits & (target.is_shared ? LockVal::BitShared
                                                                     : LockVal::Bit1)) != 0) {
                                on_success.bits =
                                    target.is_shared ? LockVal::BitShared : LockVal::Bit1;
                            } else if ((cur.bits & LockVal::BitLockedMask) != 0) {
                                on_success.bits = cur.bits & LockVal::BitLockedMask;
                            }
                            const uint8_t not_own_bits =
                                static_cast<uint8_t>(bits & ~AdoptedGuard::Owns);
                            expr_guards[call] = TryLockGuard::make_single(
                                key, target.is_recursive, /*true_means_locked=*/true, on_success,
                                on_failure, vd, AdoptedGuard::Owns, not_own_bits);
                        }
                    }
                } else if (gname == "mutex") {
                    if (it->second.targets.size() == 1) {
                        const auto& [key, target] = *it->second.targets.begin();
                        if (!target.may_be_disassociated && target.wrapped_guards.empty()) {
                            expr_mutex_ptrs[call] = AdoptedMutex{key, target.is_recursive};
                        }
                    }
                } else if (gname == "unlock") {
                    invalidate_temp_moved_from(state, vd);
                    apply_guard_unlock(state, expr_guards, it->second);
                    for (auto& [key, target] : it->second.targets) {
                        target.bits = (target.bits & AdoptedGuard::Released)
                                          ? AdoptedGuard::Released
                                          : AdoptedGuard::UnlockedByGuard;
                        target.has_branch_vals = false;
                    }
                } else if (gname == "release") {
                    invalidate_temp_moved_from(state, vd);
                    if (it->second.targets.size() == 1) {
                        const auto& [key, target] = *it->second.targets.begin();
                        if (!target.may_be_disassociated && target.wrapped_guards.empty()) {
                            expr_mutex_ptrs[call] = AdoptedMutex{key, target.is_recursive};
                        }
                    }
                    detach_guard_var_from_try_guards(state, expr_guards, vd);
                    state.adopted_guards.erase(it);
                } else if (gname == "lock") {
                    invalidate_temp_moved_from(state, vd);
                    const bool multi = it->second.targets.size() > 1;
                    for (auto& [key, target] : it->second.targets) {
                        const LockVal prev = get_lock_val(state, key, target.is_recursive);
                        const LockVal eff = get_effective_lock_val(state, key, target.is_recursive);
                        if (diagnose && !target.is_recursive && eff.may_be_locked()) {
                            report(diag_loc, diag_range, DiagKind::DoubleLock, kDiagDoubleLock);
                        }
                        mark_unlocked_guards_released(state, key);
                        invalidate_guards_for_mutex(state, expr_guards, key);
                        state.locks[key] = multi ? prev.on_try_lock(target.is_shared)
                                                 : prev.on_lock(target.is_shared);
                        target.bits = multi
                                          ? static_cast<uint8_t>(AdoptedGuard::Owns |
                                                                 AdoptedGuard::UnlockedByGuard)
                                          : AdoptedGuard::Owns;
                        target.has_branch_vals = false;
                        if (!target.wrapped_guards.empty()) {
                            mark_wrapped_guards_acquired(state, key, target.wrapped_guards, multi);
                        }
                    }
                } else if (gname == "try_lock" || gname == "try_lock_for" ||
                           gname == "try_lock_until") {
                    invalidate_temp_moved_from(state, vd);
                    if (it->second.targets.size() == 1) {
                        auto& [key, target] = *it->second.targets.begin();
                        const LockVal prev = get_lock_val(state, key, target.is_recursive);
                        const LockVal on_success = prev.on_lock(target.is_shared);
                        const LockVal on_failure = prev;
                        const bool already_released =
                            (target.bits & AdoptedGuard::Released) != 0 ||
                            (!target.is_recursive && prev.may_be_locked());
                        const uint8_t not_own_bits = already_released
                                                         ? AdoptedGuard::Released
                                                         : AdoptedGuard::UnlockedByGuard;
                        mark_unlocked_guards_released(state, key);
                        invalidate_guards_for_mutex(state, expr_guards, key);
                        state.locks[key] = prev.on_try_lock(target.is_shared);
                        if (call->getType()->isBooleanType()) {
                            expr_guards[call] = TryLockGuard::make_single(
                                key, target.is_recursive, /*true_means_locked=*/true, on_success,
                                on_failure, vd, AdoptedGuard::Owns, not_own_bits);
                        }
                        target.bits = static_cast<uint8_t>(AdoptedGuard::Owns | not_own_bits);
                        target.has_branch_vals = true;
                        target.on_owns = on_success;
                        target.on_not_owns = on_failure;
                        if (!target.wrapped_guards.empty()) {
                            mark_wrapped_guards_try_acquired(state, key, target.wrapped_guards,
                                                             target.is_recursive, target.is_shared,
                                                             prev, /*allow_branch_vals=*/true);
                        }
                    } else {
                        for (auto& [key, target] : it->second.targets) {
                            const LockVal prev = get_lock_val(state, key, target.is_recursive);
                            const bool already_released =
                                (target.bits & AdoptedGuard::Released) != 0 ||
                                (!target.is_recursive && prev.may_be_locked());
                            const uint8_t not_own_bits = already_released
                                                             ? AdoptedGuard::Released
                                                             : AdoptedGuard::UnlockedByGuard;
                            mark_unlocked_guards_released(state, key);
                            invalidate_guards_for_mutex(state, expr_guards, key);
                            state.locks[key] = prev.on_try_lock(target.is_shared);
                            target.bits = static_cast<uint8_t>(AdoptedGuard::Owns | not_own_bits);
                            target.has_branch_vals = false;
                            if (!target.wrapped_guards.empty()) {
                                mark_wrapped_guards_try_acquired(state, key, target.wrapped_guards,
                                                                 target.is_recursive,
                                                                 target.is_shared, prev,
                                                                 /*allow_branch_vals=*/false);
                            }
                        }
                    }
                }
            }
        } else if (const MemberGuardRef mref =
                       extract_member_guard(context, receiver, &mutated_ptrs);
                   mref.is_exact()) {
            auto it = state.adopted_guards.find(mref.owner_var);
            if (it != state.adopted_guards.end()) {
                if (is_bool_conv || gname == "owns_lock") {
                    const MutexKey* found_key = nullptr;
                    const AdoptedTarget* found_target = nullptr;
                    unsigned matched_count = 0;
                    for (const auto& [key, target] : it->second.targets) {
                        if (target.owner_path != mref.path) continue;
                        found_key = &key;
                        found_target = &target;
                        ++matched_count;
                    }
                    if (matched_count == 1 && call->getType()->isBooleanType()) {
                        const uint8_t bits = found_target->bits;
                        const bool may_own = (bits & AdoptedGuard::Owns) != 0;
                        const bool may_not_own = (bits & ~AdoptedGuard::Owns) != 0;
                        if (may_own && may_not_own) {
                            const LockVal cur =
                                get_lock_val(state, *found_key, found_target->is_recursive);
                            LockVal on_success = cur;
                            LockVal on_failure = cur;
                            if (found_target->has_branch_vals) {
                                on_success = found_target->on_owns;
                                on_failure = found_target->on_not_owns;
                            } else if (!found_target->is_recursive &&
                                       bits == (AdoptedGuard::Owns |
                                                AdoptedGuard::UnlockedByGuard)) {
                                on_success = LockVal::locked(false, found_target->is_shared);
                                on_failure = LockVal::unlocked(false);
                            } else if (!found_target->is_recursive &&
                                       (cur.bits & (found_target->is_shared ? LockVal::BitShared
                                                                            : LockVal::Bit1)) !=
                                           0) {
                                on_success.bits = found_target->is_shared ? LockVal::BitShared
                                                                          : LockVal::Bit1;
                            } else if ((cur.bits & LockVal::BitLockedMask) != 0) {
                                on_success.bits = cur.bits & LockVal::BitLockedMask;
                            }
                            const uint8_t not_own_bits =
                                static_cast<uint8_t>(bits & ~AdoptedGuard::Owns);
                            expr_guards[call] = TryLockGuard::make_single(
                                *found_key, found_target->is_recursive, /*true_means_locked=*/true,
                                on_success, on_failure, mref.owner_var, AdoptedGuard::Owns,
                                not_own_bits, mref.path);
                        }
                    }
                } else if (gname == "unlock") {
                    AdoptedGuard matched;
                    for (auto& [key, target] : it->second.targets) {
                        if (target.owner_path != mref.path) continue;
                        matched.targets.emplace(key, target);
                    }
                    if (!matched.targets.empty()) {
                        apply_guard_unlock(state, expr_guards, matched);
                        for (auto& [key, target] : it->second.targets) {
                            if (target.owner_path != mref.path) continue;
                            target.bits = (target.bits & AdoptedGuard::Released)
                                              ? AdoptedGuard::Released
                                              : AdoptedGuard::UnlockedByGuard;
                            target.has_branch_vals = false;
                        }
                    }
                } else if (gname == "release") {
                    AdoptedGuard removed = extract_targets_for_path(it->second, mref.path);
                    if (removed.targets.size() == 1) {
                        const auto& [key, target] = *removed.targets.begin();
                        if (!target.may_be_disassociated && target.wrapped_guards.empty()) {
                            expr_mutex_ptrs[call] = AdoptedMutex{key, target.is_recursive};
                        }
                    }
                    detach_guard_slot_from_try_guards(state, expr_guards, mref.owner_var,
                                                      mref.path);
                    if (it->second.targets.empty()) {
                        state.adopted_guards.erase(it);
                    }
                } else if (gname == "lock") {
                    unsigned matched_count = 0;
                    for (const auto& [key, target] : it->second.targets) {
                        if (target.owner_path == mref.path) ++matched_count;
                    }
                    const bool multi = matched_count > 1;
                    for (auto& [key, target] : it->second.targets) {
                        if (target.owner_path != mref.path) continue;
                        const LockVal prev = get_lock_val(state, key, target.is_recursive);
                        const LockVal eff = get_effective_lock_val(state, key, target.is_recursive);
                        if (diagnose && !target.is_recursive && eff.may_be_locked()) {
                            report(diag_loc, diag_range, DiagKind::DoubleLock, kDiagDoubleLock);
                        }
                        mark_unlocked_guards_released(state, key);
                        invalidate_guards_for_mutex(state, expr_guards, key);
                        state.locks[key] = multi ? prev.on_try_lock(target.is_shared)
                                                 : prev.on_lock(target.is_shared);
                        target.bits = multi
                                          ? static_cast<uint8_t>(AdoptedGuard::Owns |
                                                                 AdoptedGuard::UnlockedByGuard)
                                          : AdoptedGuard::Owns;
                        target.has_branch_vals = false;
                        if (!target.wrapped_guards.empty()) {
                            mark_wrapped_guards_acquired(state, key, target.wrapped_guards, multi);
                        }
                    }
                } else if (gname == "try_lock" || gname == "try_lock_for" ||
                           gname == "try_lock_until") {
                    unsigned matched_count = 0;
                    for (const auto& [key, target] : it->second.targets) {
                        if (target.owner_path == mref.path) ++matched_count;
                    }
                    const bool single = (matched_count == 1);
                    for (auto& [key, target] : it->second.targets) {
                        if (target.owner_path != mref.path) continue;
                        const LockVal prev = get_lock_val(state, key, target.is_recursive);
                        const LockVal on_success = prev.on_lock(target.is_shared);
                        const LockVal on_failure = prev;
                        const bool already_released =
                            (target.bits & AdoptedGuard::Released) != 0 ||
                            (!target.is_recursive && prev.may_be_locked());
                        const uint8_t not_own_bits = already_released
                                                         ? AdoptedGuard::Released
                                                         : AdoptedGuard::UnlockedByGuard;
                        mark_unlocked_guards_released(state, key);
                        invalidate_guards_for_mutex(state, expr_guards, key);
                        state.locks[key] = prev.on_try_lock(target.is_shared);
                        if (single && call->getType()->isBooleanType()) {
                            expr_guards[call] = TryLockGuard::make_single(
                                key, target.is_recursive, /*true_means_locked=*/true, on_success,
                                on_failure, mref.owner_var, AdoptedGuard::Owns, not_own_bits,
                                mref.path);
                        }
                        target.bits = static_cast<uint8_t>(AdoptedGuard::Owns | not_own_bits);
                        if (single) {
                            target.has_branch_vals = true;
                            target.on_owns = on_success;
                            target.on_not_owns = on_failure;
                        } else {
                            target.has_branch_vals = false;
                        }
                        if (!target.wrapped_guards.empty()) {
                            mark_wrapped_guards_try_acquired(state, key, target.wrapped_guards,
                                                             target.is_recursive, target.is_shared,
                                                             prev, /*allow_branch_vals=*/single);
                        }
                    }
                } else if (gname == "mutex") {
                    const MutexKey* found_key = nullptr;
                    const AdoptedTarget* found_target = nullptr;
                    unsigned matched_count = 0;
                    for (const auto& [key, target] : it->second.targets) {
                        if (target.owner_path != mref.path) continue;
                        found_key = &key;
                        found_target = &target;
                        ++matched_count;
                    }
                    if (matched_count == 1 && !found_target->may_be_disassociated &&
                        found_target->wrapped_guards.empty()) {
                        expr_mutex_ptrs[call] =
                            AdoptedMutex{*found_key, found_target->is_recursive};
                    }
                }
            }
        } else if (const TempGuardTarget temp_ref = extract_temp_member_guard(context, receiver);
                   temp_ref.bte != nullptr) {
            auto it = state.temp_guards.find(temp_ref.bte);
            if (it != state.temp_guards.end()) {
                const bool exact_sub = !temp_ref.path.empty();
                auto record_single_mutex_ptr = [&](const AdoptedGuard& g) -> bool {
                    const MutexKey* found_key = nullptr;
                    const AdoptedTarget* found_target = nullptr;
                    unsigned matched_count = 0;
                    for (const auto& [key, target] : g.targets) {
                        if (exact_sub && target.owner_path != temp_ref.path) continue;
                        found_key = &key;
                        found_target = &target;
                        ++matched_count;
                    }
                    if (matched_count == 1 && !found_target->may_be_disassociated &&
                        found_target->wrapped_guards.empty()) {
                        expr_mutex_ptrs[call] =
                            AdoptedMutex{*found_key, found_target->is_recursive};
                        return true;
                    }
                    return false;
                };
                if (gname == "mutex") {
                    if (!record_single_mutex_ptr(it->second.adopted_guard)) {
                        record_single_mutex_ptr(it->second.acquired_guard);
                    }
                } else if (gname == "unlock") {
                    if (!exact_sub) {
                        if (!it->second.adopted_guard.targets.empty()) {
                            apply_guard_unlock(state, expr_guards, it->second.adopted_guard);
                        }
                        state.temp_guards.erase(it);
                    } else {
                        AdoptedGuard removed_adopted =
                            extract_targets_for_path(it->second.adopted_guard, temp_ref.path);
                        if (!removed_adopted.targets.empty()) {
                            apply_guard_unlock(state, expr_guards, removed_adopted);
                        }
                        (void)extract_targets_for_path(it->second.acquired_guard, temp_ref.path);
                        if (it->second.adopted_guard.targets.empty() &&
                            it->second.acquired_guard.targets.empty()) {
                            state.temp_guards.erase(it);
                        }
                    }
                } else if (gname == "release") {
                    if (!exact_sub) {
                        if (!record_single_mutex_ptr(it->second.adopted_guard)) {
                            record_single_mutex_ptr(it->second.acquired_guard);
                        }
                        commit_temp_acquired_locks(state, expr_guards, it->second.acquired_guard);
                        state.temp_guards.erase(it);
                    } else {
                        if (!record_single_mutex_ptr(it->second.adopted_guard)) {
                            record_single_mutex_ptr(it->second.acquired_guard);
                        }
                        (void)extract_targets_for_path(it->second.adopted_guard, temp_ref.path);
                        AdoptedGuard removed_acq =
                            extract_targets_for_path(it->second.acquired_guard, temp_ref.path);
                        commit_temp_acquired_locks(state, expr_guards, removed_acq);
                        if (it->second.adopted_guard.targets.empty() &&
                            it->second.acquired_guard.targets.empty()) {
                            state.temp_guards.erase(it);
                        }
                    }
                } else if (gname == "lock" && !it->second.adopted_guard.targets.empty()) {
                    unsigned matched_count = 0;
                    for (const auto& [key, target] : it->second.adopted_guard.targets) {
                        if (exact_sub && target.owner_path != temp_ref.path) continue;
                        ++matched_count;
                    }
                    const bool multi = matched_count > 1;
                    for (auto& [key, target] : it->second.adopted_guard.targets) {
                        if (exact_sub && target.owner_path != temp_ref.path) continue;
                        const LockVal prev = get_lock_val(state, key, target.is_recursive);
                        const LockVal eff = get_effective_lock_val(state, key, target.is_recursive);
                        if (diagnose && !target.is_recursive && eff.may_be_locked()) {
                            report(diag_loc, diag_range, DiagKind::DoubleLock, kDiagDoubleLock);
                        }
                        mark_unlocked_guards_released(state, key);
                        invalidate_guards_for_mutex(state, expr_guards, key);
                        state.locks[key] = multi ? prev.on_try_lock(target.is_shared)
                                                 : prev.on_lock(target.is_shared);
                        target.bits = multi
                                          ? static_cast<uint8_t>(AdoptedGuard::Owns |
                                                                 AdoptedGuard::UnlockedByGuard)
                                          : AdoptedGuard::Owns;
                        target.has_branch_vals = false;
                        if (!target.wrapped_guards.empty()) {
                            mark_wrapped_guards_acquired(state, key, target.wrapped_guards, multi);
                        }
                    }
                }
            }
        }
    }

    void apply_rvalue_ref_guard_args(
        const CallExpr* call,
        const FunctionDecl* callee,
        unsigned start_arg_idx,
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const llvm::DenseSet<const VarDecl*>& mutated_ptrs) {
        if (!call || !callee) return;
        const auto* md = dyn_cast<CXXMethodDecl>(callee);
        if (md && md->isVirtual() && !is_effectively_final_method(md)) {
            const auto* mce = dyn_cast<CXXMemberCallExpr>(call);
            const auto* me =
                mce ? dyn_cast_or_null<MemberExpr>(strip_wrappers(mce->getCallee())) : nullptr;
            if (!me || !me->hasQualifier()) return;
        }
        const unsigned arg_offset = call_expr_param_arg_offset(call, callee);
        const bool explicit_obj_mce =
            isa<CXXMemberCallExpr>(call) && md && md->isExplicitObjectMemberFunction();
        const unsigned first_idx = std::max(arg_offset, start_arg_idx);
        for (unsigned i = first_idx; i < call->getNumArgs(); ++i) {
            const unsigned param_idx = (i - arg_offset) + (explicit_obj_mce ? 1u : 0u);
            if (param_idx >= callee->getNumParams()) break;
            const QualType pty = callee->getParamDecl(param_idx)->getType();
            if (!pty->isRValueReferenceType() ||
                pty.getNonReferenceType().isConstQualified()) {
                continue;
            }
            if (const VarDecl* moved_vd =
                    extract_moved_guard_var(call->getArg(i), &mutated_ptrs)) {
                auto it = state.adopted_guards.find(moved_vd);
                if (it == state.adopted_guards.end()) continue;
                if (get_rvalue_param_effect(callee, param_idx) !=
                    RValueParamEffect::ConsumedAndFreed) {
                    continue;
                }
                invalidate_temp_moved_from(state, moved_vd);
                apply_guard_unlock(state, expr_guards, it->second);
                state.adopted_guards.erase(it);
                detach_guard_var_from_try_guards(state, expr_guards, moved_vd);
            } else if (const MemberGuardRef moved_mref = extract_member_guard(
                           context, call->getArg(i), &mutated_ptrs, /*unwrap_move=*/true);
                       moved_mref.is_exact()) {
                auto it = state.adopted_guards.find(moved_mref.owner_var);
                if (it == state.adopted_guards.end()) continue;
                if (get_rvalue_param_effect(callee, param_idx) !=
                    RValueParamEffect::ConsumedAndFreed) {
                    continue;
                }
                AdoptedGuard moved =
                    extract_targets_for_path(it->second, moved_mref.path);
                if (it->second.targets.empty()) {
                    state.adopted_guards.erase(it);
                }
                if (!moved.targets.empty()) {
                    apply_guard_unlock(state, expr_guards, moved);
                }
                detach_guard_slot_from_try_guards(state, expr_guards, moved_mref.owner_var,
                                                  moved_mref.path);
            } else if (const CXXBindTemporaryExpr* rhs_bte =
                           extract_temp_guard_bte(call->getArg(i), /*unwrap_move=*/true)) {
                auto it = state.temp_guards.find(rhs_bte);
                if (it == state.temp_guards.end()) continue;
                if (get_rvalue_param_effect(callee, param_idx) !=
                    RValueParamEffect::ConsumedAndFreed) {
                    continue;
                }
                if (!it->second.adopted_guard.targets.empty()) {
                    apply_guard_unlock(state, expr_guards, it->second.adopted_guard);
                }
                state.temp_guards.erase(it);
            }
        }
    }

    static void eval_mutex_dtor(
        const VarDecl* vd,
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards) {
        if (!vd) return;
        const VarDecl* canon = vd->getCanonicalDecl();
        invalidate_temp_moved_from(state, canon);
        detach_guard_var_from_try_guards(state, expr_guards, canon);
        auto it = state.adopted_guards.find(canon);
        if (it == state.adopted_guards.end()) return;
        AdoptedGuard dying = std::move(it->second);
        state.adopted_guards.erase(it);
        apply_guard_unlock(state, expr_guards, dying);
    }

    void collect_owned_guard_ctors_impl(
        const Expr* e,
        const VarDecl* owner_var,
        const GuardSubobjectPath& path,
        const CXXBindTemporaryExpr* owner_bte,
        const llvm::DenseSet<const CXXBindTemporaryExpr*>& cfg_temp_dtors,
        const llvm::DenseSet<const VarDecl*>& mutated_ptrs,
        llvm::DenseSet<const CXXConstructExpr*>& var_init_ctors,
        GuardExprOwnerMaps& maps,
        bool record_die,
        unsigned depth,
        bool allow_elided_temp_bte = false) const {
        if (!e || depth > 16) return;
        while (e) {
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
            } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
                e = p->getSubExpr();
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                if (!allow_elided_temp_bte && bte != owner_bte && cfg_temp_dtors.count(bte)) {
                    return;
                }
                e = bte->getSubExpr();
            } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(e);
                       ice && (ice->getCastKind() == CK_NoOp ||
                               ice->getCastKind() == CK_ConstructorConversion)) {
                e = ice->getSubExpr();
            } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e);
                       fce && (fce->getCastKind() == CK_NoOp ||
                               fce->getCastKind() == CK_ConstructorConversion)) {
                e = fce->getSubExpr();
            } else if (const auto* ece = dyn_cast<ExplicitCastExpr>(e);
                       ece && ece->getCastKind() == CK_NoOp) {
                e = ece->getSubExpr();
            } else if (const auto* bo = dyn_cast<BinaryOperator>(e);
                       bo && bo->getOpcode() == BO_Comma) {
                e = bo->getRHS();
            } else {
                break;
            }
        }
        if (!e) return;
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
            if (record_die) {
                if (owner_var) {
                    maps.die_to_owner_var[die] = OwnedGuardTarget{owner_var, path};
                } else if (owner_bte) {
                    maps.die_to_temp_bte[die] = TempGuardTarget{owner_bte, path};
                }
            } else if (const Expr* sub = die->getExpr()) {
                collect_owned_guard_ctors_impl(sub, owner_var, path, owner_bte, cfg_temp_dtors,
                                               mutated_ptrs, var_init_ctors, maps,
                                               /*record_die=*/false, depth + 1,
                                               allow_elided_temp_bte);
            }
            return;
        }
        if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
            collect_owned_guard_ctors_impl(co->getTrueExpr(), owner_var, path, owner_bte,
                                           cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps,
                                           record_die, depth + 1, allow_elided_temp_bte);
            collect_owned_guard_ctors_impl(co->getFalseExpr(), owner_var, path, owner_bte,
                                           cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps,
                                           record_die, depth + 1, allow_elided_temp_bte);
            return;
        }
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
            collect_owned_guard_ctors_impl(bco->getCommon(), owner_var, path, owner_bte,
                                           cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps,
                                           record_die, depth + 1, allow_elided_temp_bte);
            collect_owned_guard_ctors_impl(bco->getFalseExpr(), owner_var, path, owner_bte,
                                           cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps,
                                           record_die, depth + 1, allow_elided_temp_bte);
            return;
        }
        if (const auto* le = dyn_cast<LambdaExpr>(e)) {
            llvm::DenseMap<const ValueDecl*, FieldDecl*> capture_fields;
            FieldDecl* this_field = nullptr;
            if (const CXXRecordDecl* lrd = le->getLambdaClass()) {
                lrd->getCaptureFields(capture_fields, this_field);
            }
            auto cap_it = le->capture_begin();
            auto cap_end = le->capture_end();
            for (const Expr* cap_init : le->capture_inits()) {
                const LambdaCapture* cap = (cap_it != cap_end) ? &(*cap_it++) : nullptr;
                if (!cap_init) continue;
                if (cap && cap->getCaptureKind() == LCK_ByRef) continue;
                const FieldDecl* cap_field = nullptr;
                if (cap && cap->capturesVariable()) {
                    const ValueDecl* cap_decl = cap->getCapturedVar();
                    if (const auto* cap_vd = dyn_cast_or_null<VarDecl>(cap_decl);
                        cap_vd && cap_vd->getType()->isReferenceType()) {
                        continue;
                    }
                    if (cap_decl) {
                        if (auto fit = capture_fields.find(cap_decl);
                            fit != capture_fields.end() && fit->second) {
                            cap_field = fit->second->getCanonicalDecl();
                        }
                    }
                }
                collect_owned_guard_ctors_impl(cap_init, owner_var, path.with_field(cap_field),
                                               owner_bte, cfg_temp_dtors, mutated_ptrs,
                                               var_init_ctors, maps, record_die, depth + 1);
            }
            return;
        }
        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(e)) {
            const llvm::ArrayRef<Expr*> inits = plie->getInitExprs();
            if (plie->getType()->isArrayType()) {
                for (unsigned idx = 0; idx < inits.size(); ++idx) {
                    collect_owned_guard_ctors_impl(
                        inits[idx], owner_var, path.with_index(static_cast<int64_t>(idx)),
                        owner_bte, cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps, record_die,
                        depth + 1, /*allow_elided_temp_bte=*/true);
                }
                if (const Expr* filler = plie->getArrayFiller()) {
                    const auto* cat = context.getAsConstantArrayType(plie->getType());
                    const uint64_t total_elems = cat ? cat->getSize().getZExtValue() : 0;
                    const uint64_t remaining =
                        (total_elems > inits.size()) ? (total_elems - inits.size()) : 0;
                    if (remaining == 1) {
                        collect_owned_guard_ctors_impl(
                            filler, owner_var, path.with_index(static_cast<int64_t>(inits.size())),
                            owner_bte, cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps,
                            record_die, depth + 1, /*allow_elided_temp_bte=*/true);
                    } else if (remaining > 1) {
                        collect_owned_guard_ctors_impl(
                            filler, owner_var, GuardSubobjectPath{}, owner_bte, cfg_temp_dtors,
                            mutated_ptrs, var_init_ctors, maps, record_die, depth + 1,
                            /*allow_elided_temp_bte=*/true);
                    }
                }
                return;
            }
            if (inits.size() == 1 &&
                inits[0]->getType().getCanonicalType().getUnqualifiedType() ==
                    plie->getType().getCanonicalType().getUnqualifiedType()) {
                collect_owned_guard_ctors_impl(inits[0], owner_var, path, owner_bte, cfg_temp_dtors,
                                               mutated_ptrs, var_init_ctors, maps, record_die,
                                               depth + 1, /*allow_elided_temp_bte=*/true);
                return;
            }
            const RecordDecl* rd = plie->getType()->getAsRecordDecl();
            if (!rd || rd->isUnion()) return;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd);
                cxx_rd && is_std_array_record(cxx_rd)) {
                if (!inits.empty()) {
                    collect_owned_guard_ctors_impl(inits[0], owner_var, path, owner_bte,
                                                   cfg_temp_dtors, mutated_ptrs, var_init_ctors,
                                                   maps, record_die, depth + 1,
                                                   /*allow_elided_temp_bte=*/true);
                }
                return;
            }
            unsigned idx = 0;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                for (unsigned b = 0; b < cxx_rd->getNumBases() && idx < inits.size();
                     ++b, ++idx) {
                    collect_owned_guard_ctors_impl(inits[idx], owner_var, path, owner_bte,
                                                   cfg_temp_dtors, mutated_ptrs, var_init_ctors,
                                                   maps, record_die, depth + 1,
                                                   /*allow_elided_temp_bte=*/true);
                }
            }
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isUnnamedBitField()) continue;
                if (idx >= inits.size()) break;
                if (!fd->getType()->isReferenceType()) {
                    collect_owned_guard_ctors_impl(
                        inits[idx], owner_var, path.with_field(fd->getCanonicalDecl()), owner_bte,
                        cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps, record_die, depth + 1,
                        /*allow_elided_temp_bte=*/true);
                }
                ++idx;
            }
            return;
        }
        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) return;
            if (sem->getType()->isArrayType()) {
                for (unsigned idx = 0; idx < sem->getNumInits(); ++idx) {
                    collect_owned_guard_ctors_impl(
                        sem->getInit(idx), owner_var, path.with_index(static_cast<int64_t>(idx)),
                        owner_bte, cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps, record_die,
                        depth + 1);
                }
                if (sem->hasArrayFiller()) {
                    if (const Expr* filler = sem->getArrayFiller()) {
                        const auto* cat = context.getAsConstantArrayType(sem->getType());
                        const uint64_t total_elems = cat ? cat->getSize().getZExtValue() : 0;
                        const uint64_t remaining = (total_elems > sem->getNumInits())
                                                       ? (total_elems - sem->getNumInits())
                                                       : 0;
                        if (remaining == 1) {
                            collect_owned_guard_ctors_impl(
                                filler, owner_var,
                                path.with_index(static_cast<int64_t>(sem->getNumInits())),
                                owner_bte, cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps,
                                record_die, depth + 1);
                        } else if (remaining > 1) {
                            collect_owned_guard_ctors_impl(
                                filler, owner_var, GuardSubobjectPath{}, owner_bte, cfg_temp_dtors,
                                mutated_ptrs, var_init_ctors, maps, record_die, depth + 1);
                        }
                    }
                }
                return;
            }
            if (sem->getNumInits() == 1 &&
                sem->getInit(0)->getType().getCanonicalType().getUnqualifiedType() ==
                    sem->getType().getCanonicalType().getUnqualifiedType()) {
                collect_owned_guard_ctors_impl(sem->getInit(0), owner_var, path, owner_bte,
                                               cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps,
                                               record_die, depth + 1);
                return;
            }
            const RecordDecl* rd = sem->getType()->getAsRecordDecl();
            if (!rd || rd->isUnion()) return;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd);
                cxx_rd && is_std_array_record(cxx_rd)) {
                if (sem->getNumInits() > 0) {
                    collect_owned_guard_ctors_impl(sem->getInit(0), owner_var, path, owner_bte,
                                                   cfg_temp_dtors, mutated_ptrs, var_init_ctors,
                                                   maps, record_die, depth + 1);
                }
                return;
            }
            unsigned idx = 0;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                for (unsigned b = 0; b < cxx_rd->getNumBases() && idx < sem->getNumInits();
                     ++b, ++idx) {
                    collect_owned_guard_ctors_impl(sem->getInit(idx), owner_var, path, owner_bte,
                                                   cfg_temp_dtors, mutated_ptrs, var_init_ctors,
                                                   maps, record_die, depth + 1);
                }
            }
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isUnnamedBitField()) continue;
                if (idx >= sem->getNumInits()) break;
                if (!fd->getType()->isReferenceType()) {
                    collect_owned_guard_ctors_impl(
                        sem->getInit(idx), owner_var, path.with_field(fd->getCanonicalDecl()),
                        owner_bte, cfg_temp_dtors, mutated_ptrs, var_init_ctors, maps, record_die,
                        depth + 1);
                }
                ++idx;
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(e); call && is_std_exchange_call(call)) {
            if (owner_var) {
                maps.call_to_owner_var[call] = OwnedGuardTarget{owner_var, path};
            } else if (owner_bte) {
                maps.call_to_temp_bte[call] = TempGuardTarget{owner_bte, path};
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (!cd || var_init_ctors.count(ctor)) return;
            if (is_std_lock_guard_record(cd->getParent())) {
                if (cd->isCopyOrMoveConstructor() && ctor->getNumArgs() == 1) {
                    const Expr* inner = strip_wrappers(ctor->getArg(0));
                    if (isa_and_nonnull<CXXConstructExpr>(inner) ||
                        isa_and_nonnull<CXXFunctionalCastExpr>(inner) ||
                        isa_and_nonnull<ConditionalOperator>(inner) ||
                        isa_and_nonnull<BinaryConditionalOperator>(inner)) {
                        var_init_ctors.insert(ctor);
                        collect_owned_guard_ctors_impl(
                            ctor->getArg(0), owner_var, path, owner_bte, cfg_temp_dtors,
                            mutated_ptrs, var_init_ctors, maps, record_die, depth + 1);
                        return;
                    }
                }
                if (owner_var) {
                    maps.ctor_to_owner_var[ctor] = OwnedGuardTarget{owner_var, path};
                } else if (owner_bte) {
                    maps.ctor_to_temp_bte[ctor] = TempGuardTarget{owner_bte, path};
                }
                return;
            }
            if (cd->isMoveConstructor() && ctor->getNumArgs() == 1) {
                if (owner_var) {
                    maps.ctor_to_owner_var[ctor] = OwnedGuardTarget{owner_var, path};
                } else if (owner_bte) {
                    maps.ctor_to_temp_bte[ctor] = TempGuardTarget{owner_bte, path};
                }
                if (!extract_moved_guard_var(ctor->getArg(0), &mutated_ptrs)) {
                    collect_owned_guard_ctors_impl(
                        ctor->getArg(0), owner_var, path, owner_bte, cfg_temp_dtors, mutated_ptrs,
                        var_init_ctors, maps, record_die, depth + 1);
                }
            } else if (ctor->getNumArgs() > 0) {
                if (owner_var) {
                    maps.ctor_to_owner_var[ctor] = OwnedGuardTarget{owner_var, path};
                } else if (owner_bte) {
                    maps.ctor_to_temp_bte[ctor] = TempGuardTarget{owner_bte, path};
                }
            }
        }
    }

    void eval_mutex_stmt(
        const Stmt* s,
        MutexCfgState& state,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        llvm::DenseMap<const CallExpr*, AdoptedMutex>& expr_mutex_ptrs,
        const llvm::DenseSet<const CXXConstructExpr*>& var_init_ctors,
        const GuardExprOwnerMaps& owner_maps,
        const llvm::DenseSet<const CXXBindTemporaryExpr*>& cfg_temp_dtors,
        const llvm::DenseSet<const VarDecl*>& mutated_ptrs,
        bool diagnose,
        const llvm::DenseSet<const Stmt*>& cfg_stmts,
        bool is_top,
        SourceLocation override_loc = SourceLocation(),
        SourceRange override_range = SourceRange(),
        unsigned default_depth = 0) {
        if (!s) return;
        if (!is_top && cfg_stmts.count(s)) return;
        auto eval_child = [&](const Stmt* child) {
            eval_mutex_stmt(child, state, expr_guards, expr_mutex_ptrs, var_init_ctors, owner_maps,
                            cfg_temp_dtors, mutated_ptrs, diagnose, cfg_stmts, false, override_loc,
                            override_range, default_depth);
        };
        auto report_double_lock = [&](SourceLocation loc, SourceRange range) {
            if (override_loc.isValid()) {
                report(override_loc, override_range, DiagKind::DoubleLock, kDiagDoubleLock);
            } else {
                report(loc, range, DiagKind::DoubleLock, kDiagDoubleLock);
            }
        };

        auto eval_default_subexpr = [&](const Expr* sub,
                                        bool elide_top_guard,
                                        SourceLocation next_loc,
                                        SourceRange next_range,
                                        const OwnedGuardTarget* die_owner = nullptr,
                                        const TempGuardTarget* die_temp = nullptr) {
            if (!sub || default_depth > 8) return;
            // Track any nested non-elided temporary lock guards inside `sub` that
            // were NOT already emitted as CFGTemporaryDtor elements by Clang's CFG,
            // and destroy them when exiting this default expression.
            llvm::DenseSet<const CXXConstructExpr*> elided_ctors;
            auto mark_elided_expr = [&](const Expr* e) {
                const Expr* root = e;
                while (const auto* bo =
                           dyn_cast_or_null<BinaryOperator>(strip_wrappers(root))) {
                    if (bo->getOpcode() != BO_Comma) break;
                    root = bo->getRHS();
                }
                unwrap_lock_guard_init_ctor(root, &elided_ctors);
            };
            if (elide_top_guard) {
                mark_elided_expr(sub);
            }

            llvm::SmallVector<std::pair<const CXXConstructExpr*, const CXXBindTemporaryExpr*>, 2>
                nested_temps;
            llvm::SmallVector<std::pair<const CallExpr*, const CXXBindTemporaryExpr*>, 2>
                nested_call_temps;
            struct DefaultExprTempCollector {
                const llvm::DenseSet<const CXXConstructExpr*>& var_init_ctors;
                const GuardExprOwnerMaps& existing;
                llvm::DenseSet<const CXXConstructExpr*>& elided;
                llvm::SmallVectorImpl<
                    std::pair<const CXXConstructExpr*, const CXXBindTemporaryExpr*>>& out;
                llvm::SmallVectorImpl<
                    std::pair<const CallExpr*, const CXXBindTemporaryExpr*>>& call_out;

                void mark_elided_init(const Expr* e) {
                    const Expr* root = e;
                    while (const auto* bo =
                               dyn_cast_or_null<BinaryOperator>(strip_wrappers(root))) {
                        if (bo->getOpcode() != BO_Comma) break;
                        root = bo->getRHS();
                    }
                    unwrap_lock_guard_init_ctor(root, &elided);
                }

                void walk(const Stmt* st) {
                    if (!st) return;
                    if (isa<UnaryExprOrTypeTraitExpr>(st) || isa<CXXNoexceptExpr>(st) ||
                        isa<RequiresExpr>(st) || isa<CXXDefaultInitExpr>(st) ||
                        isa<CXXDefaultArgExpr>(st)) {
                        return;
                    }
                    if (const auto* te = dyn_cast<CXXTypeidExpr>(st)) {
                        if (!te->isPotentiallyEvaluated() || te->isTypeOperand()) return;
                        walk(te->getExprOperand());
                        return;
                    }
                    if (const auto* le = dyn_cast<LambdaExpr>(st)) {
                        for (const Expr* cap_init : le->capture_inits()) {
                            if (!cap_init) continue;
                            mark_elided_init(cap_init);
                            walk(cap_init);
                        }
                        return;
                    }
                    if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(st);
                        mte && mte->getExtendingDecl()) {
                        mark_elided_init(mte->getSubExpr());
                    }
                    if (const auto* ile = dyn_cast<InitListExpr>(st)) {
                        const InitListExpr* sem =
                            ile->isSemanticForm() ? ile : ile->getSemanticForm();
                        if (sem) {
                            for (const Expr* elem : sem->inits()) {
                                if (!elem) continue;
                                mark_elided_init(elem);
                                walk(elem);
                            }
                            return;
                        }
                    }
                    if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(st)) {
                        const Expr* inner = bte->getSubExpr();
                        while (inner) {
                            if (const auto* p = dyn_cast<ParenExpr>(inner)) {
                                inner = p->getSubExpr();
                            } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(inner)) {
                                inner = ice->getSubExpr();
                            } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(inner)) {
                                inner = fce->getSubExpr();
                            } else {
                                break;
                            }
                        }
                        if (const auto* ctor = dyn_cast_or_null<CXXConstructExpr>(inner)) {
                            const CXXConstructorDecl* cd = ctor->getConstructor();
                            if (cd && is_std_lock_guard_record(cd->getParent()) &&
                                !var_init_ctors.count(ctor) && !elided.count(ctor) &&
                                !existing.ctor_to_temp_bte.count(ctor)) {
                                out.push_back({ctor, bte});
                            }
                        } else if (const auto* call = dyn_cast_or_null<CallExpr>(inner);
                                   call && is_std_exchange_call(call) &&
                                   !existing.call_to_owner_var.count(call) &&
                                   !existing.call_to_temp_bte.count(call)) {
                            call_out.push_back({call, bte});
                        }
                    }
                    for (const Stmt* ch : st->children()) {
                        if (ch) walk(ch);
                    }
                }
            };
            DefaultExprTempCollector collector{var_init_ctors, owner_maps, elided_ctors,
                                               nested_temps, nested_call_temps};
            collector.walk(sub);

            const bool has_die_owner =
                (die_owner && die_owner->var) || (die_temp && die_temp->bte != nullptr);
            if (nested_temps.empty() && nested_call_temps.empty() && !has_die_owner) {
                eval_mutex_stmt(sub, state, expr_guards, expr_mutex_ptrs, var_init_ctors,
                                owner_maps, cfg_temp_dtors, mutated_ptrs, diagnose, cfg_stmts,
                                false, next_loc, next_range, default_depth + 1);
            } else {
                auto merged_var_init_ctors = var_init_ctors;
                GuardExprOwnerMaps merged_maps = owner_maps;
                if (has_die_owner) {
                    const GuardSubobjectPath die_path =
                        die_owner ? die_owner->path
                                  : (die_temp ? die_temp->path : GuardSubobjectPath{});
                    collect_owned_guard_ctors_impl(
                        sub, die_owner ? die_owner->var : nullptr, die_path,
                        die_temp ? die_temp->bte : nullptr, cfg_temp_dtors, mutated_ptrs,
                        merged_var_init_ctors, merged_maps, /*record_die=*/false, /*depth=*/0);
                }
                for (const auto& [ctor, bte] : nested_temps) {
                    if (!merged_maps.ctor_to_owner_var.count(ctor) &&
                        !merged_maps.ctor_to_temp_bte.count(ctor)) {
                        merged_maps.ctor_to_temp_bte[ctor] =
                            TempGuardTarget{bte, GuardSubobjectPath{}};
                    }
                }
                for (const auto& [call, bte] : nested_call_temps) {
                    if (!merged_maps.call_to_owner_var.count(call) &&
                        !merged_maps.call_to_temp_bte.count(call)) {
                        merged_maps.call_to_temp_bte[call] =
                            TempGuardTarget{bte, GuardSubobjectPath{}};
                    }
                }
                eval_mutex_stmt(sub, state, expr_guards, expr_mutex_ptrs, merged_var_init_ctors,
                                merged_maps, cfg_temp_dtors, mutated_ptrs, diagnose, cfg_stmts,
                                false, next_loc, next_range, default_depth + 1);
                for (auto it = nested_call_temps.rbegin(); it != nested_call_temps.rend(); ++it) {
                    eval_mutex_temp_dtor(it->second, state, expr_guards);
                }
                for (auto it = nested_temps.rbegin(); it != nested_temps.rend(); ++it) {
                    eval_mutex_temp_dtor(it->second, state, expr_guards);
                }
            }
        };

        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
            const FieldDecl* fd = die->getField();
            const bool elide_top = fd && !fd->getType()->isReferenceType();
            const OwnedGuardTarget* die_owner = nullptr;
            const TempGuardTarget* die_temp = nullptr;
            if (auto it = owner_maps.die_to_owner_var.find(die);
                it != owner_maps.die_to_owner_var.end()) {
                die_owner = &it->second;
            } else if (auto it2 = owner_maps.die_to_temp_bte.find(die);
                       it2 != owner_maps.die_to_temp_bte.end()) {
                die_temp = &it2->second;
            }
            SourceLocation next_loc = override_loc;
            SourceRange next_range = override_range;
            if ((die_owner || die_temp) && !next_loc.isValid() &&
                die->getUsedLocation().isValid()) {
                next_loc = die->getUsedLocation();
                next_range = SourceRange(next_loc, next_loc);
            }
            eval_default_subexpr(die->getExpr(), elide_top, next_loc, next_range, die_owner,
                                 die_temp);
            return;
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            SourceLocation next_loc = override_loc;
            SourceRange next_range = override_range;
            if (!next_loc.isValid() && dae->getUsedLocation().isValid()) {
                next_loc = dae->getUsedLocation();
                next_range = SourceRange(next_loc, next_loc);
            }
            eval_default_subexpr(dae->getExpr(), /*elide_top_guard=*/false, next_loc, next_range);
            return;
        }
        if (const auto* le = dyn_cast<LambdaExpr>(s)) {
            for (const Expr* init : le->capture_inits()) {
                if (init) eval_child(init);
            }
            for (const LambdaCapture& cap : le->captures()) {
                if (cap.capturesThis()) {
                    state.escaped_this = true;
                    continue;
                }
                if (cap.capturesVariable()) {
                    if (const auto* vd = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                        const bool by_ref =
                            cap.getCaptureKind() == LCK_ByRef ||
                            (vd->isInitCapture() && vd->getType()->isReferenceType() &&
                             !vd->getType().getNonReferenceType().isConstQualified());
                        if (by_ref) {
                            if (const VarDecl* ptr_vd = resolve_local_mutex_ptr_var_decl(vd)) {
                                state.escaped_ptrs.insert(ptr_vd);
                            }
                            const BoolGuardTarget target = resolve_bool_guard_target_decl(vd);
                            if (target.is_valid()) {
                                escape_bool_guard_target(target, state, /*erase_now=*/false);
                            }
                        }
                    }
                }
            }
            return;
        }
        if (isa<UnaryExprOrTypeTraitExpr>(s) || isa<CXXNoexceptExpr>(s) ||
            isa<RequiresExpr>(s)) {
            return;
        }
        if (const auto* te = dyn_cast<CXXTypeidExpr>(s)) {
            if (!te->isPotentiallyEvaluated() || te->isTypeOperand()) return;
            eval_child(te->getExprOperand());
            return;
        }

        // Handle DeclStmt for `bool ok = m.try_lock();`, mutex pointers/refs, and RAII guards.
        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
            for (const Decl* d : ds->decls()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) continue;
                const VarDecl* canon = vd->getCanonicalDecl();
                state.escaped_ptrs.erase(canon);
                state.escaped_bool_guards.erase(canon);
                const Expr* init = vd->getInit();
                if (!init) {
                    state.bool_guards.erase(canon);
                    state.ptr_aliases.erase(canon);
                    continue;
                }
                eval_child(init);
                if (vd->getType()->isPointerType() &&
                    !vd->getType()->getPointeeType().isConstQualified() &&
                    isa_and_nonnull<CXXThisExpr>(strip_wrappers(init))) {
                    state.escaped_this = true;
                }
                const BoolGuardTarget alias_target = resolve_bool_guard_target_decl(vd);
                const bool is_ref_alias_to_other =
                    vd->getType()->isReferenceType() &&
                    ((alias_target.var && alias_target.var != canon) ||
                     alias_target.field != nullptr);
                if (!is_ref_alias_to_other) {
                    TryLockGuard guard;
                    if (extract_try_lock_guard(
                            init, state, expr_guards, guard,
                            !vd->getType().getNonReferenceType()->isBooleanType())) {
                        state.bool_guards[canon] = std::move(guard);
                    } else {
                        state.bool_guards.erase(canon);
                    }
                    if (vd->getType()->isLValueReferenceType() &&
                        !vd->getType().getNonReferenceType().isConstQualified()) {
                        escape_bool_guard_expr(init, state, /*erase_now=*/false);
                    }
                }
                bool is_rec_var = false;
                const bool is_mutex_ptr_var =
                    vd->hasLocalStorage() && vd->getType()->isPointerType() &&
                    is_std_mutex_ptr_type(vd->getType(), is_rec_var);
                const bool is_mutex_ref_var =
                    vd->hasLocalStorage() && vd->getType()->isReferenceType() &&
                    is_std_mutex_type(vd->getType(), is_rec_var);
                const bool is_ptr_ref_var =
                    vd->hasLocalStorage() && vd->getType()->isReferenceType() &&
                    is_std_mutex_ptr_type(vd->getType(), is_rec_var);
                const bool is_temp_mutex_ptr_ref_var =
                    is_ptr_ref_var &&
                    (vd->getType().getNonReferenceType().isConstQualified() ||
                     vd->getType()->isRValueReferenceType()) &&
                    resolve_local_mutex_ptr_var_decl(vd) == canon;
                if (is_ptr_ref_var && vd->getType()->isLValueReferenceType() &&
                    !vd->getType().getNonReferenceType().isConstQualified() &&
                    resolve_local_mutex_ptr_var_decl(vd) == canon) {
                    if (const auto* co =
                            dyn_cast_or_null<ConditionalOperator>(strip_wrappers(init))) {
                        if (const VarDecl* tv = resolve_local_mutex_ptr_var(co->getTrueExpr())) {
                            state.escaped_ptrs.insert(tv);
                        }
                        if (const VarDecl* fv = resolve_local_mutex_ptr_var(co->getFalseExpr())) {
                            state.escaped_ptrs.insert(fv);
                        }
                    }
                }
                AdoptedMutex ptr_target;
                if ((is_mutex_ptr_var || is_mutex_ref_var || is_temp_mutex_ptr_ref_var) &&
                    extract_mutex_ptr(context, init, state, expr_mutex_ptrs, &mutated_ptrs,
                                      ptr_target)) {
                    state.ptr_aliases[canon] = std::move(ptr_target);
                } else {
                    state.ptr_aliases.erase(canon);
                }

                // Track RAII lock guards (acquiring, adopting, deferred, try-lock, or moved).
                if (is_local_auto_guard(vd)) {
                    if (const CXXConstructExpr* ctor = unwrap_lock_guard_init_ctor(init)) {
                        llvm::SmallVector<ClassifiedGuardTarget, 2> targets;
                        const GuardCtorKind kind = classify_lock_guard_ctor(
                            context, ctor, state, expr_mutex_ptrs, &mutated_ptrs, targets);
                        if (kind == GuardCtorKind::Adopt) {
                            state.adopted_guards[canon] =
                                make_adopted_guard(targets, AdoptedGuard::Owns);
                        } else if (kind == GuardCtorKind::Defer) {
                            state.adopted_guards[canon] = make_deferred_guard(state, targets);
                        } else if (kind == GuardCtorKind::TryToLock) {
                            apply_try_to_lock_guard_ctor(state, expr_guards, canon, targets);
                        } else if (kind == GuardCtorKind::Acquire) {
                            state.adopted_guards[canon] = apply_acquire_guard_targets(
                                state, expr_guards, targets, ctor->getBeginLoc(),
                                ctor->getSourceRange(), diagnose, override_loc, override_range);
                        } else if (const CXXConstructorDecl* cd = ctor->getConstructor();
                                   cd && cd->isMoveConstructor() &&
                                   is_unique_or_shared_lock_record(cd->getParent()) &&
                                   ctor->getNumArgs() == 1) {
                            if (const VarDecl* src =
                                    extract_moved_guard_var(ctor->getArg(0), &mutated_ptrs)) {
                                invalidate_temp_moved_from(state, src);
                                if (auto it = state.adopted_guards.find(src);
                                    it != state.adopted_guards.end()) {
                                    AdoptedGuard moved = std::move(it->second);
                                    state.adopted_guards.erase(it);
                                    state.adopted_guards[canon] = std::move(moved);
                                    remap_guard_var_in_try_guards(state, expr_guards, src, canon);
                                }
                            } else if (const MemberGuardRef mref = extract_member_guard(
                                           context, ctor->getArg(0), &mutated_ptrs,
                                           /*unwrap_move=*/true);
                                       mref.is_exact()) {
                                if (auto it = state.adopted_guards.find(mref.owner_var);
                                    it != state.adopted_guards.end()) {
                                    AdoptedGuard moved =
                                        extract_targets_for_path(it->second, mref.path);
                                    if (it->second.targets.empty()) {
                                        state.adopted_guards.erase(it);
                                    }
                                    if (!moved.targets.empty()) {
                                        state.adopted_guards[canon] = std::move(moved);
                                        remap_guard_slot_in_try_guards(
                                            state, expr_guards, mref.owner_var, mref.path, canon,
                                            GuardSubobjectPath{});
                                    } else {
                                        detach_guard_slot_from_try_guards(
                                            state, expr_guards, mref.owner_var, mref.path);
                                    }
                                }
                            } else if (const CXXBindTemporaryExpr* rhs_bte =
                                           extract_temp_guard_bte(ctor->getArg(0),
                                                                  /*unwrap_move=*/true)) {
                                if (auto it = state.temp_guards.find(rhs_bte);
                                    it != state.temp_guards.end()) {
                                    commit_temp_acquired_locks(state, expr_guards,
                                                               it->second.acquired_guard);
                                    auto store = [&](AdoptedGuard& g) {
                                        if (g.targets.empty()) return;
                                        for (auto& [k, t] : g.targets) {
                                            t.has_branch_vals = false;
                                            t.owner_path.clear();
                                        }
                                        merge_adopted_guard_into(state.adopted_guards[canon], g);
                                    };
                                    store(it->second.acquired_guard);
                                    store(it->second.adopted_guard);
                                    state.temp_guards.erase(it);
                                }
                            }
                        }
                    } else if (is_local_auto_owner(context, vd)) {
                        if (const auto* aile =
                                dyn_cast_or_null<ArrayInitLoopExpr>(strip_wrappers(init))) {
                            const Expr* src_expr =
                                aile->getCommonExpr() ? aile->getCommonExpr()->getSourceExpr()
                                                      : nullptr;
                            if (const VarDecl* src =
                                    extract_moved_guard_var(src_expr, &mutated_ptrs);
                                src && src != canon) {
                                invalidate_temp_moved_from(state, src);
                                if (auto it = state.adopted_guards.find(src);
                                    it != state.adopted_guards.end()) {
                                    AdoptedGuard moved = std::move(it->second);
                                    state.adopted_guards.erase(it);
                                    for (auto& [k, t] : moved.targets) t.has_branch_vals = false;
                                    state.adopted_guards[canon] = std::move(moved);
                                }
                                detach_guard_var_from_try_guards(state, expr_guards, src);
                            } else if (const MemberGuardRef mref = extract_member_guard(
                                           context, src_expr, &mutated_ptrs,
                                           /*unwrap_move=*/true);
                                       mref.is_exact()) {
                                if (auto it = state.adopted_guards.find(mref.owner_var);
                                    it != state.adopted_guards.end()) {
                                    AdoptedGuard moved =
                                        extract_targets_for_path(it->second, mref.path);
                                    if (it->second.targets.empty()) {
                                        state.adopted_guards.erase(it);
                                    }
                                    if (!moved.targets.empty()) {
                                        state.adopted_guards[canon] = std::move(moved);
                                    }
                                }
                                detach_guard_slot_from_try_guards(state, expr_guards,
                                                                  mref.owner_var, mref.path);
                            }
                        }
                    }
                }
            }
            return;
        }

        // Handle assignment `ok = m.try_lock();` or `p = &m;` or `p = g.release();` or `ok = ...;`
        if (const auto* bo = dyn_cast<BinaryOperator>(s);
            bo && bo->getOpcode() == BO_Assign) {
            eval_child(bo->getRHS());
            eval_child(bo->getLHS());
            const Expr* lhs_stripped = strip_wrappers(bo->getLHS());
            const BoolGuardTarget lhs_target = resolve_bool_guard_target(bo->getLHS());
            if (lhs_target.var) {
                if (lhs_target.var->getType()->isReferenceType()) {
                    invalidate_escaped_bool_guards(state);
                }
                TryLockGuard guard;
                if (extract_try_lock_guard(
                        bo->getRHS(), state, expr_guards, guard,
                        !lhs_target.var->getType().getNonReferenceType()->isBooleanType())) {
                    state.bool_guards[lhs_target.var] = std::move(guard);
                } else {
                    state.bool_guards.erase(lhs_target.var);
                }
            } else if (lhs_target.field) {
                TryLockGuard guard;
                if (extract_try_lock_guard(
                        bo->getRHS(), state, expr_guards, guard,
                        !lhs_target.field->getType().getNonReferenceType()->isBooleanType())) {
                    state.field_bool_guards[lhs_target.field] = std::move(guard);
                } else {
                    state.field_bool_guards.erase(lhs_target.field);
                }
            } else if (bo->getLHS()->getType().getNonReferenceType()->isIntegerType()) {
                invalidate_escaped_bool_guards(state);
                escape_bool_guard_expr(bo->getLHS(), state, /*erase_now=*/true);
            }
            if (const VarDecl* ptr_vd = resolve_local_mutex_ptr_var(bo->getLHS())) {
                if (is_trackable_local_mutex_ptr(ptr_vd)) {
                    AdoptedMutex ptr_target;
                    if (extract_mutex_ptr(context, bo->getRHS(), state, expr_mutex_ptrs,
                                          &mutated_ptrs, ptr_target)) {
                        state.ptr_aliases[ptr_vd] = std::move(ptr_target);
                    } else {
                        state.ptr_aliases.erase(ptr_vd);
                    }
                }
            } else {
                bool is_rec = false;
                if (is_std_mutex_ptr_type(bo->getLHS()->getType(), is_rec)) {
                    invalidate_escaped_ptrs(state);
                    if (const auto* co = dyn_cast_or_null<ConditionalOperator>(lhs_stripped)) {
                        if (const VarDecl* tv = resolve_local_mutex_ptr_var(co->getTrueExpr())) {
                            state.ptr_aliases.erase(tv);
                        }
                        if (const VarDecl* fv = resolve_local_mutex_ptr_var(co->getFalseExpr())) {
                            state.ptr_aliases.erase(fv);
                        }
                    }
                }
            }
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(s); bo && bo->isCompoundAssignmentOp()) {
            eval_child(bo->getRHS());
            eval_child(bo->getLHS());
            const BoolGuardTarget lhs_target = resolve_bool_guard_target(bo->getLHS());
            if (lhs_target.var) {
                state.bool_guards.erase(lhs_target.var);
                if (lhs_target.var->getType()->isReferenceType()) {
                    invalidate_escaped_bool_guards(state);
                }
            } else if (lhs_target.field) {
                state.field_bool_guards.erase(lhs_target.field);
            } else if (bo->getLHS()->getType().getNonReferenceType()->isIntegerType()) {
                invalidate_escaped_bool_guards(state);
                escape_bool_guard_expr(bo->getLHS(), state, /*erase_now=*/true);
            }
            if (const VarDecl* ptr_vd = resolve_local_mutex_ptr_var(bo->getLHS())) {
                state.ptr_aliases.erase(ptr_vd);
            } else {
                bool is_rec = false;
                if (is_std_mutex_ptr_type(bo->getLHS()->getType(), is_rec)) {
                    invalidate_escaped_ptrs(state);
                }
            }
            return;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(s)) {
            eval_child(uo->getSubExpr());
            if (uo->isIncrementDecrementOp()) {
                const BoolGuardTarget sub_target = resolve_bool_guard_target(uo->getSubExpr());
                if (sub_target.var) {
                    state.bool_guards.erase(sub_target.var);
                    if (sub_target.var->getType()->isReferenceType()) {
                        invalidate_escaped_bool_guards(state);
                    }
                } else if (sub_target.field) {
                    state.field_bool_guards.erase(sub_target.field);
                } else if (uo->getSubExpr()->getType().getNonReferenceType()->isIntegerType()) {
                    invalidate_escaped_bool_guards(state);
                    escape_bool_guard_expr(uo->getSubExpr(), state, /*erase_now=*/true);
                }
                if (const VarDecl* ptr_vd = resolve_local_mutex_ptr_var(uo->getSubExpr())) {
                    state.ptr_aliases.erase(ptr_vd);
                } else {
                    bool is_rec = false;
                    if (is_std_mutex_ptr_type(uo->getSubExpr()->getType(), is_rec)) {
                        invalidate_escaped_ptrs(state);
                    }
                }
            } else if (uo->getOpcode() == UO_AddrOf) {
                if (const VarDecl* ptr_vd = resolve_local_mutex_ptr_var(uo->getSubExpr())) {
                    state.ptr_aliases.erase(ptr_vd);
                    state.escaped_ptrs.insert(ptr_vd);
                }
                escape_bool_guard_expr(uo->getSubExpr(), state, /*erase_now=*/false);
            }
            return;
        }

        // Handle move-assignment of std::unique_lock / std::shared_lock (`ul2 = std::move(ul1);`,
        // `ul2.operator=(std::move(ul1));`, `std::invoke(&unique_lock::operator=, ul2, ...)`,
        // or temporary) and move-assignment of guard-owning local aggregates (`h2 = std::move(h1);`).
        if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&context, s);
            assign.call) {
            auto eval_assign_children = [&]() {
                if (assign.is_invoke) {
                    eval_child(assign.call->getCallee());
                    for (const Expr* a : assign.call->arguments()) {
                        eval_child(a);
                    }
                } else if (const auto* mce = dyn_cast<CXXMemberCallExpr>(assign.call)) {
                    eval_child(assign.lhs);
                    if (!mce->getMethodDecl()) {
                        if (const auto* bo =
                                dyn_cast_or_null<BinaryOperator>(strip_wrappers(mce->getCallee()));
                            bo && (bo->getOpcode() == BO_PtrMemD ||
                                   bo->getOpcode() == BO_PtrMemI)) {
                            eval_child(bo->getRHS());
                        }
                    }
                    eval_child(assign.rhs);
                } else {
                    eval_child(assign.rhs);
                    eval_child(assign.lhs);
                }
            };
            const CXXRecordDecl* lhs_rd = assign.lhs_record;
            if (is_unique_or_shared_lock_record(lhs_rd)) {
                eval_assign_children();
                const VarDecl* lhs = extract_guard_var(assign.lhs, &mutated_ptrs, 0, &context);
                const MemberGuardRef lhs_mref =
                    lhs ? MemberGuardRef{}
                        : extract_member_guard(context, assign.lhs, &mutated_ptrs);
                const VarDecl* src = extract_moved_guard_var(assign.rhs, &mutated_ptrs, &context);
                const MemberGuardRef src_mref =
                    src ? MemberGuardRef{}
                        : extract_member_guard(context, assign.rhs, &mutated_ptrs,
                                               /*unwrap_move=*/true);
                if (lhs && src && src == lhs) return;
                if (lhs_mref.is_exact() && src_mref.is_exact() &&
                    lhs_mref.owner_var == src_mref.owner_var &&
                    lhs_mref.path == src_mref.path) {
                    return;
                }
                invalidate_temp_moved_from(state, lhs);
                invalidate_temp_moved_from(state, src);
                if (lhs && is_local_auto_guard(lhs)) {
                    if (auto it = state.adopted_guards.find(lhs);
                        it != state.adopted_guards.end()) {
                        apply_guard_unlock(state, expr_guards, it->second);
                        state.adopted_guards.erase(it);
                    }
                    detach_guard_var_from_try_guards(state, expr_guards, lhs);
                    if (src) {
                        if (auto it = state.adopted_guards.find(src);
                            it != state.adopted_guards.end()) {
                            AdoptedGuard moved = std::move(it->second);
                            state.adopted_guards.erase(it);
                            state.adopted_guards[lhs] = std::move(moved);
                            remap_guard_var_in_try_guards(state, expr_guards, src, lhs);
                        }
                    } else if (src_mref.is_exact()) {
                        if (auto it = state.adopted_guards.find(src_mref.owner_var);
                            it != state.adopted_guards.end()) {
                            AdoptedGuard moved =
                                extract_targets_for_path(it->second, src_mref.path);
                            if (it->second.targets.empty()) {
                                state.adopted_guards.erase(it);
                            }
                            if (!moved.targets.empty()) {
                                state.adopted_guards[lhs] = std::move(moved);
                                remap_guard_slot_in_try_guards(state, expr_guards,
                                                               src_mref.owner_var, src_mref.path,
                                                               lhs, GuardSubobjectPath{});
                            } else {
                                detach_guard_slot_from_try_guards(
                                    state, expr_guards, src_mref.owner_var, src_mref.path);
                            }
                        }
                    } else if (const CXXConstructExpr* rhs_ctor =
                                   unwrap_lock_guard_init_ctor(assign.rhs)) {
                        llvm::SmallVector<ClassifiedGuardTarget, 2> targets;
                        const GuardCtorKind kind = classify_lock_guard_ctor(
                            context, rhs_ctor, state, expr_mutex_ptrs, &mutated_ptrs, targets);
                        if (kind == GuardCtorKind::Adopt) {
                            state.adopted_guards[lhs] =
                                make_adopted_guard(targets, AdoptedGuard::Owns);
                        } else if (kind == GuardCtorKind::Defer) {
                            state.adopted_guards[lhs] = make_deferred_guard(state, targets);
                        } else if (kind == GuardCtorKind::TryToLock) {
                            apply_try_to_lock_guard_ctor(state, expr_guards, lhs, targets);
                        } else if (kind == GuardCtorKind::Acquire) {
                            state.adopted_guards[lhs] = apply_acquire_guard_targets(
                                state, expr_guards, targets, rhs_ctor->getBeginLoc(),
                                rhs_ctor->getSourceRange(), diagnose, override_loc, override_range);
                        }
                    } else if (const CXXBindTemporaryExpr* rhs_bte =
                                   extract_temp_guard_bte(assign.rhs, /*unwrap_move=*/true)) {
                        if (auto it = state.temp_guards.find(rhs_bte);
                            it != state.temp_guards.end()) {
                            commit_temp_acquired_locks(state, expr_guards,
                                                       it->second.acquired_guard);
                            auto store = [&](AdoptedGuard& g) {
                                if (g.targets.empty()) return;
                                for (auto& [k, t] : g.targets) {
                                    t.has_branch_vals = false;
                                    t.owner_path.clear();
                                }
                                merge_adopted_guard_into(state.adopted_guards[lhs], g);
                            };
                            store(it->second.acquired_guard);
                            store(it->second.adopted_guard);
                            state.temp_guards.erase(it);
                        }
                    }
                } else if (lhs_mref.owner_var && is_local_auto_owner(context, lhs_mref.owner_var)) {
                    const GuardSubobjectPath dst_path =
                        lhs_mref.is_exact() ? lhs_mref.path : GuardSubobjectPath{};
                    if (lhs_mref.is_exact()) {
                        if (auto it = state.adopted_guards.find(lhs_mref.owner_var);
                            it != state.adopted_guards.end()) {
                            AdoptedGuard prev_slot =
                                extract_targets_for_path(it->second, lhs_mref.path);
                            if (it->second.targets.empty()) {
                                state.adopted_guards.erase(it);
                            }
                            if (!prev_slot.targets.empty()) {
                                apply_guard_unlock(state, expr_guards, prev_slot);
                            }
                        }
                        detach_guard_slot_from_try_guards(state, expr_guards, lhs_mref.owner_var,
                                                          lhs_mref.path);
                    }
                    if (src) {
                        if (auto it = state.adopted_guards.find(src);
                            it != state.adopted_guards.end()) {
                            AdoptedGuard moved = std::move(it->second);
                            state.adopted_guards.erase(it);
                            for (auto& [k, t] : moved.targets) {
                                t.owner_path = dst_path;
                                t.has_branch_vals = false;
                            }
                            merge_adopted_guard_into(state.adopted_guards[lhs_mref.owner_var],
                                                     moved);
                            if (lhs_mref.is_exact()) {
                                remap_guard_slot_in_try_guards(state, expr_guards, src,
                                                               GuardSubobjectPath{},
                                                               lhs_mref.owner_var, lhs_mref.path);
                            } else {
                                detach_guard_var_from_try_guards(state, expr_guards, src);
                            }
                        }
                    } else if (src_mref.is_exact()) {
                        if (auto it = state.adopted_guards.find(src_mref.owner_var);
                            it != state.adopted_guards.end()) {
                            AdoptedGuard moved =
                                extract_targets_for_path(it->second, src_mref.path);
                            if (it->second.targets.empty()) {
                                state.adopted_guards.erase(it);
                            }
                            for (auto& [k, t] : moved.targets) {
                                t.owner_path = dst_path;
                                t.has_branch_vals = false;
                            }
                            if (!moved.targets.empty()) {
                                merge_adopted_guard_into(state.adopted_guards[lhs_mref.owner_var],
                                                         moved);
                                if (lhs_mref.is_exact()) {
                                    remap_guard_slot_in_try_guards(
                                        state, expr_guards, src_mref.owner_var, src_mref.path,
                                        lhs_mref.owner_var, lhs_mref.path);
                                } else {
                                    detach_guard_slot_from_try_guards(
                                        state, expr_guards, src_mref.owner_var, src_mref.path);
                                }
                            } else {
                                detach_guard_slot_from_try_guards(
                                    state, expr_guards, src_mref.owner_var, src_mref.path);
                            }
                        }
                    } else if (const CXXConstructExpr* rhs_ctor =
                                   unwrap_lock_guard_init_ctor(assign.rhs)) {
                        llvm::SmallVector<ClassifiedGuardTarget, 2> targets;
                        const GuardCtorKind kind = classify_lock_guard_ctor(
                            context, rhs_ctor, state, expr_mutex_ptrs, &mutated_ptrs, targets);
                        if (kind == GuardCtorKind::Adopt) {
                            AdoptedGuard g = make_adopted_guard(targets, AdoptedGuard::Owns);
                            for (auto& [k, t] : g.targets) t.owner_path = dst_path;
                            merge_adopted_guard_into(state.adopted_guards[lhs_mref.owner_var], g);
                        } else if (kind == GuardCtorKind::Defer) {
                            if (!dst_path.empty()) {
                                AdoptedGuard g = make_deferred_guard(state, targets);
                                for (auto& [k, t] : g.targets) t.owner_path = dst_path;
                                merge_adopted_guard_into(state.adopted_guards[lhs_mref.owner_var],
                                                         g);
                            }
                        } else if (kind == GuardCtorKind::TryToLock) {
                            apply_try_to_lock_guard_ctor(state, expr_guards, lhs_mref.owner_var,
                                                         targets, dst_path,
                                                         /*merge_into_owner=*/true);
                        } else if (kind == GuardCtorKind::Acquire) {
                            AdoptedGuard g = apply_acquire_guard_targets(
                                state, expr_guards, targets, rhs_ctor->getBeginLoc(),
                                rhs_ctor->getSourceRange(), diagnose, override_loc, override_range);
                            for (auto& [k, t] : g.targets) t.owner_path = dst_path;
                            merge_adopted_guard_into(state.adopted_guards[lhs_mref.owner_var], g);
                        }
                    } else if (const CXXBindTemporaryExpr* rhs_bte =
                                   extract_temp_guard_bte(assign.rhs, /*unwrap_move=*/true)) {
                        if (auto it = state.temp_guards.find(rhs_bte);
                            it != state.temp_guards.end()) {
                            commit_temp_acquired_locks(state, expr_guards,
                                                       it->second.acquired_guard);
                            auto store = [&](AdoptedGuard& g) {
                                if (g.targets.empty()) return;
                                for (auto& [k, t] : g.targets) {
                                    t.has_branch_vals = false;
                                    t.owner_path = dst_path;
                                }
                                merge_adopted_guard_into(
                                    state.adopted_guards[lhs_mref.owner_var], g);
                            };
                            store(it->second.acquired_guard);
                            store(it->second.adopted_guard);
                            state.temp_guards.erase(it);
                        }
                    }
                } else if (src) {
                    if (auto it = state.adopted_guards.find(src);
                        it != state.adopted_guards.end()) {
                        apply_guard_unlock(state, expr_guards, it->second);
                        state.adopted_guards.erase(it);
                    }
                    detach_guard_var_from_try_guards(state, expr_guards, src);
                } else if (src_mref.is_exact()) {
                    if (auto it = state.adopted_guards.find(src_mref.owner_var);
                        it != state.adopted_guards.end()) {
                        AdoptedGuard moved =
                            extract_targets_for_path(it->second, src_mref.path);
                        if (it->second.targets.empty()) {
                            state.adopted_guards.erase(it);
                        }
                        if (!moved.targets.empty()) {
                            apply_guard_unlock(state, expr_guards, moved);
                        }
                    }
                    detach_guard_slot_from_try_guards(state, expr_guards, src_mref.owner_var,
                                                      src_mref.path);
                } else if (const CXXBindTemporaryExpr* rhs_bte =
                               extract_temp_guard_bte(assign.rhs, /*unwrap_move=*/true)) {
                    if (auto it = state.temp_guards.find(rhs_bte);
                        it != state.temp_guards.end()) {
                        if (!it->second.adopted_guard.targets.empty()) {
                            apply_guard_unlock(state, expr_guards, it->second.adopted_guard);
                        }
                        state.temp_guards.erase(it);
                    }
                }
                return;
            }
            if (assign.method && is_std_callable_wrapper_record(lhs_rd) &&
                !assign.method->isMoveAssignmentOperator() && assign.rhs &&
                assign.rhs->getType()->isNullPtrType()) {
                eval_assign_children();
                const VarDecl* lhs = extract_guard_var(assign.lhs, &mutated_ptrs, 0, &context);
                const MemberGuardRef lhs_mref =
                    lhs ? MemberGuardRef{}
                        : extract_member_guard(context, assign.lhs, &mutated_ptrs);
                invalidate_temp_moved_from(state, lhs);
                if (lhs) {
                    if (auto it = state.adopted_guards.find(lhs);
                        it != state.adopted_guards.end()) {
                        apply_guard_unlock(state, expr_guards, it->second);
                        state.adopted_guards.erase(it);
                    }
                    detach_guard_var_from_try_guards(state, expr_guards, lhs);
                } else if (lhs_mref.is_exact()) {
                    if (auto it = state.adopted_guards.find(lhs_mref.owner_var);
                        it != state.adopted_guards.end()) {
                        AdoptedGuard prev_slot =
                            extract_targets_for_path(it->second, lhs_mref.path);
                        if (it->second.targets.empty()) {
                            state.adopted_guards.erase(it);
                        }
                        if (!prev_slot.targets.empty()) {
                            apply_guard_unlock(state, expr_guards, prev_slot);
                        }
                    }
                    detach_guard_slot_from_try_guards(state, expr_guards, lhs_mref.owner_var,
                                                      lhs_mref.path);
                }
                invalidate_call_mutated_ptrs(assign.call, state);
                return;
            }
            const bool is_callable_wrapper_rref_assign =
                assign.method && is_std_callable_wrapper_record(lhs_rd) &&
                !assign.method->isMoveAssignmentOperator() &&
                assign.method->getNumParams() == 1 &&
                assign.method->getParamDecl(0)->getType()->isRValueReferenceType() &&
                !assign.method->getParamDecl(0)->getType().getNonReferenceType().isConstQualified();
            if (assign.method &&
                (assign.method->isMoveAssignmentOperator() || is_callable_wrapper_rref_assign)) {
                eval_assign_children();
                const VarDecl* lhs = extract_guard_var(assign.lhs, &mutated_ptrs, 0, &context);
                const MemberGuardRef lhs_mref =
                    lhs ? MemberGuardRef{}
                        : extract_member_guard(context, assign.lhs, &mutated_ptrs);
                const VarDecl* src = extract_moved_guard_var(assign.rhs, &mutated_ptrs, &context);
                const MemberGuardRef src_mref =
                    src ? MemberGuardRef{}
                        : extract_member_guard(context, assign.rhs, &mutated_ptrs,
                                               /*unwrap_move=*/true);
                const CXXBindTemporaryExpr* rhs_bte =
                    (src || src_mref.owner_var)
                        ? nullptr
                        : extract_temp_guard_bte(assign.rhs, /*unwrap_move=*/true);
                if ((lhs && src && lhs == src) ||
                    (lhs_mref.is_exact() && src_mref.is_exact() &&
                     lhs_mref.owner_var == src_mref.owner_var &&
                     lhs_mref.path == src_mref.path)) {
                    invalidate_call_mutated_ptrs(assign.call, state);
                    return;
                }
                invalidate_temp_moved_from(state, lhs);
                invalidate_temp_moved_from(state, src);
                const VarDecl* dst_owner =
                    (lhs && is_local_auto_owner(context, lhs))
                        ? lhs
                        : ((lhs_mref.owner_var && is_local_auto_owner(context, lhs_mref.owner_var))
                               ? lhs_mref.owner_var
                               : nullptr);
                if (dst_owner) {
                    const bool dst_is_whole = (lhs != nullptr);
                    const bool dst_is_exact_slot = (!dst_is_whole && lhs_mref.is_exact());
                    if (dst_is_whole) {
                        if (auto it = state.adopted_guards.find(dst_owner);
                            it != state.adopted_guards.end()) {
                            apply_guard_unlock(state, expr_guards, it->second);
                            state.adopted_guards.erase(it);
                        }
                        detach_guard_var_from_try_guards(state, expr_guards, dst_owner);
                    } else if (dst_is_exact_slot) {
                        if (auto it = state.adopted_guards.find(dst_owner);
                            it != state.adopted_guards.end()) {
                            AdoptedGuard prev_slot =
                                extract_targets_for_path(it->second, lhs_mref.path);
                            if (it->second.targets.empty()) {
                                state.adopted_guards.erase(it);
                            }
                            if (!prev_slot.targets.empty()) {
                                apply_guard_unlock(state, expr_guards, prev_slot);
                            }
                        }
                        detach_guard_slot_from_try_guards(state, expr_guards, dst_owner,
                                                          lhs_mref.path);
                    }
                    auto store_into_dst = [&](AdoptedGuard& moved) {
                        if (moved.targets.empty()) return;
                        for (auto& [k, t] : moved.targets) {
                            t.has_branch_vals = false;
                            if (dst_is_exact_slot) {
                                t.owner_path = t.owner_path.prepend(lhs_mref.path);
                            } else if (!dst_is_whole) {
                                t.owner_path.clear();
                            }
                        }
                        merge_adopted_guard_into(state.adopted_guards[dst_owner], moved);
                    };
                    if (src) {
                        if (auto it = state.adopted_guards.find(src);
                            it != state.adopted_guards.end()) {
                            AdoptedGuard moved = std::move(it->second);
                            state.adopted_guards.erase(it);
                            store_into_dst(moved);
                        }
                        if (dst_is_whole) {
                            remap_guard_var_in_try_guards(state, expr_guards, src, dst_owner);
                        } else if (dst_is_exact_slot) {
                            remap_guard_slot_in_try_guards(state, expr_guards, src,
                                                           GuardSubobjectPath{}, dst_owner,
                                                           lhs_mref.path);
                        } else {
                            detach_guard_var_from_try_guards(state, expr_guards, src);
                        }
                    } else if (src_mref.is_exact()) {
                        if (auto it = state.adopted_guards.find(src_mref.owner_var);
                            it != state.adopted_guards.end()) {
                            AdoptedGuard moved =
                                extract_targets_for_path(it->second, src_mref.path);
                            if (it->second.targets.empty()) {
                                state.adopted_guards.erase(it);
                            }
                            store_into_dst(moved);
                        }
                        if (dst_is_whole) {
                            remap_guard_slot_in_try_guards(state, expr_guards, src_mref.owner_var,
                                                           src_mref.path, dst_owner,
                                                           GuardSubobjectPath{});
                        } else if (dst_is_exact_slot) {
                            remap_guard_slot_in_try_guards(state, expr_guards, src_mref.owner_var,
                                                           src_mref.path, dst_owner,
                                                           lhs_mref.path);
                        } else {
                            detach_guard_slot_from_try_guards(
                                state, expr_guards, src_mref.owner_var, src_mref.path);
                        }
                    } else if (rhs_bte) {
                        if (auto it = state.temp_guards.find(rhs_bte);
                            it != state.temp_guards.end()) {
                            commit_temp_acquired_locks(state, expr_guards,
                                                       it->second.acquired_guard);
                            store_into_dst(it->second.acquired_guard);
                            store_into_dst(it->second.adopted_guard);
                            state.temp_guards.erase(it);
                        }
                    }
                } else if (src) {
                    if (auto it = state.adopted_guards.find(src);
                        it != state.adopted_guards.end()) {
                        apply_guard_unlock(state, expr_guards, it->second);
                        state.adopted_guards.erase(it);
                    }
                    detach_guard_var_from_try_guards(state, expr_guards, src);
                } else if (src_mref.is_exact()) {
                    if (auto it = state.adopted_guards.find(src_mref.owner_var);
                        it != state.adopted_guards.end()) {
                        AdoptedGuard moved =
                            extract_targets_for_path(it->second, src_mref.path);
                        if (it->second.targets.empty()) {
                            state.adopted_guards.erase(it);
                        }
                        if (!moved.targets.empty()) {
                            apply_guard_unlock(state, expr_guards, moved);
                        }
                    }
                    detach_guard_slot_from_try_guards(state, expr_guards, src_mref.owner_var,
                                                      src_mref.path);
                } else if (rhs_bte) {
                    if (auto it = state.temp_guards.find(rhs_bte);
                        it != state.temp_guards.end()) {
                        if (!it->second.adopted_guard.targets.empty()) {
                            apply_guard_unlock(state, expr_guards, it->second.adopted_guard);
                        }
                        state.temp_guards.erase(it);
                    }
                }
                invalidate_call_mutated_ptrs(assign.call, state);
                return;
            }
        }

        // Handle non-VarDecl RAII guards (e.g. returned, member-init, capture-init, or temporary
        // lock guards) and moving a tracked guard or guard-owning closure/aggregate out of a local.
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            for (const Expr* a : ctor->arguments()) {
                eval_child(a);
            }
            if (const CXXConstructorDecl* cd = ctor->getConstructor()) {
                const bool is_guard_or_tag =
                    is_std_lock_guard_record(cd->getParent()) ||
                    is_std_record_named(cd->getParent(), "adopt_lock_t") ||
                    is_std_record_named(cd->getParent(), "defer_lock_t") ||
                    is_std_record_named(cd->getParent(), "try_to_lock_t");
                if (!is_guard_or_tag) {
                    invalidate_escaped_ptrs(state);
                    invalidate_escaped_bool_guards(state);
                    for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                        if (i < cd->getNumParams()) {
                            const QualType pty = cd->getParamDecl(i)->getType();
                            invalidate_call_arg_mutability(ctor->getArg(i), pty,
                                                           /*known_param=*/true, state);
                            if (!cd->isMoveConstructor() && pty->isRValueReferenceType() &&
                                !pty.getNonReferenceType().isConstQualified()) {
                                const OwnedGuardTarget ctor_owner =
                                    owner_maps.ctor_to_owner_var.lookup(ctor);
                                const TempGuardTarget ctor_temp =
                                    ctor_owner.var ? TempGuardTarget{}
                                                   : owner_maps.ctor_to_temp_bte.lookup(ctor);
                                if (const VarDecl* moved_vd = extract_moved_guard_var(
                                        ctor->getArg(i), &mutated_ptrs)) {
                                    auto it = state.adopted_guards.find(moved_vd);
                                    if (it != state.adopted_guards.end()) {
                                        const RValueParamEffect eff =
                                            get_rvalue_param_effect(cd, i);
                                        if (eff == RValueParamEffect::ConsumedAndFreed) {
                                            invalidate_temp_moved_from(state, moved_vd);
                                            apply_guard_unlock(state, expr_guards, it->second);
                                            state.adopted_guards.erase(it);
                                            detach_guard_var_from_try_guards(state, expr_guards,
                                                                             moved_vd);
                                        } else if (eff == RValueParamEffect::MovedIntoThis) {
                                            invalidate_temp_moved_from(state, moved_vd);
                                            if (ctor_owner.var) {
                                                if (ctor_owner.var != moved_vd) {
                                                    AdoptedGuard moved = std::move(it->second);
                                                    state.adopted_guards.erase(it);
                                                    for (auto& [key, target] : moved.targets) {
                                                        target.has_branch_vals = false;
                                                        target.owner_path = ctor_owner.path;
                                                    }
                                                    merge_adopted_guard_into(
                                                        state.adopted_guards[ctor_owner.var],
                                                        moved);
                                                }
                                            } else if (ctor_temp.bte) {
                                                TempGuard& tg = state.temp_guards[ctor_temp.bte];
                                                AdoptedGuard moved = std::move(it->second);
                                                state.adopted_guards.erase(it);
                                                for (auto& [key, target] : moved.targets) {
                                                    target.has_branch_vals = false;
                                                    target.owner_path = ctor_temp.path;
                                                }
                                                merge_adopted_guard_into(tg.adopted_guard, moved);
                                                tg.moved_from_guards.try_emplace(moved_vd);
                                            } else {
                                                apply_guard_unlock(state, expr_guards, it->second);
                                                state.adopted_guards.erase(it);
                                            }
                                            detach_guard_var_from_try_guards(state, expr_guards,
                                                                             moved_vd);
                                        }
                                    }
                                } else if (const MemberGuardRef moved_mref = extract_member_guard(
                                               context, ctor->getArg(i), &mutated_ptrs,
                                               /*unwrap_move=*/true);
                                           moved_mref.is_exact()) {
                                    auto it = state.adopted_guards.find(moved_mref.owner_var);
                                    if (it != state.adopted_guards.end()) {
                                        const RValueParamEffect eff =
                                            get_rvalue_param_effect(cd, i);
                                        if (eff == RValueParamEffect::ConsumedAndFreed) {
                                            AdoptedGuard moved = extract_targets_for_path(
                                                it->second, moved_mref.path);
                                            if (it->second.targets.empty()) {
                                                state.adopted_guards.erase(it);
                                            }
                                            if (!moved.targets.empty()) {
                                                apply_guard_unlock(state, expr_guards, moved);
                                            }
                                            detach_guard_slot_from_try_guards(
                                                state, expr_guards, moved_mref.owner_var,
                                                moved_mref.path);
                                        } else if (eff == RValueParamEffect::MovedIntoThis) {
                                            AdoptedGuard moved = extract_targets_for_path(
                                                it->second, moved_mref.path);
                                            if (it->second.targets.empty()) {
                                                state.adopted_guards.erase(it);
                                            }
                                            if (!moved.targets.empty()) {
                                                if (ctor_owner.var) {
                                                    for (auto& [key, target] : moved.targets) {
                                                        target.has_branch_vals = false;
                                                        target.owner_path = ctor_owner.path;
                                                    }
                                                    merge_adopted_guard_into(
                                                        state.adopted_guards[ctor_owner.var],
                                                        moved);
                                                } else if (ctor_temp.bte) {
                                                    for (auto& [key, target] : moved.targets) {
                                                        target.has_branch_vals = false;
                                                        target.owner_path = ctor_temp.path;
                                                    }
                                                    merge_adopted_guard_into(
                                                        state.temp_guards[ctor_temp.bte]
                                                            .adopted_guard,
                                                        moved);
                                                } else {
                                                    apply_guard_unlock(state, expr_guards, moved);
                                                }
                                            }
                                            detach_guard_slot_from_try_guards(
                                                state, expr_guards, moved_mref.owner_var,
                                                moved_mref.path);
                                        }
                                    }
                                } else if (const CXXBindTemporaryExpr* rhs_bte =
                                               extract_temp_guard_bte(ctor->getArg(i),
                                                                      /*unwrap_move=*/true)) {
                                    auto it = state.temp_guards.find(rhs_bte);
                                    if (it != state.temp_guards.end()) {
                                        const RValueParamEffect eff =
                                            get_rvalue_param_effect(cd, i);
                                        if (eff == RValueParamEffect::ConsumedAndFreed) {
                                            if (!it->second.adopted_guard.targets.empty()) {
                                                apply_guard_unlock(state, expr_guards,
                                                                   it->second.adopted_guard);
                                            }
                                            state.temp_guards.erase(it);
                                        } else if (eff == RValueParamEffect::MovedIntoThis) {
                                            if (ctor_owner.var) {
                                                commit_temp_acquired_locks(
                                                    state, expr_guards, it->second.acquired_guard);
                                                auto store = [&](AdoptedGuard& g) {
                                                    if (g.targets.empty()) return;
                                                    for (auto& [key, target] : g.targets) {
                                                        target.has_branch_vals = false;
                                                        target.owner_path = ctor_owner.path;
                                                    }
                                                    merge_adopted_guard_into(
                                                        state.adopted_guards[ctor_owner.var], g);
                                                };
                                                store(it->second.acquired_guard);
                                                store(it->second.adopted_guard);
                                                state.temp_guards.erase(it);
                                            } else if (ctor_temp.bte &&
                                                       ctor_temp.bte != rhs_bte) {
                                                AdoptedGuard acq =
                                                    std::move(it->second.acquired_guard);
                                                AdoptedGuard adp =
                                                    std::move(it->second.adopted_guard);
                                                state.temp_guards.erase(it);
                                                for (auto& [key, target] : acq.targets) {
                                                    target.has_branch_vals = false;
                                                    target.owner_path = ctor_temp.path;
                                                }
                                                for (auto& [key, target] : adp.targets) {
                                                    target.has_branch_vals = false;
                                                    target.owner_path = ctor_temp.path;
                                                }
                                                TempGuard& dst_tg =
                                                    state.temp_guards[ctor_temp.bte];
                                                merge_adopted_guard_into(dst_tg.acquired_guard,
                                                                         acq);
                                                merge_adopted_guard_into(dst_tg.adopted_guard, adp);
                                            } else if (!ctor_temp.bte) {
                                                if (!it->second.adopted_guard.targets.empty()) {
                                                    apply_guard_unlock(state, expr_guards,
                                                                       it->second.adopted_guard);
                                                }
                                                state.temp_guards.erase(it);
                                            }
                                        }
                                    }
                                }
                            }
                        } else {
                            const Expr* arg = ctor->getArg(i);
                            if (arg && arg->getType()->isPointerType() &&
                                !arg->getType()->getPointeeType().isConstQualified() &&
                                expr_is_this_ref_or_ptr(arg)) {
                                state.field_bool_guards.clear();
                                state.escaped_this = true;
                            }
                        }
                    }
                }
            }
            if (var_init_ctors.count(ctor)) return;
            const OwnedGuardTarget owner = owner_maps.ctor_to_owner_var.lookup(ctor);
            const TempGuardTarget temp_target =
                owner.var ? TempGuardTarget{} : owner_maps.ctor_to_temp_bte.lookup(ctor);
            const CXXBindTemporaryExpr* temp_bte = temp_target.bte;
            llvm::SmallVector<ClassifiedGuardTarget, 2> targets;
            const GuardCtorKind kind = classify_lock_guard_ctor(
                context, ctor, state, expr_mutex_ptrs, &mutated_ptrs, targets);
            if (kind == GuardCtorKind::Adopt) {
                if (owner.var) {
                    AdoptedGuard g = make_adopted_guard(targets, AdoptedGuard::Owns);
                    for (auto& [k, t] : g.targets) t.owner_path = owner.path;
                    merge_adopted_guard_into(state.adopted_guards[owner.var], g);
                } else if (temp_bte) {
                    AdoptedGuard g = make_adopted_guard(targets, AdoptedGuard::Owns);
                    for (auto& [k, t] : g.targets) t.owner_path = temp_target.path;
                    merge_adopted_guard_into(state.temp_guards[temp_bte].adopted_guard, g);
                } else {
                    AdoptedGuard adopted = make_adopted_guard(targets, AdoptedGuard::Owns);
                    apply_guard_unlock(state, expr_guards, adopted);
                }
            } else if (kind == GuardCtorKind::Defer) {
                if (owner.var &&
                    (!owner.path.empty() ||
                     is_std_lock_guard_record(
                         owner.var->getType().getNonReferenceType()->getAsCXXRecordDecl()))) {
                    AdoptedGuard g = make_deferred_guard(state, targets);
                    for (auto& [k, t] : g.targets) t.owner_path = owner.path;
                    merge_adopted_guard_into(state.adopted_guards[owner.var], g);
                } else if (temp_bte) {
                    AdoptedGuard g = make_deferred_guard(state, targets);
                    for (auto& [k, t] : g.targets) t.owner_path = temp_target.path;
                    merge_adopted_guard_into(state.temp_guards[temp_bte].adopted_guard, g);
                }
            } else if (kind == GuardCtorKind::Acquire) {
                if (owner.var) {
                    AdoptedGuard g = apply_acquire_guard_targets(
                        state, expr_guards, targets, ctor->getBeginLoc(), ctor->getSourceRange(),
                        diagnose, override_loc, override_range);
                    for (auto& [k, t] : g.targets) t.owner_path = owner.path;
                    merge_adopted_guard_into(state.adopted_guards[owner.var], g);
                } else if (temp_bte) {
                    TempGuard& tg = state.temp_guards[temp_bte];
                    AdoptedGuard added;
                    for (const ClassifiedGuardTarget& ct : targets) {
                        const LockVal eff =
                            get_effective_lock_val(state, ct.key, ct.is_recursive);
                        const bool dup_in_ctor = added.targets.count(ct.key) > 0;
                        if (diagnose && !ct.is_recursive && (eff.may_be_locked() || dup_in_ctor)) {
                            report_double_lock(ctor->getBeginLoc(), ctor->getSourceRange());
                        }
                        const uint8_t bits =
                            ct.is_multi_target_inner
                                ? static_cast<uint8_t>(AdoptedGuard::Owns |
                                                       AdoptedGuard::UnlockedByGuard)
                                : AdoptedGuard::Owns;
                        AdoptedTarget t{ct.is_recursive, ct.is_shared, bits, /*own_count=*/1};
                        t.owner_path = temp_target.path;
                        add_wrapped_guard(t.wrapped_guards, ct.wrapped_guard);
                        auto [it, inserted] = added.targets.try_emplace(ct.key, std::move(t));
                        if (!inserted) {
                            it->second.is_recursive |= ct.is_recursive;
                            it->second.is_shared |= ct.is_shared;
                            it->second.bits |= bits;
                            add_wrapped_guard(it->second.wrapped_guards, ct.wrapped_guard);
                            if (it->second.own_count <= LockVal::MaxExactDepth) {
                                ++it->second.own_count;
                            }
                        }
                    }
                    merge_adopted_guard_into(tg.acquired_guard, added);
                } else if (diagnose) {
                    std::map<MutexKey, LockVal> temp_locks;
                    for (const ClassifiedGuardTarget& ct : targets) {
                        LockVal prev = get_effective_lock_val(state, ct.key, ct.is_recursive);
                        if (auto it = temp_locks.find(ct.key); it != temp_locks.end()) {
                            prev = it->second;
                            prev.is_recursive = prev.is_recursive || ct.is_recursive;
                        }
                        if (!ct.is_recursive && prev.may_be_locked()) {
                            report_double_lock(ctor->getBeginLoc(), ctor->getSourceRange());
                        }
                        temp_locks[ct.key] = ct.is_multi_target_inner
                                                 ? prev.on_try_lock(ct.is_shared)
                                                 : prev.on_lock(ct.is_shared);
                    }
                }
            } else if (kind == GuardCtorKind::TryToLock) {
                if (owner.var) {
                    apply_try_to_lock_guard_ctor(state, expr_guards, owner.var, targets,
                                                 owner.path,
                                                 /*merge_into_owner=*/true);
                } else if (temp_bte) {
                    AdoptedGuard g = make_adopted_guard(targets, AdoptedGuard::Owns);
                    for (auto& [k, t] : g.targets) t.owner_path = temp_target.path;
                    merge_adopted_guard_into(state.temp_guards[temp_bte].acquired_guard, g);
                }
            } else if (const CXXConstructorDecl* cd = ctor->getConstructor();
                       cd && cd->isMoveConstructor() && ctor->getNumArgs() == 1) {
                const bool is_lock_move = is_unique_or_shared_lock_record(cd->getParent());
                if (const VarDecl* src = extract_moved_guard_var(ctor->getArg(0), &mutated_ptrs)) {
                    invalidate_temp_moved_from(state, src);
                    if (auto it = state.adopted_guards.find(src);
                        it != state.adopted_guards.end()) {
                        if (owner.var) {
                            if (owner.var != src) {
                                AdoptedGuard moved = std::move(it->second);
                                state.adopted_guards.erase(it);
                                for (auto& [key, target] : moved.targets) {
                                    target.has_branch_vals = false;
                                    if (is_lock_move) {
                                        target.owner_path = owner.path;
                                    } else if (!owner.path.empty()) {
                                        target.owner_path = target.owner_path.prepend(owner.path);
                                    }
                                }
                                merge_adopted_guard_into(state.adopted_guards[owner.var], moved);
                            }
                        } else if (temp_bte) {
                            TempGuard& tg = state.temp_guards[temp_bte];
                            AdoptedGuard moved = std::move(it->second);
                            state.adopted_guards.erase(it);
                            for (auto& [key, target] : moved.targets) {
                                target.has_branch_vals = false;
                                if (is_lock_move) {
                                    target.owner_path = temp_target.path;
                                } else if (!temp_target.path.empty()) {
                                    target.owner_path = target.owner_path.prepend(temp_target.path);
                                }
                            }
                            merge_adopted_guard_into(tg.adopted_guard, moved);
                            tg.moved_from_guards.try_emplace(src);
                        } else {
                            apply_guard_unlock(state, expr_guards, it->second);
                            state.adopted_guards.erase(it);
                        }
                    }
                    detach_guard_var_from_try_guards(state, expr_guards, src);
                } else if (const MemberGuardRef mref = extract_member_guard(
                               context, ctor->getArg(0), &mutated_ptrs, /*unwrap_move=*/true);
                           mref.is_exact()) {
                    if (auto it = state.adopted_guards.find(mref.owner_var);
                        it != state.adopted_guards.end()) {
                        AdoptedGuard moved = extract_targets_for_path(it->second, mref.path);
                        if (it->second.targets.empty()) {
                            state.adopted_guards.erase(it);
                        }
                        if (!moved.targets.empty()) {
                            if (owner.var) {
                                for (auto& [key, target] : moved.targets) {
                                    if (is_lock_move) {
                                        target.owner_path = owner.path;
                                    } else if (!owner.path.empty()) {
                                        target.owner_path = target.owner_path.prepend(owner.path);
                                    }
                                }
                                merge_adopted_guard_into(state.adopted_guards[owner.var], moved);
                            } else if (temp_bte) {
                                for (auto& [key, target] : moved.targets) {
                                    if (is_lock_move) {
                                        target.owner_path = temp_target.path;
                                    } else if (!temp_target.path.empty()) {
                                        target.owner_path =
                                            target.owner_path.prepend(temp_target.path);
                                    }
                                }
                                merge_adopted_guard_into(
                                    state.temp_guards[temp_bte].adopted_guard, moved);
                            } else {
                                apply_guard_unlock(state, expr_guards, moved);
                            }
                        }
                    }
                    if (owner.var && (!is_lock_move || !owner.path.empty())) {
                        remap_guard_slot_in_try_guards(state, expr_guards, mref.owner_var,
                                                       mref.path, owner.var, owner.path);
                    } else {
                        detach_guard_slot_from_try_guards(state, expr_guards, mref.owner_var,
                                                          mref.path);
                    }
                } else if (const CXXBindTemporaryExpr* rhs_bte =
                               extract_temp_guard_bte(ctor->getArg(0), /*unwrap_move=*/true)) {
                    if (auto it = state.temp_guards.find(rhs_bte);
                        it != state.temp_guards.end()) {
                        if (owner.var) {
                            commit_temp_acquired_locks(state, expr_guards,
                                                       it->second.acquired_guard);
                            auto store = [&](AdoptedGuard& g) {
                                if (g.targets.empty()) return;
                                for (auto& [key, target] : g.targets) {
                                    target.has_branch_vals = false;
                                    if (is_lock_move) {
                                        target.owner_path = owner.path;
                                    } else if (!owner.path.empty()) {
                                        target.owner_path = target.owner_path.prepend(owner.path);
                                    }
                                }
                                merge_adopted_guard_into(state.adopted_guards[owner.var], g);
                            };
                            store(it->second.acquired_guard);
                            store(it->second.adopted_guard);
                            state.temp_guards.erase(it);
                        } else if (temp_bte && temp_bte != rhs_bte) {
                            AdoptedGuard acq = std::move(it->second.acquired_guard);
                            AdoptedGuard adp = std::move(it->second.adopted_guard);
                            state.temp_guards.erase(it);
                            auto adjust = [&](AdoptedGuard& g) {
                                for (auto& [key, target] : g.targets) {
                                    target.has_branch_vals = false;
                                    if (is_lock_move) {
                                        target.owner_path = temp_target.path;
                                    } else if (!temp_target.path.empty()) {
                                        target.owner_path =
                                            target.owner_path.prepend(temp_target.path);
                                    }
                                }
                            };
                            adjust(acq);
                            adjust(adp);
                            TempGuard& dst_tg = state.temp_guards[temp_bte];
                            merge_adopted_guard_into(dst_tg.acquired_guard, acq);
                            merge_adopted_guard_into(dst_tg.adopted_guard, adp);
                        } else if (!temp_bte) {
                            if (!it->second.adopted_guard.targets.empty()) {
                                apply_guard_unlock(state, expr_guards, it->second.adopted_guard);
                            }
                            state.temp_guards.erase(it);
                        }
                    }
                }
            }
            return;
        }

        // Handle `m.lock()` / `m.unlock()` / `m.try_lock*()` / shared equivalents and tracked guard methods.
        if (const auto* mce = dyn_cast<CXXMemberCallExpr>(s)) {
            const Expr* recv = get_member_call_receiver(mce);
            eval_child(recv);
            if (!mce->getMethodDecl()) {
                if (const auto* bo =
                        dyn_cast_or_null<BinaryOperator>(strip_wrappers(mce->getCallee()));
                    bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
                    eval_child(bo->getRHS());
                }
            }
            for (const Expr* a : mce->arguments()) {
                eval_child(a);
            }
            const SourceLocation call_loc =
                override_loc.isValid() ? override_loc : mce->getExprLoc();
            const SourceRange call_range =
                override_loc.isValid() ? override_range : mce->getSourceRange();
            llvm::StringRef mname;
            MutexKey key;
            bool is_rec = false;
            if (is_mutex_member_call(context, mce, state, expr_mutex_ptrs, &mutated_ptrs, mname,
                                     key, is_rec)) {
                apply_mutex_member_op(mce, mname, std::move(key), is_rec, state, expr_guards,
                                      diagnose, call_loc, call_range);
                return;
            }

            const CXXMethodDecl* md = resolve_definite_member_call_method(context, mce);
            if (md && is_std_array_record(md->getParent())) {
                if ((md->getOverloadedOperator() == OO_Subscript ||
                     (md->getIdentifier() &&
                      (md->getName() == "at" || md->getName() == "front" ||
                       md->getName() == "back" || md->getName() == "data")))) {
                    return;
                }
            }
            if (md && is_unique_or_shared_lock_record(md->getParent())) {
                const Expr* swap_arg = mce->getNumArgs() == 1 ? mce->getArg(0) : nullptr;
                apply_guard_member_op(mce, md, recv, swap_arg, state, expr_guards, expr_mutex_ptrs,
                                      mutated_ptrs, diagnose, call_loc, call_range);
                return;
            }
            if (md) {
                apply_lambda_call_op_summary(md, recv, mce, state, expr_guards, mutated_ptrs,
                                             diagnose, call_loc, call_range);
                apply_rvalue_ref_guard_args(mce, md, /*start_arg_idx=*/0, state, expr_guards,
                                            mutated_ptrs);
            }
            invalidate_call_mutated_ptrs(mce, state);
            return;
        }

        // Handle free `std::swap`, `std::exchange`, `std::addressof`, and unknown pointer
        // mutations across function/operator calls.
        if (const auto* call = dyn_cast<CallExpr>(s)) {
            eval_child(call->getCallee());
            for (const Expr* a : call->arguments()) {
                eval_child(a);
            }
            const FunctionDecl* callee = call->getDirectCallee();
            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
                op && op->getOperator() == OO_Subscript && op->getNumArgs() == 2 &&
                is_std_array_record(
                    op->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl())) {
                return;
            }
            if (callee && callee->getIdentifier() &&
                is_in_std_namespace(callee->getDeclContext())) {
                const llvm::StringRef fname = callee->getName();
                if (fname == "get" && call->getNumArgs() == 1 &&
                    is_std_array_record(
                        call->getArg(0)->getType().getNonReferenceType()->getAsCXXRecordDecl())) {
                    return;
                }
                if (fname == "swap" && call->getNumArgs() == 2) {
                    const VarDecl* lhs = extract_guard_var(call->getArg(0), &mutated_ptrs);
                    const MemberGuardRef lhs_mref =
                        lhs ? MemberGuardRef{}
                            : extract_member_guard(context, call->getArg(0), &mutated_ptrs);
                    const VarDecl* rhs = extract_guard_var(call->getArg(1), &mutated_ptrs);
                    const MemberGuardRef rhs_mref =
                        rhs ? MemberGuardRef{}
                            : extract_member_guard(context, call->getArg(1), &mutated_ptrs);
                    if ((is_unique_or_shared_lock_type(call->getArg(0)->getType()) &&
                         is_unique_or_shared_lock_type(call->getArg(1)->getType())) ||
                        (lhs && state.adopted_guards.count(lhs)) ||
                        (rhs && state.adopted_guards.count(rhs)) ||
                        (lhs_mref.is_exact() && state.adopted_guards.count(lhs_mref.owner_var)) ||
                        (rhs_mref.is_exact() && state.adopted_guards.count(rhs_mref.owner_var))) {
                        swap_guard_slots(state, expr_guards, lhs, lhs_mref, rhs, rhs_mref);
                        return;
                    }
                    bool rec0 = false;
                    bool rec1 = false;
                    if (is_std_mutex_ptr_type(call->getArg(0)->getType(), rec0) &&
                        is_std_mutex_ptr_type(call->getArg(1)->getType(), rec1)) {
                        const VarDecl* v0 = resolve_local_mutex_ptr_var(call->getArg(0));
                        const VarDecl* v1 = resolve_local_mutex_ptr_var(call->getArg(1));
                        if (v0 && v1 && v0 == v1) return;
                        AdoptedMutex target0;
                        AdoptedMutex target1;
                        const bool has0 = extract_mutex_ptr(context, call->getArg(0), state,
                                                            expr_mutex_ptrs, &mutated_ptrs,
                                                            target0);
                        const bool has1 = extract_mutex_ptr(context, call->getArg(1), state,
                                                            expr_mutex_ptrs, &mutated_ptrs,
                                                            target1);
                        if (!v0 || !v1) {
                            invalidate_escaped_ptrs(state);
                        }
                        if (v0 && is_trackable_local_mutex_ptr(v0)) {
                            if (has1) {
                                state.ptr_aliases[v0] = std::move(target1);
                            } else {
                                state.ptr_aliases.erase(v0);
                            }
                        }
                        if (v1 && is_trackable_local_mutex_ptr(v1)) {
                            if (has0) {
                                state.ptr_aliases[v1] = std::move(target0);
                            } else {
                                state.ptr_aliases.erase(v1);
                            }
                        }
                        return;
                    }
                } else if (fname == "exchange" && call->getNumArgs() == 2) {
                    const Expr* arg0 = call->getArg(0);
                    const Expr* arg1 = call->getArg(1);
                    bool rec0 = false;
                    if (is_std_mutex_ptr_type(arg0->getType(), rec0)) {
                        AdoptedMutex old_target;
                        if (extract_mutex_ptr(context, arg0, state, expr_mutex_ptrs, &mutated_ptrs,
                                              old_target)) {
                            expr_mutex_ptrs[call] = std::move(old_target);
                        }
                        AdoptedMutex new_target;
                        const bool has_new = extract_mutex_ptr(
                            context, arg1, state, expr_mutex_ptrs, &mutated_ptrs, new_target);
                        const VarDecl* v0 = resolve_local_mutex_ptr_var(arg0);
                        if (!v0) {
                            invalidate_escaped_ptrs(state);
                        } else if (is_trackable_local_mutex_ptr(v0)) {
                            if (has_new) {
                                state.ptr_aliases[v0] = std::move(new_target);
                            } else {
                                state.ptr_aliases.erase(v0);
                            }
                        }
                        return;
                    }

                    const VarDecl* lhs = extract_guard_var(arg0, &mutated_ptrs, 0, &context);
                    const MemberGuardRef lhs_mref =
                        lhs ? MemberGuardRef{} : extract_member_guard(context, arg0, &mutated_ptrs);
                    const VarDecl* src = extract_moved_guard_var(arg1, &mutated_ptrs, &context);
                    const MemberGuardRef src_mref =
                        src ? MemberGuardRef{}
                            : extract_member_guard(context, arg1, &mutated_ptrs,
                                                   /*unwrap_move=*/true);
                    const CXXBindTemporaryExpr* rhs_bte =
                        (src || src_mref.owner_var)
                            ? nullptr
                            : extract_temp_guard_bte(arg1, /*unwrap_move=*/true);

                    const bool is_lock_exchange = is_unique_or_shared_lock_type(arg0->getType());
                    const bool touches_tracked_guard =
                        is_lock_exchange || (lhs && state.adopted_guards.count(lhs)) ||
                        (lhs_mref.is_exact() && state.adopted_guards.count(lhs_mref.owner_var)) ||
                        (src && state.adopted_guards.count(src)) ||
                        (src_mref.is_exact() && state.adopted_guards.count(src_mref.owner_var)) ||
                        (rhs_bte && state.temp_guards.count(rhs_bte));

                    if (touches_tracked_guard) {
                        const OwnedGuardTarget result_owner =
                            owner_maps.call_to_owner_var.lookup(call);
                        const TempGuardTarget result_temp =
                            result_owner.var ? TempGuardTarget{}
                                             : owner_maps.call_to_temp_bte.lookup(call);

                        const bool lhs_is_whole_local =
                            lhs && (is_local_auto_guard(lhs) || is_local_auto_owner(context, lhs));
                        const bool lhs_is_exact_member_local =
                            !lhs_is_whole_local && lhs_mref.is_exact() &&
                            is_local_auto_owner(context, lhs_mref.owner_var);
                        const bool lhs_is_dynamic_member_local =
                            !lhs_is_whole_local && !lhs_is_exact_member_local &&
                            lhs_mref.owner_var && is_local_auto_owner(context, lhs_mref.owner_var);
                        const VarDecl* dst_owner =
                            lhs_is_whole_local
                                ? lhs
                                : ((lhs_is_exact_member_local || lhs_is_dynamic_member_local)
                                       ? lhs_mref.owner_var
                                       : nullptr);

                        invalidate_temp_moved_from(state, lhs);
                        invalidate_temp_moved_from(state, src);

                        // Step 1: Move arg0's original ownership into `old_guard`.
                        AdoptedGuard old_guard;
                        if (lhs_is_whole_local) {
                            if (auto it = state.adopted_guards.find(lhs);
                                it != state.adopted_guards.end()) {
                                old_guard = std::move(it->second);
                                state.adopted_guards.erase(it);
                            }
                            if (result_owner.var) {
                                remap_guard_slot_in_try_guards(state, expr_guards, lhs,
                                                               GuardSubobjectPath{},
                                                               result_owner.var, result_owner.path);
                            } else {
                                detach_guard_var_from_try_guards(state, expr_guards, lhs);
                            }
                        } else if (lhs_is_exact_member_local) {
                            if (auto it = state.adopted_guards.find(lhs_mref.owner_var);
                                it != state.adopted_guards.end()) {
                                old_guard = extract_targets_for_path(it->second, lhs_mref.path);
                                if (it->second.targets.empty()) {
                                    state.adopted_guards.erase(it);
                                }
                            }
                            if (result_owner.var) {
                                remap_guard_slot_in_try_guards(
                                    state, expr_guards, lhs_mref.owner_var, lhs_mref.path,
                                    result_owner.var, result_owner.path);
                            } else {
                                detach_guard_slot_from_try_guards(
                                    state, expr_guards, lhs_mref.owner_var, lhs_mref.path);
                            }
                        }

                        // Step 2: Assign arg1's replacement ownership to arg0.
                        auto store_into_arg0 = [&](AdoptedGuard& moved, bool preserve_branch) {
                            if (moved.targets.empty() || !dst_owner) return;
                            for (auto& [k, t] : moved.targets) {
                                if (!preserve_branch) t.has_branch_vals = false;
                                if (lhs_is_exact_member_local) {
                                    t.owner_path = t.owner_path.prepend(lhs_mref.path);
                                } else if (lhs_is_dynamic_member_local || is_lock_exchange) {
                                    t.owner_path.clear();
                                }
                            }
                            if (lhs_is_whole_local && !state.adopted_guards.count(dst_owner)) {
                                state.adopted_guards[dst_owner] = std::move(moved);
                            } else {
                                merge_adopted_guard_into(state.adopted_guards[dst_owner], moved);
                            }
                        };

                        if (dst_owner) {
                            if (src) {
                                if (auto it = state.adopted_guards.find(src);
                                    it != state.adopted_guards.end()) {
                                    AdoptedGuard moved = std::move(it->second);
                                    state.adopted_guards.erase(it);
                                    store_into_arg0(
                                        moved,
                                        /*preserve_branch=*/lhs_is_whole_local && is_lock_exchange);
                                }
                                if (lhs_is_whole_local) {
                                    remap_guard_var_in_try_guards(state, expr_guards, src,
                                                                  dst_owner);
                                } else if (lhs_is_exact_member_local) {
                                    remap_guard_slot_in_try_guards(state, expr_guards, src,
                                                                   GuardSubobjectPath{}, dst_owner,
                                                                   lhs_mref.path);
                                } else {
                                    detach_guard_var_from_try_guards(state, expr_guards, src);
                                }
                            } else if (src_mref.is_exact()) {
                                if (auto it = state.adopted_guards.find(src_mref.owner_var);
                                    it != state.adopted_guards.end()) {
                                    AdoptedGuard moved =
                                        extract_targets_for_path(it->second, src_mref.path);
                                    if (it->second.targets.empty()) {
                                        state.adopted_guards.erase(it);
                                    }
                                    store_into_arg0(moved, /*preserve_branch=*/false);
                                }
                                if (lhs_is_whole_local) {
                                    remap_guard_slot_in_try_guards(
                                        state, expr_guards, src_mref.owner_var, src_mref.path,
                                        dst_owner, GuardSubobjectPath{});
                                } else if (lhs_is_exact_member_local) {
                                    remap_guard_slot_in_try_guards(
                                        state, expr_guards, src_mref.owner_var, src_mref.path,
                                        dst_owner, lhs_mref.path);
                                } else {
                                    detach_guard_slot_from_try_guards(
                                        state, expr_guards, src_mref.owner_var, src_mref.path);
                                }
                            } else if (rhs_bte) {
                                bool handled_try_to_lock = false;
                                if (is_lock_exchange) {
                                    if (const CXXConstructExpr* rhs_ctor =
                                            unwrap_lock_guard_init_ctor(arg1)) {
                                        llvm::SmallVector<ClassifiedGuardTarget, 2> targets;
                                        if (classify_lock_guard_ctor(context, rhs_ctor, state,
                                                                     expr_mutex_ptrs, &mutated_ptrs,
                                                                     targets) ==
                                            GuardCtorKind::TryToLock) {
                                            state.temp_guards.erase(rhs_bte);
                                            const GuardSubobjectPath dst_path =
                                                lhs_is_exact_member_local ? lhs_mref.path
                                                                          : GuardSubobjectPath{};
                                            apply_try_to_lock_guard_ctor(
                                                state, expr_guards, dst_owner, targets, dst_path,
                                                /*merge_into_owner=*/!lhs_is_whole_local);
                                            handled_try_to_lock = true;
                                        }
                                    }
                                }
                                if (!handled_try_to_lock) {
                                    if (auto it = state.temp_guards.find(rhs_bte);
                                        it != state.temp_guards.end()) {
                                        commit_temp_acquired_locks(state, expr_guards,
                                                                   it->second.acquired_guard);
                                        store_into_arg0(it->second.acquired_guard,
                                                        /*preserve_branch=*/false);
                                        store_into_arg0(it->second.adopted_guard,
                                                        /*preserve_branch=*/false);
                                        state.temp_guards.erase(it);
                                    }
                                }
                            }
                        } else if (src) {
                            if (auto it = state.adopted_guards.find(src);
                                it != state.adopted_guards.end()) {
                                apply_guard_unlock(state, expr_guards, it->second);
                                state.adopted_guards.erase(it);
                            }
                            detach_guard_var_from_try_guards(state, expr_guards, src);
                        } else if (src_mref.is_exact()) {
                            if (auto it = state.adopted_guards.find(src_mref.owner_var);
                                it != state.adopted_guards.end()) {
                                AdoptedGuard moved =
                                    extract_targets_for_path(it->second, src_mref.path);
                                if (it->second.targets.empty()) {
                                    state.adopted_guards.erase(it);
                                }
                                if (!moved.targets.empty()) {
                                    apply_guard_unlock(state, expr_guards, moved);
                                }
                            }
                            detach_guard_slot_from_try_guards(
                                state, expr_guards, src_mref.owner_var, src_mref.path);
                        } else if (rhs_bte) {
                            if (auto it = state.temp_guards.find(rhs_bte);
                                it != state.temp_guards.end()) {
                                if (!it->second.adopted_guard.targets.empty()) {
                                    apply_guard_unlock(state, expr_guards,
                                                       it->second.adopted_guard);
                                }
                                state.temp_guards.erase(it);
                            }
                        }

                        // Step 3: Transfer `old_guard` to the call result.
                        if (!old_guard.targets.empty()) {
                            if (result_owner.var) {
                                const bool preserve_branch =
                                    lhs_is_whole_local && is_lock_exchange &&
                                    result_owner.path.empty() &&
                                    !state.adopted_guards.count(result_owner.var);
                                for (auto& [k, t] : old_guard.targets) {
                                    if (!preserve_branch) t.has_branch_vals = false;
                                    if (!result_owner.path.empty()) {
                                        t.owner_path = t.owner_path.prepend(result_owner.path);
                                    }
                                }
                                if (preserve_branch) {
                                    state.adopted_guards[result_owner.var] = std::move(old_guard);
                                } else {
                                    merge_adopted_guard_into(
                                        state.adopted_guards[result_owner.var], old_guard);
                                }
                            } else if (result_temp.bte) {
                                TempGuard& tg = state.temp_guards[result_temp.bte];
                                for (auto& [k, t] : old_guard.targets) {
                                    t.has_branch_vals = false;
                                    if (!result_temp.path.empty()) {
                                        t.owner_path = t.owner_path.prepend(result_temp.path);
                                    }
                                }
                                merge_adopted_guard_into(tg.adopted_guard, old_guard);
                                if (lhs_is_whole_local && !state.adopted_guards.count(lhs)) {
                                    tg.moved_from_guards.try_emplace(lhs);
                                }
                            } else {
                                apply_guard_unlock(state, expr_guards, old_guard);
                            }
                        }

                        if (!is_lock_exchange) {
                            invalidate_call_mutated_ptrs(call, state);
                        }
                        return;
                    }
                } else if ((fname == "move" || fname == "forward") && call->getNumArgs() == 1) {
                    return;
                } else if (fname == "addressof" && call->getNumArgs() == 1) {
                    if (const VarDecl* ptr_vd = resolve_local_mutex_ptr_var(call->getArg(0))) {
                        state.ptr_aliases.erase(ptr_vd);
                        state.escaped_ptrs.insert(ptr_vd);
                    }
                    escape_bool_guard_expr(call->getArg(0), state, /*erase_now=*/false);
                    return;
                } else if (fname == "lock" && call->getNumArgs() >= 2) {
                    bool all_std_lockables = true;
                    for (const Expr* arg : call->arguments()) {
                        if (!arg) continue;
                        bool is_rec = false;
                        if (is_std_mutex_type(arg->getType(), is_rec)) {
                            AdoptedMutex resolved;
                            if (extract_mutex_ptr(context, arg, state, expr_mutex_ptrs,
                                                  &mutated_ptrs, resolved)) {
                                resolved.is_recursive = resolved.is_recursive || is_rec;
                            } else {
                                MutexKey key = extract_mutex_key(context, arg, &mutated_ptrs);
                                if (key.is_valid()) {
                                    resolved = AdoptedMutex{std::move(key), is_rec};
                                }
                            }
                            if (resolved.key.is_valid()) {
                                const LockVal prev =
                                    get_lock_val(state, resolved.key, resolved.is_recursive);
                                const LockVal eff = get_effective_lock_val(
                                    state, resolved.key, resolved.is_recursive);
                                if (diagnose && !resolved.is_recursive && eff.may_be_locked()) {
                                    report_double_lock(call->getExprLoc(), call->getSourceRange());
                                }
                                mark_unlocked_guards_released(state, resolved.key);
                                invalidate_guards_for_mutex(state, expr_guards, resolved.key);
                                state.locks[resolved.key] = prev.on_lock(/*is_shared=*/false);
                            }
                        } else if (is_unique_or_shared_lock_type(arg->getType())) {
                            if (const VarDecl* vd = extract_guard_var(arg, &mutated_ptrs)) {
                                invalidate_temp_moved_from(state, vd);
                                if (auto it = state.adopted_guards.find(vd);
                                    it != state.adopted_guards.end()) {
                                    const bool multi = it->second.targets.size() > 1;
                                    for (auto& [key, target] : it->second.targets) {
                                        const LockVal prev =
                                            get_lock_val(state, key, target.is_recursive);
                                        const LockVal eff = get_effective_lock_val(
                                            state, key, target.is_recursive);
                                        if (diagnose && !target.is_recursive &&
                                            eff.may_be_locked()) {
                                            report_double_lock(call->getExprLoc(),
                                                               call->getSourceRange());
                                        }
                                        mark_unlocked_guards_released(state, key);
                                        invalidate_guards_for_mutex(state, expr_guards, key);
                                        state.locks[key] = multi ? prev.on_try_lock(target.is_shared)
                                                                 : prev.on_lock(target.is_shared);
                                        target.bits = multi
                                                          ? static_cast<uint8_t>(
                                                                AdoptedGuard::Owns |
                                                                AdoptedGuard::UnlockedByGuard)
                                                          : AdoptedGuard::Owns;
                                        target.has_branch_vals = false;
                                        if (!target.wrapped_guards.empty()) {
                                            mark_wrapped_guards_acquired(
                                                state, key, target.wrapped_guards, multi);
                                        }
                                    }
                                }
                            } else if (const MemberGuardRef mref =
                                           extract_member_guard(context, arg, &mutated_ptrs);
                                       mref.is_exact()) {
                                if (auto it = state.adopted_guards.find(mref.owner_var);
                                    it != state.adopted_guards.end()) {
                                    unsigned matched_count = 0;
                                    for (const auto& [key, target] : it->second.targets) {
                                        if (target.owner_path == mref.path) ++matched_count;
                                    }
                                    const bool multi = matched_count > 1;
                                    for (auto& [key, target] : it->second.targets) {
                                        if (target.owner_path != mref.path) continue;
                                        const LockVal prev =
                                            get_lock_val(state, key, target.is_recursive);
                                        const LockVal eff = get_effective_lock_val(
                                            state, key, target.is_recursive);
                                        if (diagnose && !target.is_recursive &&
                                            eff.may_be_locked()) {
                                            report_double_lock(call->getExprLoc(),
                                                               call->getSourceRange());
                                        }
                                        mark_unlocked_guards_released(state, key);
                                        invalidate_guards_for_mutex(state, expr_guards, key);
                                        state.locks[key] = multi ? prev.on_try_lock(target.is_shared)
                                                                 : prev.on_lock(target.is_shared);
                                        target.bits = multi
                                                          ? static_cast<uint8_t>(
                                                                AdoptedGuard::Owns |
                                                                AdoptedGuard::UnlockedByGuard)
                                                          : AdoptedGuard::Owns;
                                        target.has_branch_vals = false;
                                        if (!target.wrapped_guards.empty()) {
                                            mark_wrapped_guards_acquired(
                                                state, key, target.wrapped_guards, multi);
                                        }
                                    }
                                }
                            }
                        } else {
                            all_std_lockables = false;
                        }
                    }
                    if (!all_std_lockables) {
                        invalidate_escaped_ptrs(state);
                        invalidate_escaped_bool_guards(state);
                    }
                    return;
                } else if (fname == "try_lock" && call->getNumArgs() >= 2) {
                    bool all_std_lockables = true;
                    std::map<MutexKey, LockVal> orig_locks;
                    std::map<MutexKey, LockVal> succ_locks;
                    std::map<MutexKey, bool> key_is_rec;
                    std::map<MutexKey, unsigned> key_arg_count;
                    std::set<MutexKey> multi_target_keys;
                    struct GuardUpdate {
                        const VarDecl* vd;
                        GuardSubobjectPath path;
                        MutexKey key;
                        uint8_t fail_bits;
                    };
                    llvm::SmallVector<GuardUpdate, 4> guard_updates;

                    auto ensure_orig = [&](const MutexKey& key, bool is_rec) {
                        auto it = orig_locks.find(key);
                        if (it == orig_locks.end()) {
                            const LockVal prev = get_lock_val(state, key, is_rec);
                            orig_locks.emplace(key, prev);
                            succ_locks.emplace(key, prev);
                            key_is_rec.emplace(key, is_rec);
                        } else {
                            key_is_rec[key] = key_is_rec[key] || is_rec;
                        }
                        ++key_arg_count[key];
                    };

                    auto handle_guard_slot = [&](const VarDecl* owner_var,
                                                 const GuardSubobjectPath& path,
                                                 AdoptedGuard& guard) {
                        unsigned matched_count = 0;
                        const MutexKey* single_key = nullptr;
                        AdoptedTarget* single_target = nullptr;
                        for (auto& [key, target] : guard.targets) {
                            if (!path.empty() && target.owner_path != path) continue;
                            single_key = &key;
                            single_target = &target;
                            ++matched_count;
                        }
                        if (matched_count == 1) {
                            const MutexKey& key = *single_key;
                            AdoptedTarget& target = *single_target;
                            const LockVal eff =
                                get_effective_lock_val(state, key, target.is_recursive);
                            if (diagnose && !target.is_recursive &&
                                (eff.may_be_locked() ||
                                 (target.bits & AdoptedGuard::Owns) != 0 ||
                                 orig_locks.count(key) > 0)) {
                                report_double_lock(call->getExprLoc(), call->getSourceRange());
                            }
                            ensure_orig(key, target.is_recursive);
                            const LockVal& orig = orig_locks[key];
                            const bool already_released =
                                (target.bits & AdoptedGuard::Released) != 0 ||
                                (!target.is_recursive && orig.may_be_locked());
                            const uint8_t fail_bits =
                                (target.bits & AdoptedGuard::Owns)
                                    ? target.bits
                                    : (already_released ? AdoptedGuard::Released
                                                        : AdoptedGuard::UnlockedByGuard);
                            succ_locks[key] = succ_locks[key].on_lock(target.is_shared);
                            guard_updates.push_back(
                                GuardUpdate{owner_var, target.owner_path, key, fail_bits});
                        } else if (matched_count > 1) {
                            for (auto& [key, target] : guard.targets) {
                                if (!path.empty() && target.owner_path != path) continue;
                                const LockVal eff =
                                    get_effective_lock_val(state, key, target.is_recursive);
                                if (diagnose && !target.is_recursive &&
                                    (eff.may_be_locked() ||
                                     (target.bits & AdoptedGuard::Owns) != 0 ||
                                     orig_locks.count(key) > 0)) {
                                    report_double_lock(call->getExprLoc(),
                                                       call->getSourceRange());
                                }
                                multi_target_keys.insert(key);
                                const LockVal prev =
                                    get_lock_val(state, key, target.is_recursive);
                                const bool already_released =
                                    (target.bits & AdoptedGuard::Released) != 0 ||
                                    (!target.is_recursive && prev.may_be_locked());
                                const uint8_t fail_bits =
                                    (target.bits & AdoptedGuard::Owns)
                                        ? target.bits
                                        : (already_released ? AdoptedGuard::Released
                                                            : AdoptedGuard::UnlockedByGuard);
                                invalidate_guards_for_mutex(state, expr_guards, key);
                                state.locks[key] = prev.on_try_lock(target.is_shared);
                                target.bits = static_cast<uint8_t>(
                                    AdoptedGuard::Owns | fail_bits);
                                target.has_branch_vals = false;
                                if (!target.wrapped_guards.empty()) {
                                    mark_wrapped_guards_try_acquired(
                                        state, key, target.wrapped_guards, target.is_recursive,
                                        target.is_shared, prev, /*allow_branch_vals=*/false);
                                }
                            }
                        }
                    };

                    for (const Expr* arg : call->arguments()) {
                        if (!arg) continue;
                        bool is_rec = false;
                        if (is_std_mutex_type(arg->getType(), is_rec)) {
                            AdoptedMutex resolved;
                            if (extract_mutex_ptr(context, arg, state, expr_mutex_ptrs,
                                                  &mutated_ptrs, resolved)) {
                                resolved.is_recursive = resolved.is_recursive || is_rec;
                            } else {
                                MutexKey key = extract_mutex_key(context, arg, &mutated_ptrs);
                                if (key.is_valid()) {
                                    resolved = AdoptedMutex{std::move(key), is_rec};
                                }
                            }
                            if (resolved.key.is_valid()) {
                                const LockVal eff = get_effective_lock_val(
                                    state, resolved.key, resolved.is_recursive);
                                if (diagnose && !resolved.is_recursive &&
                                    (eff.may_be_locked() ||
                                     orig_locks.count(resolved.key) > 0)) {
                                    report_double_lock(call->getExprLoc(),
                                                       call->getSourceRange());
                                }
                                ensure_orig(resolved.key, resolved.is_recursive);
                                succ_locks[resolved.key] =
                                    succ_locks[resolved.key].on_lock(/*is_shared=*/false);
                            }
                        } else if (is_unique_or_shared_lock_type(arg->getType())) {
                            if (const VarDecl* vd = extract_guard_var(arg, &mutated_ptrs)) {
                                invalidate_temp_moved_from(state, vd);
                                if (auto it = state.adopted_guards.find(vd);
                                    it != state.adopted_guards.end()) {
                                    handle_guard_slot(vd, GuardSubobjectPath{}, it->second);
                                }
                            } else if (const MemberGuardRef mref =
                                           extract_member_guard(context, arg, &mutated_ptrs);
                                       mref.is_exact()) {
                                if (auto it = state.adopted_guards.find(mref.owner_var);
                                    it != state.adopted_guards.end()) {
                                    handle_guard_slot(mref.owner_var, mref.path, it->second);
                                }
                            }
                        } else {
                            all_std_lockables = false;
                        }
                    }

                    for (const auto& [key, orig] : orig_locks) {
                        if (multi_target_keys.count(key)) continue;
                        mark_unlocked_guards_released(state, key);
                        invalidate_guards_for_mutex(state, expr_guards, key);
                        LockVal joined = orig;
                        joined.join_from(succ_locks[key]);
                        state.locks[key] = joined;
                    }

                    TryLockGuard try_guard;
                    try_guard.true_means_locked = true;
                    try_guard.is_int_result = true;
                    std::set<MutexKey> keys_with_guard_entry;
                    for (const GuardUpdate& gu : guard_updates) {
                        const bool is_multi_key = multi_target_keys.count(gu.key) > 0;
                        const LockVal& orig = orig_locks[gu.key];
                        const LockVal& succ = succ_locks[gu.key];
                        if (auto it = state.adopted_guards.find(gu.vd);
                            it != state.adopted_guards.end()) {
                            if (auto tit = it->second.targets.find(gu.key);
                                tit != it->second.targets.end() &&
                                tit->second.owner_path == gu.path) {
                                tit->second.bits =
                                    static_cast<uint8_t>(AdoptedGuard::Owns | gu.fail_bits);
                                if (!is_multi_key && key_arg_count[gu.key] == 1) {
                                    tit->second.has_branch_vals = true;
                                    tit->second.on_owns = succ;
                                    tit->second.on_not_owns = orig;
                                } else {
                                    tit->second.has_branch_vals = false;
                                }
                                if (!tit->second.wrapped_guards.empty()) {
                                    mark_wrapped_guards_try_acquired(
                                        state, gu.key, tit->second.wrapped_guards,
                                        tit->second.is_recursive, tit->second.is_shared, orig,
                                        !is_multi_key && key_arg_count[gu.key] == 1);
                                }
                            }
                        }
                        if (is_multi_key) continue;
                        try_guard.entries.push_back(TryLockEntry{
                            gu.key, key_is_rec[gu.key], succ, orig, gu.vd, gu.path,
                            AdoptedGuard::Owns, gu.fail_bits});
                        keys_with_guard_entry.insert(gu.key);
                    }
                    for (const auto& [key, orig] : orig_locks) {
                        if (multi_target_keys.count(key) || keys_with_guard_entry.count(key)) {
                            continue;
                        }
                        try_guard.entries.push_back(TryLockEntry{
                            key, key_is_rec[key], succ_locks[key], orig, nullptr,
                            GuardSubobjectPath{}, 0, 0});
                    }
                    if (!try_guard.entries.empty()) {
                        expr_guards[call] = std::move(try_guard);
                    }
                    if (!all_std_lockables) {
                        invalidate_escaped_ptrs(state);
                        invalidate_escaped_bool_guards(state);
                    }
                    return;
                } else if ((fname == "invoke" || fname == "invoke_r") && call->getNumArgs() >= 1) {
                    const SourceLocation call_loc =
                        override_loc.isValid() ? override_loc : call->getExprLoc();
                    const SourceRange call_range =
                        override_loc.isValid() ? override_range : call->getSourceRange();
                    auto unwrap_invoke_raw_recv = [](const Expr* arg) -> const Expr* {
                        while (arg) {
                            const Expr* stripped = strip_wrappers(arg);
                            if (!stripped) return arg;
                            if (const auto* call_arg = dyn_cast<CallExpr>(stripped)) {
                                if (const FunctionDecl* fn = call_arg->getDirectCallee();
                                    fn && fn->getIdentifier() &&
                                    is_in_std_namespace(fn->getDeclContext()) &&
                                    call_arg->getNumArgs() == 1) {
                                    const llvm::StringRef n = fn->getName();
                                    if (n == "ref" || n == "cref" || n == "move" ||
                                        n == "forward") {
                                        arg = call_arg->getArg(0);
                                        continue;
                                    }
                                }
                            }
                            break;
                        }
                        return arg;
                    };
                    auto unwrap_invoke_recv = [&](const Expr* arg) -> const Expr* {
                        const Expr* raw = unwrap_invoke_raw_recv(arg);
                        return raw ? strip_wrappers(raw) : nullptr;
                    };
                    if (call->getNumArgs() >= 2) {
                        if (const CXXMethodDecl* resolved_md =
                                resolve_definite_const_method(context, call->getArg(0))) {
                            const Expr* invoked_raw_recv = unwrap_invoke_raw_recv(call->getArg(1));
                            const Expr* invoked_recv =
                                invoked_raw_recv ? strip_wrappers(invoked_raw_recv) : nullptr;
                            llvm::StringRef mname;
                            MutexKey key;
                            bool is_rec = false;
                            if (resolve_mutex_method_on_receiver(
                                    context, resolved_md, invoked_recv, state, expr_mutex_ptrs,
                                    &mutated_ptrs, mname, key, is_rec)) {
                                apply_mutex_member_op(call, mname, std::move(key), is_rec, state,
                                                      expr_guards, diagnose, call_loc, call_range);
                                return;
                            }
                            if (is_unique_or_shared_lock_record(resolved_md->getParent())) {
                                const Expr* swap_arg =
                                    call->getNumArgs() >= 3 ? unwrap_invoke_recv(call->getArg(2))
                                                            : nullptr;
                                apply_guard_member_op(call, resolved_md, invoked_raw_recv, swap_arg,
                                                      state, expr_guards, expr_mutex_ptrs,
                                                      mutated_ptrs, diagnose, call_loc, call_range);
                                return;
                            }
                            if (resolved_md->getParent() && resolved_md->getParent()->isLambda() &&
                                resolved_md->getOverloadedOperator() == OO_Call) {
                                if (invoked_raw_recv) {
                                    apply_lambda_call_op_summary(
                                        resolved_md, invoked_raw_recv, call, state, expr_guards,
                                        mutated_ptrs, diagnose, call_loc, call_range);
                                }
                                apply_rvalue_ref_guard_args(call, callee, /*start_arg_idx=*/2,
                                                            state, expr_guards, mutated_ptrs);
                                invalidate_call_mutated_ptrs(call, state);
                                return;
                            }
                        }
                    }
                    const CXXMethodDecl* invoked_md = nullptr;
                    const Expr* invoked_recv = nullptr;
                    unsigned consumed_args = 0;
                    const Expr* raw_recv = unwrap_invoke_raw_recv(call->getArg(0));
                    const Expr* recv = raw_recv ? strip_wrappers(raw_recv) : nullptr;
                    if (recv) {
                        QualType rty = recv->getType().getNonReferenceType();
                        if (auto rw_inner =
                                get_std_template_first_type_arg(rty, "reference_wrapper")) {
                            rty = rw_inner->getNonReferenceType();
                        }
                        if (const CXXRecordDecl* rd = rty->getAsCXXRecordDecl();
                            rd && rd->isLambda()) {
                            consumed_args = 1;
                            invoked_md = resolve_invoked_record_call_op(context, call, rd);
                            invoked_recv = raw_recv;
                        }
                    }
                    if (consumed_args > 0) {
                        if (invoked_md && invoked_recv) {
                            apply_lambda_call_op_summary(invoked_md, invoked_recv, call, state,
                                                         expr_guards, mutated_ptrs, diagnose,
                                                         call_loc, call_range);
                        }
                        apply_rvalue_ref_guard_args(call, callee, consumed_args, state, expr_guards,
                                                    mutated_ptrs);
                        invalidate_call_mutated_ptrs(call, state);
                        return;
                    }
                }
            }
            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
                op && op->getOperator() == OO_Call && op->getNumArgs() >= 1) {
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee)) {
                    const SourceLocation call_loc =
                        override_loc.isValid() ? override_loc : op->getExprLoc();
                    const SourceRange call_range =
                        override_loc.isValid() ? override_range : op->getSourceRange();
                    apply_lambda_call_op_summary(md, op->getArg(0), op, state, expr_guards,
                                                 mutated_ptrs, diagnose, call_loc, call_range);
                }
            }
            apply_rvalue_ref_guard_args(call, callee, /*start_arg_idx=*/0, state, expr_guards,
                                        mutated_ptrs);
            invalidate_call_mutated_ptrs(call, state);
            return;
        }

        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(s)) {
            for (const Expr* elem : plie->getInitExprs()) {
                if (elem) eval_child(elem);
            }
            if (plie->getType()->isArrayType()) {
                if (const Expr* filler = plie->getArrayFiller()) {
                    const auto* cat = context.getAsConstantArrayType(plie->getType());
                    const uint64_t total_elems = cat ? cat->getSize().getZExtValue() : 0;
                    const uint64_t remaining = (total_elems > plie->getInitExprs().size())
                                                   ? (total_elems - plie->getInitExprs().size())
                                                   : 0;
                    const uint64_t eval_count = std::min<uint64_t>(remaining, 2);
                    for (uint64_t i = 0; i < eval_count; ++i) {
                        eval_child(filler);
                    }
                }
            }
            if (const RecordDecl* rd = plie->getType()->getAsRecordDecl()) {
                const llvm::ArrayRef<Expr*> inits = plie->getInitExprs();
                unsigned idx = 0;
                if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                    idx += cxx_rd->getNumBases();
                }
                for (const FieldDecl* fd : rd->fields()) {
                    if (fd->isUnnamedBitField()) continue;
                    if (idx >= inits.size()) break;
                    const QualType fty = fd->getType();
                    if (fty->isReferenceType() &&
                        !fty.getNonReferenceType().isConstQualified()) {
                        escape_bool_guard_expr(inits[idx], state, /*erase_now=*/false);
                        if (const VarDecl* ptr_vd = resolve_local_mutex_ptr_var(inits[idx])) {
                            state.escaped_ptrs.insert(ptr_vd);
                        }
                    }
                    ++idx;
                }
            }
            return;
        }

        if (const auto* ile = dyn_cast<InitListExpr>(s)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (sem) {
                for (const Expr* elem : sem->inits()) {
                    if (elem) eval_child(elem);
                }
                if (sem->getType()->isArrayType() && sem->hasArrayFiller()) {
                    if (const Expr* filler = sem->getArrayFiller()) {
                        const auto* cat = context.getAsConstantArrayType(sem->getType());
                        const uint64_t total_elems = cat ? cat->getSize().getZExtValue() : 0;
                        const uint64_t remaining = (total_elems > sem->getNumInits())
                                                       ? (total_elems - sem->getNumInits())
                                                       : 0;
                        const uint64_t eval_count = std::min<uint64_t>(remaining, 2);
                        for (uint64_t i = 0; i < eval_count; ++i) {
                            eval_child(filler);
                        }
                    }
                }
                if (const RecordDecl* rd = sem->getType()->getAsRecordDecl()) {
                    unsigned idx = 0;
                    if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                        idx += cxx_rd->getNumBases();
                    }
                    for (const FieldDecl* fd : rd->fields()) {
                        if (fd->isUnnamedBitField()) continue;
                        if (idx >= sem->getNumInits()) break;
                        const QualType fty = fd->getType();
                        if (fty->isReferenceType() &&
                            !fty.getNonReferenceType().isConstQualified()) {
                            escape_bool_guard_expr(sem->getInit(idx), state, /*erase_now=*/false);
                            if (const VarDecl* ptr_vd =
                                    resolve_local_mutex_ptr_var(sem->getInit(idx))) {
                                state.escaped_ptrs.insert(ptr_vd);
                            }
                        }
                        ++idx;
                    }
                }
                return;
            }
        }

        // Handle ReturnStmt: evaluate return value; leak checks run after block dtors.
        if (const auto* ret = dyn_cast<ReturnStmt>(s)) {
            if (const Expr* rv = ret->getRetValue()) {
                eval_child(rv);
            }
            return;
        }

        // Generic recursion into child statements not emitted separately in CFG.
        for (const Stmt* child : s->children()) {
            if (child) {
                eval_child(child);
            }
        }
    }

    static void refine_mutex_edge(
        const CFGBlock* block,
        unsigned succ_idx,
        MutexCfgState& edge_state,
        const llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        const llvm::DenseMap<const CXXBindTemporaryExpr*,
                             llvm::SmallVector<const CXXBindTemporaryExpr*, 2>>&
            mutually_exclusive_btes) {
        if (block->getTerminator().isTemporaryDtorsBranch()) {
            if (const auto* bte =
                    dyn_cast_or_null<CXXBindTemporaryExpr>(block->getTerminatorStmt())) {
                if (succ_idx == 0) {
                    if (auto it = mutually_exclusive_btes.find(bte);
                        it != mutually_exclusive_btes.end()) {
                        for (const CXXBindTemporaryExpr* other_bte : it->second) {
                            discard_unconstructed_temp_guard(edge_state, other_bte);
                        }
                    }
                    if (auto it = edge_state.temp_guards.find(bte);
                        it != edge_state.temp_guards.end()) {
                        for (const auto& [src, amg] : it->second.moved_from_guards) {
                            edge_state.adopted_guards.erase(src);
                        }
                    }
                } else if (succ_idx == 1) {
                    discard_unconstructed_temp_guard(edge_state, bte);
                }
            }
            return;
        }

        const Stmt* term = block->getTerminatorStmt();
        if (!term || succ_idx > 1) return;
        const bool is_two_way = isa<IfStmt>(term) || isa<WhileStmt>(term) || isa<ForStmt>(term) ||
                                isa<DoStmt>(term) || isa<ConditionalOperator>(term) ||
                                (isa<BinaryOperator>(term) &&
                                 cast<BinaryOperator>(term)->isLogicalOp());
        if (!is_two_way) return;
        const Expr* cond = dyn_cast_or_null<Expr>(block->getTerminatorCondition());
        if (!cond) return;

        TryLockGuard guard;
        if (!extract_try_lock_guard(cond, edge_state, expr_guards, guard)) return;
        const bool branch_is_true = (succ_idx == 0);
        const bool locked_on_branch = (branch_is_true == guard.true_means_locked);
        for (const TryLockEntry& entry : guard.entries) {
            edge_state.locks[entry.key] = locked_on_branch ? entry.on_success : entry.on_failure;
            if (entry.guard_var) {
                if (auto it = edge_state.adopted_guards.find(entry.guard_var);
                    it != edge_state.adopted_guards.end()) {
                    if (auto tit = it->second.targets.find(entry.key);
                        tit != it->second.targets.end() &&
                        tit->second.owner_path == entry.guard_path) {
                        const uint8_t new_bits = locked_on_branch ? entry.guard_bits_on_success
                                                                  : entry.guard_bits_on_failure;
                        if (new_bits == 0) {
                            it->second.targets.erase(tit);
                            if (it->second.targets.empty()) {
                                edge_state.adopted_guards.erase(it);
                            }
                        } else {
                            tit->second.bits = new_bits;
                            tit->second.has_branch_vals = false;
                            if (new_bits == AdoptedGuard::Owns) {
                                tit->second.may_be_disassociated = false;
                            }
                            if (!tit->second.wrapped_guards.empty()) {
                                if (new_bits == AdoptedGuard::Owns) {
                                    mark_wrapped_guards_acquired(edge_state, entry.key,
                                                                 tit->second.wrapped_guards,
                                                                 /*is_multi_target=*/false);
                                } else if (new_bits == AdoptedGuard::UnlockedByGuard) {
                                    mark_wrapped_guards_unlocked(edge_state, entry.key,
                                                                 tit->second.wrapped_guards,
                                                                 /*may_be_released=*/false);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    static const ReturnStmt* find_return_stmt(const CFGBlock* b) {
        if (!b) return nullptr;
        for (auto it = b->rbegin(); it != b->rend(); ++it) {
            if (const auto cs = it->getAs<CFGStmt>()) {
                if (const auto* ret = dyn_cast<ReturnStmt>(cs->getStmt())) {
                    return ret;
                }
            }
        }
        return nullptr;
    }

    void eval_mutex_cfg_elem(
        const CFGElement& elem,
        MutexCfgState& cur,
        llvm::DenseMap<const CallExpr*, TryLockGuard>& expr_guards,
        llvm::DenseMap<const CallExpr*, AdoptedMutex>& expr_mutex_ptrs,
        const llvm::DenseSet<const CXXConstructExpr*>& var_init_ctors,
        const GuardExprOwnerMaps& owner_maps,
        const llvm::DenseSet<const CXXBindTemporaryExpr*>& cfg_temp_dtors,
        const llvm::DenseMap<const CXXBindTemporaryExpr*,
                             llvm::SmallVector<const ExprWithCleanups*, 2>>& bte_to_ewcs,
        const llvm::DenseMap<const ExprWithCleanups*, llvm::DenseSet<const Stmt*>>&
            ewc_related_stmts,
        const llvm::DenseSet<const VarDecl*>& mutated_ptrs,
        bool diagnose,
        const llvm::DenseSet<const Stmt*>& cfg_stmts) {
        if (const auto cs = elem.getAs<CFGStmt>()) {
            const Stmt* st = cs->getStmt();
            if (!cur.temp_guards.empty()) {
                llvm::SmallVector<const CXXBindTemporaryExpr*, 4> expired;
                for (const auto& [bte, tg] : cur.temp_guards) {
                    if (auto bit = bte_to_ewcs.find(bte);
                        bit != bte_to_ewcs.end() && !bit->second.empty()) {
                        bool still_in_scope = false;
                        for (const ExprWithCleanups* ewc : bit->second) {
                            auto eit = ewc_related_stmts.find(ewc);
                            if (eit != ewc_related_stmts.end() && eit->second.count(st)) {
                                still_in_scope = true;
                                break;
                            }
                        }
                        if (!still_in_scope) {
                            expired.push_back(bte);
                        }
                    }
                }
                for (const CXXBindTemporaryExpr* bte : expired) {
                    discard_unconstructed_temp_guard(cur, bte);
                }
            }
            eval_mutex_stmt(st, cur, expr_guards, expr_mutex_ptrs, var_init_ctors, owner_maps,
                            cfg_temp_dtors, mutated_ptrs, diagnose, cfg_stmts, true);
        } else if (const auto init_elem = elem.getAs<CFGInitializer>()) {
            if (const CXXCtorInitializer* ci = init_elem->getInitializer()) {
                if (const Expr* init_expr = ci->getInit()) {
                    eval_mutex_stmt(init_expr, cur, expr_guards, expr_mutex_ptrs, var_init_ctors,
                                    owner_maps, cfg_temp_dtors, mutated_ptrs, diagnose, cfg_stmts,
                                    false);
                    if (const FieldDecl* fd = ci->getMember()) {
                        const FieldDecl* canon = fd->getCanonicalDecl();
                        TryLockGuard guard;
                        if (extract_try_lock_guard(
                                init_expr, cur, expr_guards, guard,
                                !fd->getType().getNonReferenceType()->isBooleanType())) {
                            cur.field_bool_guards[canon] = std::move(guard);
                        } else {
                            cur.field_bool_guards.erase(canon);
                        }
                    }
                }
            }
        } else if (const auto tdtor = elem.getAs<CFGTemporaryDtor>()) {
            eval_mutex_temp_dtor(tdtor->getBindTemporaryExpr(), cur, expr_guards);
        } else if (const auto dtor = elem.getAs<CFGAutomaticObjDtor>()) {
            eval_mutex_dtor(dtor->getVarDecl(), cur, expr_guards);
        }
    }

    void analyze_mutex_cfg(const FunctionDecl* fn) {
        if (!fn || !fn->doesThisDeclarationHaveABody() || fn->isDependentContext() ||
            fn->isConsteval()) {
            return;
        }
        if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
            if (is_std_lock_guard_record(md->getParent())) return;
        }
        if (!analyzed_cfg_fns.insert(fn).second) return;
        Stmt* body = fn->getBody();
        if (!body) return;
        if (!safecpp_plugin::is_in_scope(context, checkout, fn->getLocation())) return;

        MutexOpDetector detector(context);
        if (const auto* ctor_fn = dyn_cast<CXXConstructorDecl>(fn)) {
            for (const CXXCtorInitializer* ci : ctor_fn->inits()) {
                if (ci && ci->getInit()) {
                    detector.TraverseStmt(const_cast<Expr*>(ci->getInit()));
                }
            }
        }
        detector.TraverseStmt(body);
        if (!detector.has_mutex_op()) return;
        const llvm::DenseSet<const VarDecl*>& mutated_ptrs = detector.get_mutated_ptrs();

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.AddLifetime = false;
        opts.AddInitializers = isa<CXXConstructorDecl>(fn);

        const std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, body, &context, opts);
        if (!cfg) return;
        const unsigned num_blocks = cfg->getNumBlockIDs();
        if (num_blocks == 0 || num_blocks > 4096) return;

        // Compute reachable blocks from CFG entry (pruning compile-time-only
        // `if consteval` branches).
        llvm::BitVector reachable(num_blocks, false);
        llvm::SmallVector<const CFGBlock*, 64> stack;
        stack.push_back(&cfg->getEntry());
        reachable.set(cfg->getEntry().getBlockID());
        while (!stack.empty()) {
            const CFGBlock* b = stack.pop_back_val();
            const auto* consteval_if = dyn_cast_or_null<IfStmt>(b->getTerminatorStmt());
            const bool skip_consteval = consteval_if && consteval_if->isConsteval();
            const unsigned active_idx =
                (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;
            unsigned succ_idx = 0;
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                if (skip_consteval && succ_idx != active_idx) {
                    ++succ_idx;
                    continue;
                }
                const CFGBlock* s = succ.getReachableBlock();
                if (s && !reachable.test(s->getBlockID())) {
                    reachable.set(s->getBlockID());
                    stack.push_back(s);
                }
                ++succ_idx;
            }
        }

        llvm::DenseSet<const Stmt*> cfg_stmts;
        llvm::DenseSet<const CXXConstructExpr*> var_init_ctors;
        llvm::DenseSet<const CXXBindTemporaryExpr*> cfg_temp_dtors;
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            for (const CFGElement& elem : *b) {
                if (const auto cs = elem.getAs<CFGStmt>()) {
                    const Stmt* st = cs->getStmt();
                    cfg_stmts.insert(st);
                    if (const auto* ds = dyn_cast<DeclStmt>(st)) {
                        for (const Decl* d : ds->decls()) {
                            if (const auto* vd = dyn_cast<VarDecl>(d);
                                vd && vd->getInit() && is_local_auto_guard(vd)) {
                                unwrap_lock_guard_init_ctor(vd->getInit(), &var_init_ctors);
                            }
                        }
                    } else if (const ResolvedAssignCall assign =
                                   resolve_overloaded_assign_call(&context, st);
                               assign.call &&
                               is_unique_or_shared_lock_record(assign.lhs_record)) {
                        unwrap_lock_guard_init_ctor(assign.rhs, &var_init_ctors);
                    }
                } else if (const auto tdtor = elem.getAs<CFGTemporaryDtor>()) {
                    if (const CXXBindTemporaryExpr* bte = tdtor->getBindTemporaryExpr()) {
                        cfg_temp_dtors.insert(bte);
                    }
                }
            }
        }

        GuardExprOwnerMaps owner_maps;
        llvm::DenseMap<const CXXBindTemporaryExpr*,
                       llvm::SmallVector<const CXXBindTemporaryExpr*, 2>>
            mutually_exclusive_btes;
        llvm::DenseMap<const CXXBindTemporaryExpr*, llvm::SmallVector<const ExprWithCleanups*, 2>>
            bte_to_ewc;
        llvm::DenseMap<const ExprWithCleanups*, llvm::DenseSet<const Stmt*>> ewc_related_stmts;

        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            for (const CFGElement& elem : *b) {
                const auto cs = elem.getAs<CFGStmt>();
                if (!cs) continue;
                const auto* ds = dyn_cast<DeclStmt>(cs->getStmt());
                if (!ds) continue;
                for (const Decl* d : ds->decls()) {
                    const auto* vd = dyn_cast<VarDecl>(d);
                    if (!vd || !vd->getInit() || !is_local_auto_owner(context, vd)) continue;
                    const CXXRecordDecl* vrd =
                        vd->getType().getNonReferenceType()->getAsCXXRecordDecl();
                    if (is_std_lock_guard_record(vrd) &&
                        unwrap_lock_guard_init_ctor(vd->getInit()) != nullptr) {
                        continue;
                    }
                    collect_owned_guard_ctors_impl(
                        vd->getInit(), vd->getCanonicalDecl(), GuardSubobjectPath{}, nullptr,
                        cfg_temp_dtors, mutated_ptrs, var_init_ctors, owner_maps,
                        /*record_die=*/true, /*depth=*/0);
                }
            }
        }

        if (!cfg_temp_dtors.empty()) {
            for (const CXXBindTemporaryExpr* bte : cfg_temp_dtors) {
                const Expr* sub = bte->getSubExpr();
                while (sub) {
                    if (const auto* p = dyn_cast<ParenExpr>(sub)) {
                        sub = p->getSubExpr();
                    } else if (const auto* ice = dyn_cast<ImplicitCastExpr>(sub)) {
                        sub = ice->getSubExpr();
                    } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(sub)) {
                        sub = fce->getSubExpr();
                    } else {
                        break;
                    }
                }
                if (const auto* ctor = dyn_cast_or_null<CXXConstructExpr>(sub)) {
                    owner_maps.ctor_to_temp_bte[ctor] = TempGuardTarget{bte, GuardSubobjectPath{}};
                } else if (const auto* call = dyn_cast_or_null<CallExpr>(sub);
                           call && is_std_exchange_call(call)) {
                    owner_maps.call_to_temp_bte[call] = TempGuardTarget{bte, GuardSubobjectPath{}};
                }
                collect_owned_guard_ctors_impl(
                    bte->getSubExpr(), nullptr, GuardSubobjectPath{}, bte, cfg_temp_dtors,
                    mutated_ptrs, var_init_ctors, owner_maps, /*record_die=*/true, /*depth=*/0);
            }

            // Collect enclosing ExprWithCleanups and ConditionalOperator sibling
            // mutual-exclusivity for tracked temporary dtors.
            struct TempScopeCollector {
                const llvm::DenseSet<const CXXBindTemporaryExpr*>& tracked;
                llvm::DenseMap<const CXXBindTemporaryExpr*,
                               llvm::SmallVector<const CXXBindTemporaryExpr*, 2>>& excl;
                llvm::DenseMap<const CXXBindTemporaryExpr*,
                               llvm::SmallVector<const ExprWithCleanups*, 2>>& bte_ewc;
                llvm::DenseMap<const ExprWithCleanups*, llvm::DenseSet<const Stmt*>>& ewc_stmts;
                llvm::SmallVector<const Stmt*, 32> ancestors;
                llvm::SmallVector<const ExprWithCleanups*, 8> active_ewcs;
                llvm::SmallPtrSet<const VarDecl*, 8> active_default_args;
                llvm::SmallPtrSet<const FieldDecl*, 8> active_default_inits;

                void collect_btes(const Stmt* s,
                                  llvm::SmallVectorImpl<const CXXBindTemporaryExpr*>& out) {
                    if (!s || isa<LambdaExpr>(s)) return;
                    if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
                        if (const Expr* sub = dae->getExpr()) {
                            const ParmVarDecl* param = dae->getParam();
                            if (!param ||
                                active_default_args.insert(param->getCanonicalDecl()).second) {
                                collect_btes(sub, out);
                                if (param) active_default_args.erase(param->getCanonicalDecl());
                            }
                        }
                        return;
                    }
                    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
                        if (const Expr* sub = die->getExpr()) {
                            const FieldDecl* fd = die->getField();
                            if (!fd ||
                                active_default_inits.insert(fd->getCanonicalDecl()).second) {
                                collect_btes(sub, out);
                                if (fd) active_default_inits.erase(fd->getCanonicalDecl());
                            }
                        }
                        return;
                    }
                    if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(s)) {
                        if (tracked.count(bte)) out.push_back(bte);
                    }
                    for (const Stmt* ch : s->children()) {
                        if (ch) collect_btes(ch, out);
                    }
                }

                void walk(const Stmt* s) {
                    if (!s) return;
                    if (const auto* le = dyn_cast<LambdaExpr>(s)) {
                        ancestors.push_back(s);
                        for (const ExprWithCleanups* cur_ewc : active_ewcs) {
                            ewc_stmts[cur_ewc].insert(s);
                        }
                        for (const Expr* init : le->capture_inits()) {
                            if (init) walk(init);
                        }
                        ancestors.pop_back();
                        return;
                    }
                    ancestors.push_back(s);
                    const auto* ewc = dyn_cast<ExprWithCleanups>(s);
                    if (ewc) {
                        active_ewcs.push_back(ewc);
                        auto& related = ewc_stmts[ewc];
                        for (const Stmt* anc : ancestors) related.insert(anc);
                    }
                    for (const ExprWithCleanups* cur_ewc : active_ewcs) {
                        ewc_stmts[cur_ewc].insert(s);
                    }
                    if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
                        if (const Expr* sub = dae->getExpr()) {
                            const ParmVarDecl* param = dae->getParam();
                            if (!param ||
                                active_default_args.insert(param->getCanonicalDecl()).second) {
                                walk(sub);
                                if (param) active_default_args.erase(param->getCanonicalDecl());
                            }
                        }
                        if (ewc) active_ewcs.pop_back();
                        ancestors.pop_back();
                        return;
                    }
                    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
                        if (const Expr* sub = die->getExpr()) {
                            const FieldDecl* fd = die->getField();
                            if (!fd ||
                                active_default_inits.insert(fd->getCanonicalDecl()).second) {
                                walk(sub);
                                if (fd) active_default_inits.erase(fd->getCanonicalDecl());
                            }
                        }
                        if (ewc) active_ewcs.pop_back();
                        ancestors.pop_back();
                        return;
                    }
                    if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(s)) {
                        if (tracked.count(bte) && !active_ewcs.empty()) {
                            auto& vec = bte_ewc[bte];
                            if (std::find(vec.begin(), vec.end(), active_ewcs.back()) ==
                                vec.end()) {
                                vec.push_back(active_ewcs.back());
                            }
                        }
                    }
                    if (const auto* co = dyn_cast<ConditionalOperator>(s)) {
                        llvm::SmallVector<const CXXBindTemporaryExpr*, 2> t_btes;
                        llvm::SmallVector<const CXXBindTemporaryExpr*, 2> f_btes;
                        collect_btes(co->getTrueExpr(), t_btes);
                        collect_btes(co->getFalseExpr(), f_btes);
                        for (const CXXBindTemporaryExpr* t : t_btes) {
                            for (const CXXBindTemporaryExpr* f : f_btes) {
                                if (t == f) continue;
                                excl[t].push_back(f);
                                excl[f].push_back(t);
                            }
                        }
                    }
                    for (const Stmt* ch : s->children()) {
                        if (ch) walk(ch);
                    }
                    if (ewc) active_ewcs.pop_back();
                    ancestors.pop_back();
                }
            };
            TempScopeCollector collector{cfg_temp_dtors, mutually_exclusive_btes, bte_to_ewc,
                                         ewc_related_stmts};
            if (const auto* ctor_fn = dyn_cast<CXXConstructorDecl>(fn)) {
                for (const CXXCtorInitializer* ci : ctor_fn->inits()) {
                    if (ci && ci->getInit()) {
                        collector.walk(ci->getInit());
                    }
                }
            }
            collector.walk(body);
        }

        std::vector<MutexCfgState> in_states(num_blocks);
        const unsigned entry_bid = cfg->getEntry().getBlockID();
        in_states[entry_bid].initialized = true;
        for (const ParmVarDecl* param : fn->parameters()) {
            if (!param) continue;
            if (param->getType()->isLValueReferenceType() &&
                !param->getType().getNonReferenceType().isConstQualified()) {
                bool is_rec = false;
                if (is_std_mutex_ptr_type(param->getType(), is_rec)) {
                    in_states[entry_bid].escaped_ptrs.insert(param->getCanonicalDecl());
                } else {
                    in_states[entry_bid].escaped_bool_guards.insert(param->getCanonicalDecl());
                }
            }
        }

        llvm::BitVector in_worklist(num_blocks, false);
        std::deque<const CFGBlock*> worklist;
        worklist.push_back(&cfg->getEntry());
        in_worklist.set(entry_bid);

        const unsigned max_steps = num_blocks * 128 + 256;
        unsigned steps = 0;
        while (!worklist.empty() && steps < max_steps) {
            ++steps;
            const CFGBlock* b = worklist.front();
            worklist.pop_front();
            const unsigned bid = b->getBlockID();
            in_worklist.reset(bid);
            if (!in_states[bid].initialized) continue;

            MutexCfgState cur = in_states[bid];
            llvm::DenseMap<const CallExpr*, TryLockGuard> expr_guards;
            llvm::DenseMap<const CallExpr*, AdoptedMutex> expr_mutex_ptrs;
            for (const CFGElement& elem : *b) {
                eval_mutex_cfg_elem(elem, cur, expr_guards, expr_mutex_ptrs, var_init_ctors,
                                    owner_maps, cfg_temp_dtors, bte_to_ewc, ewc_related_stmts,
                                    mutated_ptrs, /*diagnose=*/false, cfg_stmts);
            }
            if (const Stmt* tc = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(tc)) {
                    eval_mutex_stmt(tc, cur, expr_guards, expr_mutex_ptrs, var_init_ctors,
                                    owner_maps, cfg_temp_dtors, mutated_ptrs, /*diagnose=*/false,
                                    cfg_stmts, true);
                }
            }

            if (!b->hasNoReturnElement()) {
                const auto* consteval_if = dyn_cast_or_null<IfStmt>(b->getTerminatorStmt());
                const bool skip_consteval = consteval_if && consteval_if->isConsteval();
                const unsigned active_idx =
                    (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;
                unsigned succ_idx = 0;
                for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                    if (skip_consteval && succ_idx != active_idx) {
                        ++succ_idx;
                        continue;
                    }
                    const CFGBlock* s = succ.getReachableBlock();
                    if (s && reachable.test(s->getBlockID())) {
                        MutexCfgState edge = cur;
                        refine_mutex_edge(b, succ_idx, edge, expr_guards, mutually_exclusive_btes);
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

        // Diagnostic pass over converged states.
        const CFGBlock* exit_block = &cfg->getExit();
        for (const CFGBlock* b : *cfg) {
            if (!b || b == exit_block || !reachable.test(b->getBlockID())) continue;
            if (!in_states[b->getBlockID()].initialized) continue;

            MutexCfgState cur = in_states[b->getBlockID()];
            llvm::DenseMap<const CallExpr*, TryLockGuard> expr_guards;
            llvm::DenseMap<const CallExpr*, AdoptedMutex> expr_mutex_ptrs;
            for (const CFGElement& elem : *b) {
                eval_mutex_cfg_elem(elem, cur, expr_guards, expr_mutex_ptrs, var_init_ctors,
                                    owner_maps, cfg_temp_dtors, bte_to_ewc, ewc_related_stmts,
                                    mutated_ptrs, /*diagnose=*/true, cfg_stmts);
            }
            if (const Stmt* tc = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(tc)) {
                    eval_mutex_stmt(tc, cur, expr_guards, expr_mutex_ptrs, var_init_ctors,
                                    owner_maps, cfg_temp_dtors, mutated_ptrs, /*diagnose=*/true,
                                    cfg_stmts, true);
                }
            }

            // Check normal exits (both ReturnStmt and fallthrough) after all block
            // automatic destructors have run, applying edge refinement for branches.
            if (!b->hasNoReturnElement()) {
                const ReturnStmt* ret = find_return_stmt(b);
                const auto* consteval_if = dyn_cast_or_null<IfStmt>(b->getTerminatorStmt());
                const bool skip_consteval = consteval_if && consteval_if->isConsteval();
                const unsigned active_idx =
                    (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;
                unsigned succ_idx = 0;
                for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                    if (skip_consteval && succ_idx != active_idx) {
                        ++succ_idx;
                        continue;
                    }
                    if (succ.getReachableBlock() == exit_block) {
                        MutexCfgState edge = cur;
                        refine_mutex_edge(b, succ_idx, edge, expr_guards, mutually_exclusive_btes);
                        llvm::SmallVector<const CXXBindTemporaryExpr*, 4> remaining_temps;
                        for (const auto& [bte, tg] : edge.temp_guards) {
                            remaining_temps.push_back(bte);
                        }
                        for (const CXXBindTemporaryExpr* bte : remaining_temps) {
                            discard_unconstructed_temp_guard(edge, bte);
                        }
                        for (const auto& [k, v] : edge.locks) {
                            if (v.may_be_locked()) {
                                if (ret) {
                                    report(ret->getBeginLoc(), ret->getSourceRange(),
                                           DiagKind::MutexLeak, kDiagMutexLeak);
                                } else {
                                    report(body->getEndLoc(),
                                           SourceRange(body->getEndLoc(), body->getEndLoc()),
                                           DiagKind::MutexLeak, kDiagMutexLeak);
                                }
                            }
                        }
                    }
                    ++succ_idx;
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Check (a.2) implementation: CFG reaching-constructions for std::thread::detach()
    // -----------------------------------------------------------------------

    void eval_thread_stmt(const Stmt* s,
                          ThreadCfgState& state,
                          const llvm::DenseSet<const CXXConstructExpr*>& handled_ctors,
                          bool collect,
                          const llvm::DenseSet<const Stmt*>& cfg_stmts,
                          const llvm::DenseSet<const Stmt*>& unevaluated_stmts,
                          bool is_top,
                          unsigned default_depth = 0) {
        if (!s) return;
        if (unevaluated_stmts.count(s)) return;
        if (!is_top && cfg_stmts.count(s)) return;
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
            if (default_depth <= 8) {
                if (const Expr* sub = die->getExpr()) {
                    eval_thread_stmt(sub, state, handled_ctors, collect, cfg_stmts,
                                     unevaluated_stmts, false, default_depth + 1);
                }
            }
            return;
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            if (default_depth <= 8) {
                if (const Expr* sub = dae->getExpr()) {
                    eval_thread_stmt(sub, state, handled_ctors, collect, cfg_stmts,
                                     unevaluated_stmts, false, default_depth + 1);
                }
            }
            return;
        }
        if (const auto* le = dyn_cast<LambdaExpr>(s)) {
            for (const Expr* init : le->capture_inits()) {
                if (init) {
                    eval_thread_stmt(init, state, handled_ctors, collect, cfg_stmts,
                                     unevaluated_stmts, false);
                }
            }
            return;
        }
        if (isa<UnaryExprOrTypeTraitExpr>(s) || isa<CXXNoexceptExpr>(s) ||
            isa<RequiresExpr>(s)) {
            return;
        }
        if (const auto* te = dyn_cast<CXXTypeidExpr>(s)) {
            if (!te->isPotentiallyEvaluated() || te->isTypeOperand()) return;
            eval_thread_stmt(te->getExprOperand(), state, handled_ctors, collect, cfg_stmts,
                             unevaluated_stmts, false);
            return;
        }

        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
            for (const Decl* d : ds->decls()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) continue;
                const Expr* init = vd->getInit();
                if (init) {
                    eval_thread_stmt(init, state, handled_ctors, collect, cfg_stmts,
                                     unevaluated_stmts, false);
                }
                if (vd->getType()->isReferenceType()) continue;
                if (is_std_thread_type(vd->getType())) {
                    ThreadSlotKey key;
                    key.base_var = vd->getCanonicalDecl();
                    if (!init) {
                        state.var_ctors.erase(key);
                        continue;
                    }
                    ThreadRhsInfo rhs;
                    extract_thread_rhs(context, init, state, rhs);
                    for (const ThreadSlotKey& moved : rhs.definite_keys) {
                        state.var_ctors.erase(moved);
                    }
                    if (!rhs.ctors.empty()) {
                        state.var_ctors[key] = std::move(rhs.ctors);
                    } else {
                        state.var_ctors.erase(key);
                    }
                } else if (init) {
                    // Handle aggregate, C-array, and std::array initialization of
                    // objects containing std::thread / std::jthread subobjects.
                    llvm::SmallVector<ThreadSlotKey::PathStep, 4> root_path;
                    for_each_thread_subobject_init(
                        init, root_path,
                        [&](const llvm::SmallVectorImpl<ThreadSlotKey::PathStep>& rpath,
                            const Expr* elem_init) {
                            ThreadSlotKey fkey;
                            fkey.base_var = vd->getCanonicalDecl();
                            fkey.path.assign(rpath.rbegin(), rpath.rend());
                            ThreadRhsInfo rhs;
                            extract_thread_rhs(context, elem_init, state, rhs);
                            for (const ThreadSlotKey& moved : rhs.definite_keys) {
                                state.var_ctors.erase(moved);
                            }
                            if (!rhs.ctors.empty()) {
                                state.var_ctors[fkey] = std::move(rhs.ctors);
                            } else {
                                state.var_ctors.erase(fkey);
                            }
                        });
                }
            }
            return;
        }

        if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&context, s);
            assign.call && is_std_thread_record(assign.lhs_record)) {
            if (assign.is_invoke) {
                eval_thread_stmt(assign.call->getCallee(), state, handled_ctors, collect, cfg_stmts,
                                 unevaluated_stmts, false);
                for (const Expr* a : assign.call->arguments()) {
                    eval_thread_stmt(a, state, handled_ctors, collect, cfg_stmts, unevaluated_stmts,
                                     false);
                }
            } else if (const auto* mce = dyn_cast<CXXMemberCallExpr>(assign.call)) {
                eval_thread_stmt(assign.lhs, state, handled_ctors, collect, cfg_stmts,
                                 unevaluated_stmts, false);
                if (!mce->getMethodDecl()) {
                    if (const auto* bo =
                            dyn_cast_or_null<BinaryOperator>(strip_wrappers(mce->getCallee()));
                        bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
                        eval_thread_stmt(bo->getRHS(), state, handled_ctors, collect, cfg_stmts,
                                         unevaluated_stmts, false);
                    }
                }
                eval_thread_stmt(assign.rhs, state, handled_ctors, collect, cfg_stmts,
                                 unevaluated_stmts, false);
            } else {
                eval_thread_stmt(assign.rhs, state, handled_ctors, collect, cfg_stmts,
                                 unevaluated_stmts, false);
                eval_thread_stmt(assign.lhs, state, handled_ctors, collect, cfg_stmts,
                                 unevaluated_stmts, false);
            }
            ThreadSlotKey lhs_key = extract_thread_lhs_key(context, assign.lhs);
            ThreadRhsInfo rhs;
            extract_thread_rhs(context, assign.rhs, state, rhs);
            for (const ThreadSlotKey& moved : rhs.definite_keys) {
                state.var_ctors.erase(moved);
            }
            if (lhs_key.is_valid()) {
                if (lhs_key.is_exact()) {
                    if (!rhs.ctors.empty()) {
                        state.var_ctors[lhs_key] = std::move(rhs.ctors);
                    } else {
                        state.var_ctors.erase(lhs_key);
                    }
                } else if (!rhs.ctors.empty()) {
                    auto& dst = state.var_ctors[lhs_key];
                    for (const CXXConstructExpr* c : rhs.ctors) {
                        dst.insert(c);
                    }
                }
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            for (const Expr* a : ctor->arguments()) {
                eval_thread_stmt(a, state, handled_ctors, collect, cfg_stmts, unevaluated_stmts,
                                 false);
            }
            if (handled_ctors.count(ctor)) return;
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (cd && cd->isMoveConstructor() &&
                is_std_thread_record(cd->getParent()) && ctor->getNumArgs() == 1) {
                ThreadRhsInfo rhs;
                extract_thread_rhs(context, ctor->getArg(0), state, rhs);
                for (const ThreadSlotKey& moved : rhs.definite_keys) {
                    state.var_ctors.erase(moved);
                }
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(s)) {
            if (const auto* mce = dyn_cast<CXXMemberCallExpr>(call)) {
                if (const Expr* obj = get_member_call_receiver(mce)) {
                    eval_thread_stmt(obj, state, handled_ctors, collect, cfg_stmts,
                                     unevaluated_stmts, false);
                }
                if (const auto* bo = dyn_cast_or_null<BinaryOperator>(
                        strip_wrappers(mce->getCallee()));
                    bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
                    eval_thread_stmt(bo->getRHS(), state, handled_ctors, collect, cfg_stmts,
                                     unevaluated_stmts, false);
                }
            } else {
                eval_thread_stmt(call->getCallee(), state, handled_ctors, collect, cfg_stmts,
                                 unevaluated_stmts, false);
            }
            for (const Expr* a : call->arguments()) {
                eval_thread_stmt(a, state, handled_ctors, collect, cfg_stmts, unevaluated_stmts,
                                 false);
            }
            const ResolvedThreadMemberCall resolved =
                resolve_std_thread_member_call(context, call);
            if (resolved.method && resolved.receiver) {
                const llvm::StringRef name = resolved.method->getName();
                if (name == "detach") {
                    ThreadRhsInfo obj;
                    extract_thread_rhs(context, resolved.receiver, state, obj);
                    if (collect) {
                        for (const CXXConstructExpr* c : obj.ctors) {
                            detached_thread_ctors.insert(c);
                        }
                    }
                    for (const ThreadSlotKey& k : obj.definite_keys) {
                        state.var_ctors.erase(k);
                    }
                } else if (name == "join") {
                    ThreadRhsInfo obj;
                    extract_thread_rhs(context, resolved.receiver, state, obj);
                    for (const ThreadSlotKey& k : obj.definite_keys) {
                        state.var_ctors.erase(k);
                    }
                } else if (name == "swap" && resolved.swap_arg) {
                    ThreadSlotKey k1 = extract_thread_lhs_key(context, resolved.receiver);
                    ThreadSlotKey k2 = extract_thread_lhs_key(context, resolved.swap_arg);
                    swap_thread_keys(state, k1, k2);
                }
                return;
            }
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && callee->getIdentifier() &&
                is_in_std_namespace(callee->getDeclContext()) && call->getNumArgs() == 2) {
                const llvm::StringRef fname = callee->getName();
                if (fname == "swap" && is_std_thread_type(call->getArg(0)->getType()) &&
                    is_std_thread_type(call->getArg(1)->getType())) {
                    ThreadSlotKey k1 = extract_thread_lhs_key(context, call->getArg(0));
                    ThreadSlotKey k2 = extract_thread_lhs_key(context, call->getArg(1));
                    swap_thread_keys(state, k1, k2);
                } else if (fname == "exchange" && is_std_thread_type(call->getArg(0)->getType())) {
                    ThreadSlotKey lhs_key = extract_thread_lhs_key(context, call->getArg(0));
                    ThreadRhsInfo old_info;
                    extract_thread_rhs(context, call->getArg(0), state, old_info);
                    for (const ThreadSlotKey& moved : old_info.definite_keys) {
                        state.var_ctors.erase(moved);
                    }
                    ThreadRhsInfo new_info;
                    extract_thread_rhs(context, call->getArg(1), state, new_info);
                    for (const ThreadSlotKey& moved : new_info.definite_keys) {
                        state.var_ctors.erase(moved);
                    }
                    if (lhs_key.is_valid()) {
                        if (lhs_key.is_exact()) {
                            if (!new_info.ctors.empty()) {
                                state.var_ctors[lhs_key] = std::move(new_info.ctors);
                            } else {
                                state.var_ctors.erase(lhs_key);
                            }
                        } else if (!new_info.ctors.empty()) {
                            auto& dst = state.var_ctors[lhs_key];
                            for (const CXXConstructExpr* c : new_info.ctors) {
                                dst.insert(c);
                            }
                        }
                    }
                    if (!old_info.ctors.empty()) {
                        state.expr_ctors[call] = std::move(old_info.ctors);
                    } else {
                        state.expr_ctors.erase(call);
                    }
                }
            }
            return;
        }

        for (const Stmt* child : s->children()) {
            if (child) {
                eval_thread_stmt(child, state, handled_ctors, collect, cfg_stmts,
                                 unevaluated_stmts, false);
            }
        }
    }

    void eval_thread_cfg_elem(const CFGElement& elem,
                              ThreadCfgState& cur,
                              const llvm::DenseSet<const CXXConstructExpr*>& handled_ctors,
                              bool collect,
                              const llvm::DenseSet<const Stmt*>& cfg_stmts,
                              const llvm::DenseSet<const Stmt*>& unevaluated_stmts) {
        if (const auto cs = elem.getAs<CFGStmt>()) {
            eval_thread_stmt(cs->getStmt(), cur, handled_ctors, collect, cfg_stmts,
                             unevaluated_stmts, true);
        } else if (const auto init_elem = elem.getAs<CFGInitializer>()) {
            if (const CXXCtorInitializer* ci = init_elem->getInitializer()) {
                if (const Expr* init_expr = ci->getInit()) {
                    eval_thread_stmt(init_expr, cur, handled_ctors, collect, cfg_stmts,
                                     unevaluated_stmts, false);
                    if (const FieldDecl* fd = ci->getMember();
                        fd && !fd->getType()->isReferenceType()) {
                        if (is_std_thread_type(fd->getType())) {
                            ThreadSlotKey fkey;
                            fkey.base_this = true;
                            fkey.path.push_back(
                                ThreadSlotKey::PathStep::make_field(fd->getCanonicalDecl()));
                            ThreadRhsInfo rhs;
                            extract_thread_rhs(context, init_expr, cur, rhs);
                            for (const ThreadSlotKey& moved : rhs.definite_keys) {
                                cur.var_ctors.erase(moved);
                            }
                            if (!rhs.ctors.empty()) {
                                cur.var_ctors[fkey] = std::move(rhs.ctors);
                            } else {
                                cur.var_ctors.erase(fkey);
                            }
                        } else {
                            llvm::SmallVector<ThreadSlotKey::PathStep, 4> root_path;
                            root_path.push_back(
                                ThreadSlotKey::PathStep::make_field(fd->getCanonicalDecl()));
                            for_each_thread_subobject_init(
                                init_expr, root_path,
                                [&](const llvm::SmallVectorImpl<ThreadSlotKey::PathStep>& rpath,
                                    const Expr* elem_init) {
                                    ThreadSlotKey fkey;
                                    fkey.base_this = true;
                                    fkey.path.assign(rpath.rbegin(), rpath.rend());
                                    ThreadRhsInfo rhs;
                                    extract_thread_rhs(context, elem_init, cur, rhs);
                                    for (const ThreadSlotKey& moved : rhs.definite_keys) {
                                        cur.var_ctors.erase(moved);
                                    }
                                    if (!rhs.ctors.empty()) {
                                        cur.var_ctors[fkey] = std::move(rhs.ctors);
                                    } else {
                                        cur.var_ctors.erase(fkey);
                                    }
                                });
                        }
                    }
                }
            }
        } else if (const auto dtor = elem.getAs<CFGAutomaticObjDtor>()) {
            if (const VarDecl* vd = dtor->getVarDecl()) {
                const VarDecl* canon = vd->getCanonicalDecl();
                for (auto it = cur.var_ctors.begin(); it != cur.var_ctors.end();) {
                    if (it->first.base_var == canon) {
                        it = cur.var_ctors.erase(it);
                    } else {
                        ++it;
                    }
                }
            }
        }
    }

    void analyze_thread_detach_cfg(const FunctionDecl* fn) {
        if (!fn || !fn->doesThisDeclarationHaveABody() || fn->isDependentContext()) return;
        if (!analyzed_thread_cfg_fns.insert(fn).second) return;
        Stmt* body = fn->getBody();
        if (!body) return;
        if (!safecpp_plugin::is_in_scope(context, checkout, fn->getLocation())) return;

        ThreadDetachDetector detector(context);
        if (const auto* ctor_fn = dyn_cast<CXXConstructorDecl>(fn)) {
            for (const CXXCtorInitializer* ci : ctor_fn->inits()) {
                if (ci && ci->getInit()) {
                    detector.TraverseStmt(const_cast<Expr*>(ci->getInit()));
                }
            }
        }
        detector.TraverseStmt(body);
        if (!detector.has_thread_detach()) return;

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = false;
        opts.AddLifetime = false;
        opts.AddInitializers = isa<CXXConstructorDecl>(fn);

        const std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, body, &context, opts);
        if (!cfg || cfg->getNumBlockIDs() == 0 || cfg->getNumBlockIDs() > 4096) {
            DetachedThreadFallbackCollector fallback(context, detached_thread_ctors);
            if (const auto* ctor_fn = dyn_cast<CXXConstructorDecl>(fn)) {
                for (const CXXCtorInitializer* ci : ctor_fn->inits()) {
                    if (ci && ci->getInit()) {
                        fallback.record_member_init(ci->getMember(), ci->getInit());
                        fallback.TraverseStmt(const_cast<Expr*>(ci->getInit()));
                    }
                }
            }
            fallback.TraverseStmt(body);
            fallback.finalize();
            return;
        }
        const unsigned num_blocks = cfg->getNumBlockIDs();

        // Compute reachable blocks from CFG entry (pruning compile-time-only
        // `if consteval` branches).
        llvm::BitVector reachable(num_blocks, false);
        llvm::SmallVector<const CFGBlock*, 64> stack;
        stack.push_back(&cfg->getEntry());
        reachable.set(cfg->getEntry().getBlockID());
        while (!stack.empty()) {
            const CFGBlock* b = stack.pop_back_val();
            const auto* consteval_if = dyn_cast_or_null<IfStmt>(b->getTerminatorStmt());
            const bool skip_consteval = consteval_if && consteval_if->isConsteval();
            const unsigned active_idx =
                (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;
            unsigned succ_idx = 0;
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                if (skip_consteval && succ_idx != active_idx) {
                    ++succ_idx;
                    continue;
                }
                const CFGBlock* s = succ.getReachableBlock();
                if (s && !reachable.test(s->getBlockID())) {
                    reachable.set(s->getBlockID());
                    stack.push_back(s);
                }
                ++succ_idx;
            }
        }

        llvm::DenseSet<const Stmt*> cfg_stmts;
        llvm::DenseSet<const Stmt*> unevaluated_stmts;
        if (const auto* ctor_fn = dyn_cast<CXXConstructorDecl>(fn)) {
            for (const CXXCtorInitializer* ci : ctor_fn->inits()) {
                if (ci && ci->getInit()) {
                    collect_unevaluated_stmts(ci->getInit(), unevaluated_stmts);
                }
            }
        }
        collect_unevaluated_stmts(body, unevaluated_stmts);
        llvm::DenseSet<const CXXConstructExpr*> handled_ctors;
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            for (const CFGElement& elem : *b) {
                if (const auto cs = elem.getAs<CFGStmt>()) {
                    const Stmt* st = cs->getStmt();
                    cfg_stmts.insert(st);
                    if (unevaluated_stmts.count(st)) continue;
                    if (const auto* ds = dyn_cast<DeclStmt>(st)) {
                        for (const Decl* d : ds->decls()) {
                            const auto* vd = dyn_cast<VarDecl>(d);
                            if (!vd || !vd->getInit() || vd->getType()->isReferenceType()) continue;
                            if (is_std_thread_type(vd->getType())) {
                                record_thread_rhs_ctors(context, vd->getInit(), handled_ctors);
                            } else {
                                llvm::SmallVector<ThreadSlotKey::PathStep, 4> root_path;
                                for_each_thread_subobject_init(
                                    vd->getInit(), root_path,
                                    [&](const llvm::SmallVectorImpl<ThreadSlotKey::PathStep>&,
                                        const Expr* elem_init) {
                                        record_thread_rhs_ctors(context, elem_init, handled_ctors);
                                    });
                            }
                        }
                    } else if (const ResolvedAssignCall assign =
                                   resolve_overloaded_assign_call(&context, st);
                               assign.call && is_std_thread_record(assign.lhs_record)) {
                        record_thread_rhs_ctors(context, assign.rhs, handled_ctors);
                    } else if (const auto* call = dyn_cast<CallExpr>(st)) {
                        const ResolvedThreadMemberCall resolved =
                            resolve_std_thread_member_call(context, call);
                        if (resolved.method && resolved.method->getName() == "detach" &&
                            resolved.receiver) {
                            record_thread_rhs_ctors(context, resolved.receiver, handled_ctors);
                        } else if (is_std_exchange_call(call) &&
                                   is_std_thread_type(call->getArg(0)->getType())) {
                            record_thread_rhs_ctors(context, call->getArg(1), handled_ctors);
                        }
                    }
                } else if (const auto init_elem = elem.getAs<CFGInitializer>()) {
                    if (const CXXCtorInitializer* ci = init_elem->getInitializer()) {
                        if (const FieldDecl* fd = ci->getMember();
                            fd && ci->getInit() && !fd->getType()->isReferenceType()) {
                            if (is_std_thread_type(fd->getType())) {
                                record_thread_rhs_ctors(context, ci->getInit(), handled_ctors);
                            } else {
                                llvm::SmallVector<ThreadSlotKey::PathStep, 4> root_path;
                                for_each_thread_subobject_init(
                                    ci->getInit(), root_path,
                                    [&](const llvm::SmallVectorImpl<ThreadSlotKey::PathStep>&,
                                        const Expr* elem_init) {
                                        record_thread_rhs_ctors(context, elem_init, handled_ctors);
                                    });
                            }
                        }
                    }
                }
            }
        }

        std::vector<ThreadCfgState> in_states(num_blocks);
        const unsigned entry_bid = cfg->getEntry().getBlockID();
        in_states[entry_bid].initialized = true;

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

            ThreadCfgState cur = in_states[bid];
            for (const CFGElement& elem : *b) {
                eval_thread_cfg_elem(elem, cur, handled_ctors, /*collect=*/false, cfg_stmts,
                                     unevaluated_stmts);
            }
            if (const Stmt* tc = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(tc)) {
                    eval_thread_stmt(tc, cur, handled_ctors, /*collect=*/false, cfg_stmts,
                                     unevaluated_stmts, true);
                }
            }

            if (!b->hasNoReturnElement()) {
                const auto* consteval_if = dyn_cast_or_null<IfStmt>(b->getTerminatorStmt());
                const bool skip_consteval = consteval_if && consteval_if->isConsteval();
                const unsigned active_idx =
                    (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;
                unsigned succ_idx = 0;
                for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                    if (skip_consteval && succ_idx != active_idx) {
                        ++succ_idx;
                        continue;
                    }
                    const CFGBlock* s = succ.getReachableBlock();
                    if (s && reachable.test(s->getBlockID())) {
                        const unsigned sid = s->getBlockID();
                        if (in_states[sid].join_from(cur)) {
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

        // Collection pass over converged states.
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            if (!in_states[b->getBlockID()].initialized) continue;

            ThreadCfgState cur = in_states[b->getBlockID()];
            for (const CFGElement& elem : *b) {
                eval_thread_cfg_elem(elem, cur, handled_ctors, /*collect=*/true, cfg_stmts,
                                     unevaluated_stmts);
            }
            if (const Stmt* tc = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(tc)) {
                    eval_thread_stmt(tc, cur, handled_ctors, /*collect=*/true, cfg_stmts,
                                     unevaluated_stmts, true);
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Check (a.3) implementation: CFG flow-sensitive stack provenance for
    // pointers, std::reference_wrapper, local references, and lambda captures.
    // -----------------------------------------------------------------------

    void record_spawn_arg_prov(const Expr* arg,
                               bool is_pthread_arg,
                               const StackProvContext& prov_ctx,
                               unsigned depth = 0) {
        if (!arg || depth > 8 || arg->isTypeDependent() || arg->isValueDependent()) return;
        if (isa<CXXDefaultArgExpr>(arg) || isa<CXXDefaultInitExpr>(arg)) return;
        const Expr* stripped = is_pthread_arg ? strip_void_ptr_casts(arg) : strip_wrappers(arg);
        if (!stripped || stripped->isTypeDependent()) return;

        ArgStackProv& dst = cfg_arg_prov[arg];
        dst.lval_local |= expr_is_local_stack_lvalue(arg, context, 0, &prov_ctx);
        dst.ptr_local |= expr_points_to_local_stack(arg, context, 0, &prov_ctx);
        const Expr* ref_inner = nullptr;
        const bool is_ref_call = is_std_ref_or_cref_call(arg, ref_inner);
        const Expr* rw_expr = is_ref_call ? arg : stripped;
        dst.rw_local |= expr_ref_wrapper_targets_local_stack(rw_expr, context, 0, &prov_ctx);
        dst.agg_local |= expr_agg_carries_local_stack(stripped, context, 0, &prov_ctx);

        // Also snapshot unwrapped referents of inline std::ref / reference_wrapper /
        // std::move / std::forward expressions so std::invoke target-conversion
        // unwrapping can query flow-sensitive CFG provenance on the inner expression.
        if (is_ref_call && ref_inner) {
            record_spawn_arg_prov(ref_inner, is_pthread_arg, prov_ctx, depth + 1);
        } else if (const auto* ctor = dyn_cast<CXXConstructExpr>(stripped)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (cd && is_std_record_named(cd->getParent(), "reference_wrapper") &&
                ctor->getNumArgs() >= 1) {
                record_spawn_arg_prov(ctor->getArg(0), is_pthread_arg, prov_ctx, depth + 1);
            }
        } else if (const auto* call_e = dyn_cast<CallExpr>(stripped)) {
            if (const FunctionDecl* cfn = call_e->getDirectCallee();
                cfn && cfn->getIdentifier() &&
                (cfn->getName() == "move" || cfn->getName() == "forward") &&
                is_in_std_namespace(cfn->getDeclContext()) && call_e->getNumArgs() == 1) {
                record_spawn_arg_prov(call_e->getArg(0), is_pthread_arg, prov_ctx, depth + 1);
            }
        } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(stripped);
                   fce && is_tracked_rw_type(fce->getType())) {
            record_spawn_arg_prov(fce->getSubExpr(), is_pthread_arg, prov_ctx, depth + 1);
        }

        const Expr* init_expr = stripped;
        while (const auto* fce = dyn_cast_or_null<CXXFunctionalCastExpr>(init_expr)) {
            init_expr = strip_wrappers(fce->getSubExpr());
        }
        if (const auto* ile = dyn_cast_or_null<InitListExpr>(init_expr)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (sem) {
                for (const Expr* elem : sem->inits()) {
                    record_spawn_arg_prov(elem, /*is_pthread_arg=*/false, prov_ctx, depth + 1);
                }
            }
        } else if (const auto* plie = dyn_cast_or_null<CXXParenListInitExpr>(init_expr)) {
            for (const Expr* elem : plie->getInitExprs()) {
                record_spawn_arg_prov(elem, /*is_pthread_arg=*/false, prov_ctx, depth + 1);
            }
        }
    }

    static bool arg_may_carry_local_stack(const ASTContext& ctx,
                                          const Expr* arg,
                                          const FunctionDecl* callee,
                                          unsigned param_idx,
                                          bool has_param,
                                          const StackProvContext& prov_ctx) {
        if (!arg || arg->isTypeDependent() || arg->isValueDependent()) return false;
        const Expr* stripped = strip_wrappers(arg);
        if (!stripped || stripped->isTypeDependent()) return false;
        const QualType ty = stripped->getType().getNonReferenceType();
        if (ty->isPointerType() || ty->isArrayType()) {
            return expr_points_to_local_stack(arg, ctx, 0, &prov_ctx);
        }
        const Expr* ref_inner = nullptr;
        if (is_std_ref_or_cref_call(arg, ref_inner) || is_tracked_rw_type(ty)) {
            return expr_ref_wrapper_targets_local_stack(arg, ctx, 0, &prov_ctx);
        }
        if (type_can_hold_stack_prov(ctx, ty) &&
            expr_agg_carries_local_stack(stripped, ctx, 0, &prov_ctx)) {
            return true;
        }
        if (has_param && callee && param_idx < callee->getNumParams()) {
            const QualType pty = callee->getParamDecl(param_idx)->getType();
            if (pty->isReferenceType()) {
                return expr_is_local_stack_lvalue(arg, ctx, 0, &prov_ctx);
            }
        }
        return false;
    }

    static bool is_tracked_slot_type(const ASTContext& ctx, QualType ty) {
        if (ty.isNull()) return false;
        ty = ty.getNonReferenceType();
        return is_tracked_ptr_type(ty) || is_tracked_rw_type(ty) ||
               type_can_hold_stack_prov(ctx, ty);
    }

    static void apply_weak_local_taint_to_slot(const ASTContext& ctx,
                                               StackProvState& state,
                                               const TrackedSlot& slot,
                                               QualType slot_ty,
                                               bool add_local) {
        if (!slot.valid()) return;
        const QualType ty = slot_ty.isNull() ? slot.var->getType().getNonReferenceType()
                                             : slot_ty.getNonReferenceType();
        if (slot.fields.empty() && is_tracked_ptr_type(slot.var->getType())) {
            state.ptr_prov[slot.var] = state.ptr_prov.lookup(slot.var) || add_local;
            state.ptr_to_var.erase(slot.var);
            return;
        }
        if (slot.fields.empty() && is_tracked_rw_type(slot.var->getType())) {
            state.rw_prov[slot.var] = state.rw_prov.lookup(slot.var) || add_local;
            return;
        }
        if (!add_local) return;
        if (is_tracked_ptr_type(ty) || is_tracked_rw_type(ty)) {
            state.agg_prov[slot.var].insert(slot.fields);
        } else if (type_can_hold_stack_prov(ctx, ty)) {
            state.weak_taint_agg_slot(slot, ctx, ty);
        }
    }

    static void apply_call_arg_mutations(const ASTContext& ctx,
                                         llvm::ArrayRef<const Expr*> args,
                                         const FunctionDecl* callee,
                                         unsigned arg_offset,
                                         StackProvState& state,
                                         const StackProvContext& prov_ctx,
                                         const Expr* mutable_receiver = nullptr) {
        struct MutableTarget {
            TrackedSlot slot;
            QualType slot_ty;
            int arg_idx = -1;  // -1 for implicit receiver object
        };
        llvm::SmallVector<MutableTarget, 4> targets;
        if (mutable_receiver && !mutable_receiver->isTypeDependent()) {
            const QualType rty = mutable_receiver->getType().getNonReferenceType();
            if (is_tracked_slot_type(ctx, rty)) {
                bool unknown_deref = false;
                TrackedSlot slot = resolve_tracked_slot(mutable_receiver, state, unknown_deref);
                if (slot.valid()) {
                    targets.push_back({std::move(slot), rty, -1});
                }
            }
        }
        for (unsigned i = arg_offset; i < args.size(); ++i) {
            const Expr* arg = args[i];
            if (!arg || arg->isTypeDependent() || arg->isValueDependent()) continue;
            const unsigned pidx = i - arg_offset;
            const bool has_param = callee && pidx < callee->getNumParams();
            const QualType pty =
                has_param ? callee->getParamDecl(pidx)->getType() : QualType();

            // Case 1: Passed by explicit non-const lvalue reference (e.g. int*&, Packet&, T&).
            if (has_param && param_is_explicit_lvalue_ref(callee, pidx) &&
                !pty.getNonReferenceType().isConstQualified() &&
                is_tracked_slot_type(ctx, pty)) {
                const Expr* slot_arg = arg;
                if (!is_tracked_rw_type(pty)) {
                    if (const Expr* inner = unwrap_inline_ref_wrapper(arg)) {
                        slot_arg = inner;
                    }
                }
                bool unknown_deref = false;
                TrackedSlot slot = resolve_tracked_slot(slot_arg, state, unknown_deref);
                if (slot.valid()) {
                    targets.push_back({std::move(slot), pty.getNonReferenceType(),
                                       static_cast<int>(i)});
                }
                continue;
            }

            // Case 2: Address of tracked variable/field passed to non-const pointer / unknown param.
            if (TrackedSlot slot = resolve_addr_of_tracked_slot(arg, state); slot.valid()) {
                const QualType arg_ty = arg->getType().getNonReferenceType();
                const QualType target_ty =
                    arg_ty->isPointerType() ? arg_ty->getPointeeType().getNonReferenceType()
                                            : slot.var->getType().getNonReferenceType();
                if (is_tracked_slot_type(ctx, target_ty)) {
                    const bool param_allows_mutation =
                        !has_param ||
                        (pty->isPointerType() && !pty->getPointeeType().isConstQualified());
                    if (param_allows_mutation) {
                        targets.push_back({std::move(slot), target_ty, static_cast<int>(i)});
                    }
                }
            }
        }

        if (targets.empty()) return;

        // Snapshot whether each argument carries local stack provenance BEFORE
        // mutating any tracked variables.
        llvm::SmallVector<bool, 8> arg_has_local(args.size(), false);
        for (unsigned j = arg_offset; j < args.size(); ++j) {
            const unsigned pidx = j - arg_offset;
            const bool has_param = callee && pidx < callee->getNumParams();
            arg_has_local[j] =
                arg_may_carry_local_stack(ctx, args[j], callee, pidx, has_param, prov_ctx);
        }

        for (const MutableTarget& t : targets) {
            bool other_has_local = false;
            for (unsigned j = arg_offset; j < args.size(); ++j) {
                if (static_cast<int>(j) == t.arg_idx) continue;
                if (arg_has_local[j]) {
                    other_has_local = true;
                    break;
                }
            }
            apply_weak_local_taint_to_slot(ctx, state, t.slot, t.slot_ty, other_has_local);
        }
    }

    void eval_stack_stmt(const Stmt* s,
                         const FunctionDecl* current_fn,
                         StackProvState& state,
                         bool collect,
                         const llvm::DenseSet<const Stmt*>& cfg_stmts,
                         const llvm::DenseSet<const Stmt*>& unevaluated_stmts,
                         bool is_top,
                         unsigned default_depth = 0) {
        if (!s) return;
        if (unevaluated_stmts.count(s)) return;
        if (!is_top && cfg_stmts.count(s)) return;
        if (isa<UnaryExprOrTypeTraitExpr>(s) || isa<CXXNoexceptExpr>(s) || isa<RequiresExpr>(s)) {
            return;
        }
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
            if (default_depth <= 8) {
                if (const Expr* sub = die->getExpr()) {
                    eval_stack_stmt(sub, current_fn, state, collect, cfg_stmts, unevaluated_stmts,
                                    false, default_depth + 1);
                }
            }
            return;
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            if (default_depth <= 8) {
                if (const Expr* sub = dae->getExpr()) {
                    eval_stack_stmt(sub, current_fn, state, collect, cfg_stmts, unevaluated_stmts,
                                    false, default_depth + 1);
                }
            }
            return;
        }
        if (const auto* te = dyn_cast<CXXTypeidExpr>(s)) {
            if (!te->isPotentiallyEvaluated() || te->isTypeOperand()) return;
            eval_stack_stmt(te->getExprOperand(), current_fn, state, collect, cfg_stmts,
                            unevaluated_stmts, false, default_depth);
            return;
        }

        const StackProvContext prov_ctx{current_fn, &state};

        if (const auto* le = dyn_cast<LambdaExpr>(s)) {
            for (const Expr* init : le->capture_inits()) {
                if (init) {
                    eval_stack_stmt(init, current_fn, state, collect, cfg_stmts, unevaluated_stmts,
                                    false, default_depth);
                }
            }
            if (collect) {
                if (const CXXRecordDecl* lrd = le->getLambdaClass()) {
                    const CXXRecordDecl* canon = lrd->getCanonicalDecl();
                    cfg_analyzed_lambdas.insert(canon);
                    auto init_it = le->capture_init_begin();
                    auto init_end = le->capture_init_end();
                    unsigned idx = 0;
                    for (const LambdaCapture& cap : lrd->captures()) {
                        const unsigned cur_idx = idx++;
                        const Expr* cap_init = (init_it != init_end) ? *init_it++ : nullptr;
                        if (!cap.capturesVariable()) continue;
                        const ValueDecl* vd = cap.getCapturedVar();
                        if (!vd) continue;
                        const auto* var = dyn_cast<VarDecl>(vd);
                        const Expr* eval_init = cap_init;
                        if (var && var->isInitCapture() && var->getInit()) {
                            if (!eval_init) {
                                eval_init = var->getInit();
                            } else if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(
                                           strip_wrappers(eval_init));
                                       dre && dre->getDecl()->getCanonicalDecl() ==
                                                  var->getCanonicalDecl()) {
                                eval_init = var->getInit();
                            }
                        }

                        const LambdaCaptureKind kind = cap.getCaptureKind();
                        const QualType vty = vd->getType().getNonReferenceType();
                        if (kind == LCK_ByCopy) {
                            if (vty->isPointerType()) {
                                bool escapes = false;
                                if (eval_init) {
                                    escapes =
                                        expr_points_to_local_stack(eval_init, context, 0, &prov_ctx);
                                } else if (var && (var->isInitCapture() || var->hasLocalStorage())) {
                                    const VarDecl* vcanon = var->getCanonicalDecl();
                                    if (auto pit = state.ptr_prov.find(vcanon);
                                        pit != state.ptr_prov.end()) {
                                        escapes = pit->second;
                                    } else if (var->getDeclContext() != current_fn &&
                                               var->getInit()) {
                                        escapes = expr_points_to_local_stack(
                                            var->getInit(), context, 0, &prov_ctx);
                                    }
                                }
                                if (escapes) {
                                    lambda_cap_escapes_stack.insert({canon, cur_idx});
                                }
                            } else if (is_tracked_rw_type(vty)) {
                                bool escapes = false;
                                if (eval_init) {
                                    escapes = expr_ref_wrapper_targets_local_stack(
                                        eval_init, context, 0, &prov_ctx);
                                } else if (var && (var->isInitCapture() || var->hasLocalStorage())) {
                                    const VarDecl* vcanon = var->getCanonicalDecl();
                                    if (auto wit = state.rw_prov.find(vcanon);
                                        wit != state.rw_prov.end()) {
                                        escapes = wit->second;
                                    } else if (var->getDeclContext() != current_fn &&
                                               var->getInit()) {
                                        escapes = expr_ref_wrapper_targets_local_stack(
                                            var->getInit(), context, 0, &prov_ctx);
                                    }
                                }
                                if (escapes) {
                                    lambda_cap_escapes_stack.insert({canon, cur_idx});
                                }
                            } else if (type_can_hold_stack_prov(context, vty)) {
                                bool escapes = false;
                                if (eval_init) {
                                    escapes = expr_agg_carries_local_stack(eval_init, context, 0,
                                                                           &prov_ctx);
                                } else if (var && (var->isInitCapture() || var->hasLocalStorage())) {
                                    const VarDecl* vcanon = var->getCanonicalDecl();
                                    if (auto ait = state.agg_prov.find(vcanon);
                                        ait != state.agg_prov.end() && !ait->second.empty()) {
                                        escapes = true;
                                    } else if (var->getDeclContext() != current_fn &&
                                               var->getInit()) {
                                        escapes = expr_agg_carries_local_stack(
                                            var->getInit(), context, 0, &prov_ctx);
                                    }
                                }
                                if (escapes) {
                                    lambda_cap_escapes_stack.insert({canon, cur_idx});
                                }
                            }
                        } else if (kind == LCK_ByRef) {
                            if (is_local_stack_var(vd)) {
                                lambda_cap_escapes_stack.insert({canon, cur_idx});
                            } else if (var && var->getType()->isReferenceType()) {
                                bool escapes = false;
                                if (eval_init) {
                                    escapes =
                                        expr_is_local_stack_lvalue(eval_init, context, 0, &prov_ctx);
                                } else {
                                    const VarDecl* vcanon = var->getCanonicalDecl();
                                    if (auto rit = state.ref_prov.find(vcanon);
                                        rit != state.ref_prov.end()) {
                                        escapes = rit->second;
                                    } else if (!isa<ParmVarDecl>(var) &&
                                               (var->isInitCapture() || var->hasLocalStorage()) &&
                                               var->getDeclContext() != current_fn &&
                                               var->getInit()) {
                                        escapes = expr_is_local_stack_lvalue(
                                            var->getInit(), context, 0, &prov_ctx);
                                    }
                                }
                                if (escapes) {
                                    lambda_cap_escapes_stack.insert({canon, cur_idx});
                                }
                            }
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
                    eval_stack_stmt(init, current_fn, state, collect, cfg_stmts, unevaluated_stmts,
                                    false, default_depth);
                }
                const VarDecl* canon = vd->getCanonicalDecl();
                const QualType ty = vd->getType();
                if (ty->isReferenceType()) {
                    state.ref_prov[canon] =
                        init ? expr_is_local_stack_lvalue(init, context, 0, &prov_ctx) : false;
                    if (init && is_tracked_slot_type(context, ty)) {
                        bool unknown_deref = false;
                        TrackedSlot target = resolve_tracked_slot(init, state, unknown_deref);
                        if (target.valid()) {
                            state.ref_alias[canon] = std::move(target);
                        } else {
                            state.ref_alias.erase(canon);
                        }
                    } else {
                        state.ref_alias.erase(canon);
                    }
                } else if (ty->isPointerType()) {
                    state.ptr_prov[canon] =
                        init ? expr_points_to_local_stack(init, context, 0, &prov_ctx) : false;
                    if (init) {
                        if (TrackedSlot addr_target = resolve_addr_of_tracked_slot(init, state);
                            addr_target.valid()) {
                            state.addr_taken.insert(addr_target.var);
                            state.ptr_to_var[canon] = std::move(addr_target);
                        } else {
                            state.ptr_to_var.erase(canon);
                        }
                    } else {
                        state.ptr_to_var.erase(canon);
                    }
                } else if (is_tracked_rw_type(ty)) {
                    state.rw_prov[canon] =
                        init ? expr_ref_wrapper_targets_local_stack(init, context, 0, &prov_ctx)
                             : false;
                } else if (type_can_hold_stack_prov(context, ty)) {
                    if (init) {
                        AggTaintSet taint = eval_agg_taint(init, context, 0, &prov_ctx);
                        if (!taint.empty()) {
                            state.agg_prov[canon] = std::move(taint);
                        } else {
                            state.agg_prov.erase(canon);
                        }
                    } else {
                        state.agg_prov.erase(canon);
                    }
                }
            }
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(s)) {
            eval_stack_stmt(uo->getSubExpr(), current_fn, state, collect, cfg_stmts,
                            unevaluated_stmts, false, default_depth);
            if (uo->getOpcode() == UO_AddrOf) {
                bool unknown_deref = false;
                if (TrackedSlot slot =
                        resolve_tracked_slot(uo->getSubExpr(), state, unknown_deref);
                    slot.valid() && is_tracked_slot_type(context, slot.var->getType())) {
                    state.addr_taken.insert(slot.var);
                }
            }
            return;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(s)) {
            if (bo->getOpcode() == BO_Assign) {
                eval_stack_stmt(bo->getRHS(), current_fn, state, collect, cfg_stmts,
                                unevaluated_stmts, false, default_depth);
                eval_stack_stmt(bo->getLHS(), current_fn, state, collect, cfg_stmts,
                                unevaluated_stmts, false, default_depth);
                const QualType lhs_ty = bo->getLHS()->getType().getNonReferenceType();
                if (is_tracked_ptr_type(lhs_ty)) {
                    const bool rhs_local =
                        expr_points_to_local_stack(bo->getRHS(), context, 0, &prov_ctx);
                    state.expr_prov[bo] = rhs_local;
                    bool unknown_deref = false;
                    TrackedSlot target = resolve_tracked_slot(bo->getLHS(), state, unknown_deref);
                    if (target.valid()) {
                        if (target.fields.empty() && is_tracked_ptr_type(target.var->getType())) {
                            if (!target.is_weak) {
                                state.ptr_prov[target.var] = rhs_local;
                                if (TrackedSlot addr_target =
                                        resolve_addr_of_tracked_slot(bo->getRHS(), state);
                                    addr_target.valid()) {
                                    state.addr_taken.insert(addr_target.var);
                                    state.ptr_to_var[target.var] = std::move(addr_target);
                                } else {
                                    state.ptr_to_var.erase(target.var);
                                }
                            } else {
                                if (rhs_local) state.ptr_prov[target.var] = true;
                                state.ptr_to_var.erase(target.var);
                            }
                        } else {
                            state.update_agg_field_bool(target, rhs_local);
                        }
                    } else if (unknown_deref && rhs_local) {
                        for (const VarDecl* v : state.addr_taken) {
                            if (is_tracked_ptr_type(v->getType())) {
                                state.ptr_prov[v] = true;
                            } else if (type_can_hold_stack_prov(context, v->getType())) {
                                state.weak_taint_agg_slot(TrackedSlot{v, {}, false}, context,
                                                          v->getType());
                            }
                        }
                    }
                } else if (type_can_hold_stack_prov(context, lhs_ty)) {
                    AggTaintSet rhs_taint = eval_agg_taint(bo->getRHS(), context, 0, &prov_ctx);
                    state.expr_agg_prov[bo] = rhs_taint;
                    bool unknown_deref = false;
                    TrackedSlot target = resolve_tracked_slot(bo->getLHS(), state, unknown_deref);
                    if (target.valid()) {
                        state.update_agg_slot(target, rhs_taint);
                    } else if (unknown_deref && !rhs_taint.empty()) {
                        for (const VarDecl* v : state.addr_taken) {
                            if (type_can_hold_stack_prov(context, v->getType())) {
                                state.weak_taint_agg_slot(TrackedSlot{v, {}, false}, context,
                                                          v->getType());
                            }
                        }
                    }
                }
                return;
            }
            eval_stack_stmt(bo->getLHS(), current_fn, state, collect, cfg_stmts, unevaluated_stmts,
                            false, default_depth);
            eval_stack_stmt(bo->getRHS(), current_fn, state, collect, cfg_stmts, unevaluated_stmts,
                            false, default_depth);
            return;
        }

        if (const ResolvedAssignCall assign = resolve_overloaded_assign_call(&context, s);
            assign.call) {
            auto eval_stack_assign_children = [&]() {
                if (assign.is_invoke) {
                    eval_stack_stmt(assign.call->getCallee(), current_fn, state, collect, cfg_stmts,
                                    unevaluated_stmts, false, default_depth);
                    for (const Expr* a : assign.call->arguments()) {
                        eval_stack_stmt(a, current_fn, state, collect, cfg_stmts, unevaluated_stmts,
                                        false, default_depth);
                    }
                } else if (const auto* mce = dyn_cast<CXXMemberCallExpr>(assign.call)) {
                    eval_stack_stmt(assign.lhs, current_fn, state, collect, cfg_stmts,
                                    unevaluated_stmts, false, default_depth);
                    if (!mce->getMethodDecl()) {
                        if (const auto* bo =
                                dyn_cast_or_null<BinaryOperator>(strip_wrappers(mce->getCallee()));
                            bo && (bo->getOpcode() == BO_PtrMemD ||
                                   bo->getOpcode() == BO_PtrMemI)) {
                            eval_stack_stmt(bo->getRHS(), current_fn, state, collect, cfg_stmts,
                                            unevaluated_stmts, false, default_depth);
                        }
                    }
                    eval_stack_stmt(assign.rhs, current_fn, state, collect, cfg_stmts,
                                    unevaluated_stmts, false, default_depth);
                } else {
                    eval_stack_stmt(assign.rhs, current_fn, state, collect, cfg_stmts,
                                    unevaluated_stmts, false, default_depth);
                    eval_stack_stmt(assign.lhs, current_fn, state, collect, cfg_stmts,
                                    unevaluated_stmts, false, default_depth);
                }
            };
            const bool lhs_is_ptr =
                assign.is_member_call && assign.lhs->getType().getNonReferenceType()->isPointerType();
            QualType lhs_ty = assign.lhs->getType().getNonReferenceType();
            if (lhs_is_ptr) {
                lhs_ty = lhs_ty->getPointeeType().getNonReferenceType();
            }
            auto resolve_lhs_target = [&](bool& unknown_deref) -> TrackedSlot {
                if (lhs_is_ptr) {
                    TrackedSlot slot = resolve_addr_of_tracked_slot(assign.lhs, state);
                    if (!slot.valid()) unknown_deref = true;
                    return slot;
                }
                return resolve_tracked_slot(assign.lhs, state, unknown_deref);
            };
            if (is_tracked_rw_type(lhs_ty)) {
                eval_stack_assign_children();
                const bool rhs_local =
                    expr_ref_wrapper_targets_local_stack(assign.rhs, context, 0, &prov_ctx);
                state.expr_prov[assign.call] = rhs_local;
                bool unknown_deref = false;
                TrackedSlot target = resolve_lhs_target(unknown_deref);
                if (target.valid()) {
                    if (target.fields.empty() && is_tracked_rw_type(target.var->getType())) {
                        if (!target.is_weak) {
                            state.rw_prov[target.var] = rhs_local;
                        } else if (rhs_local) {
                            state.rw_prov[target.var] = true;
                        }
                    } else {
                        state.update_agg_field_bool(target, rhs_local);
                    }
                } else if (unknown_deref && rhs_local) {
                    for (const VarDecl* v : state.addr_taken) {
                        if (is_tracked_rw_type(v->getType())) {
                            state.rw_prov[v] = true;
                        } else if (type_can_hold_stack_prov(context, v->getType())) {
                            state.weak_taint_agg_slot(TrackedSlot{v, {}, false}, context,
                                                      v->getType());
                        }
                    }
                }
                return;
            }
            if (type_can_hold_stack_prov(context, lhs_ty)) {
                eval_stack_assign_children();
                AggTaintSet rhs_taint = eval_agg_taint(assign.rhs, context, 0, &prov_ctx);
                state.expr_agg_prov[assign.call] = rhs_taint;
                bool unknown_deref = false;
                TrackedSlot target = resolve_lhs_target(unknown_deref);
                if (target.valid()) {
                    state.update_agg_slot(target, rhs_taint);
                } else if (unknown_deref && !rhs_taint.empty()) {
                    for (const VarDecl* v : state.addr_taken) {
                        if (type_can_hold_stack_prov(context, v->getType())) {
                            state.weak_taint_agg_slot(TrackedSlot{v, {}, false}, context,
                                                      v->getType());
                        }
                    }
                }
                return;
            }
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            for (const Expr* a : ctor->arguments()) {
                eval_stack_stmt(a, current_fn, state, collect, cfg_stmts, unevaluated_stmts,
                                false, default_depth);
            }
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (collect && cd && !cd->isCopyOrMoveConstructor() && ctor->getNumArgs() > 0) {
                const bool is_spawn =
                    has_any_annotation(cd, kAnnSpawnThread) ||
                    (is_std_thread_record(cd->getParent()) && detached_thread_ctors.count(ctor));
                if (is_spawn) {
                    for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                        record_spawn_arg_prov(ctor->getArg(i), /*is_pthread_arg=*/false, prov_ctx);
                    }
                }
            }
            if (cd && ctor->getNumArgs() > 0) {
                llvm::SmallVector<const Expr*, 8> args(ctor->arguments().begin(),
                                                       ctor->arguments().end());
                apply_call_arg_mutations(context, args, cd, /*arg_offset=*/0, state, prov_ctx);
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(s)) {
            eval_stack_stmt(call->getCallee(), current_fn, state, collect, cfg_stmts,
                            unevaluated_stmts, false, default_depth);
            for (const Expr* a : call->arguments()) {
                eval_stack_stmt(a, current_fn, state, collect, cfg_stmts, unevaluated_stmts,
                                false, default_depth);
            }

            const FunctionDecl* callee = call->getDirectCallee();
            const auto resolved_targets = resolve_call_targets(context, call);
            if (collect) {
                for (const ResolvedCallTarget& target : resolved_targets) {
                    const FunctionDecl* fn = target.callee;
                    if (!fn) continue;
                    if (has_any_annotation(fn, kAnnSpawnThread)) {
                        for (unsigned i = target.arg_offset; i < call->getNumArgs(); ++i) {
                            record_spawn_arg_prov(call->getArg(i), /*is_pthread_arg=*/false,
                                                  prov_ctx);
                        }
                    }
                    if (fn->getIdentifier() && fn->getName() == "pthread_create" &&
                        is_global_or_std_context(fn->getDeclContext()) &&
                        call->getNumArgs() >= target.arg_offset + 4) {
                        record_spawn_arg_prov(call->getArg(target.arg_offset + 3),
                                              /*is_pthread_arg=*/true, prov_ctx);
                    }
                }
            }

            bool matched_accessor = false;
            const bool accessor_local = eval_std_storage_accessor_call(
                call, context, /*depth=*/0, &prov_ctx, matched_accessor);
            if (matched_accessor) {
                const QualType rty = call->getType().getNonReferenceType();
                if (rty->isPointerType()) {
                    state.expr_prov[call] = accessor_local;
                } else if (type_can_hold_stack_prov(context, rty)) {
                    if (accessor_local) {
                        state.expr_agg_prov[call] = collect_trackable_leaf_paths(context, rty);
                    } else {
                        state.expr_agg_prov.erase(call);
                    }
                }
                return;
            }
            if (const Expr* arr_recv = get_std_array_elem_accessor_receiver(call)) {
                const QualType rty = call->getType().getNonReferenceType();
                if (rty->isPointerType() || is_tracked_rw_type(rty)) {
                    state.expr_prov[call] =
                        agg_receiver_carries_local_stack(arr_recv, context, /*depth=*/0, &prov_ctx);
                } else if (type_can_hold_stack_prov(context, rty)) {
                    if (agg_receiver_carries_local_stack(arr_recv, context, /*depth=*/0,
                                                         &prov_ctx)) {
                        state.expr_agg_prov[call] = collect_trackable_leaf_paths(context, rty);
                    } else {
                        state.expr_agg_prov.erase(call);
                    }
                }
                return;
            }
            if (get_tracked_view_elem_accessor_receiver(call)) {
                return;
            }

            if (callee && callee->getIdentifier() &&
                is_in_std_namespace(callee->getDeclContext())) {
                const llvm::StringRef name = callee->getName();
                if (name == "addressof" && call->getNumArgs() == 1) {
                    bool unknown_deref = false;
                    if (TrackedSlot slot =
                            resolve_tracked_slot(call->getArg(0), state, unknown_deref);
                        slot.valid() && is_tracked_slot_type(context, slot.var->getType())) {
                        state.addr_taken.insert(slot.var);
                    }
                    return;
                }
                if (name == "move" || name == "forward" || name == "ref" || name == "cref") {
                    return;
                }
                if (name == "swap" && call->getNumArgs() == 2) {
                    const Expr* a0 = call->getArg(0);
                    const Expr* a1 = call->getArg(1);
                    if (is_tracked_ptr_type(a0->getType()) &&
                        is_tracked_ptr_type(a1->getType())) {
                        const bool v0 = expr_points_to_local_stack(a0, context, 0, &prov_ctx);
                        const bool v1 = expr_points_to_local_stack(a1, context, 0, &prov_ctx);
                        bool u0 = false;
                        bool u1 = false;
                        TrackedSlot t0 = resolve_tracked_slot(a0, state, u0);
                        TrackedSlot t1 = resolve_tracked_slot(a1, state, u1);
                        const bool top0 = t0.valid() && t0.fields.empty() && !t0.is_weak &&
                                          is_tracked_ptr_type(t0.var->getType());
                        const bool top1 = t1.valid() && t1.fields.empty() && !t1.is_weak &&
                                          is_tracked_ptr_type(t1.var->getType());
                        TrackedSlot p0 =
                            (top0 && state.ptr_to_var.count(t0.var)) ? state.ptr_to_var[t0.var]
                                                                     : TrackedSlot{};
                        TrackedSlot p1 =
                            (top1 && state.ptr_to_var.count(t1.var)) ? state.ptr_to_var[t1.var]
                                                                     : TrackedSlot{};
                        if (t0.valid()) {
                            if (top0) {
                                state.ptr_prov[t0.var] = v1;
                                if (p1.valid()) state.ptr_to_var[t0.var] = p1;
                                else state.ptr_to_var.erase(t0.var);
                            } else if (t0.fields.empty() && is_tracked_ptr_type(t0.var->getType())) {
                                if (v1) state.ptr_prov[t0.var] = true;
                                state.ptr_to_var.erase(t0.var);
                            } else {
                                state.update_agg_field_bool(t0, v1);
                            }
                        }
                        if (t1.valid()) {
                            if (top1) {
                                state.ptr_prov[t1.var] = v0;
                                if (p0.valid()) state.ptr_to_var[t1.var] = p0;
                                else state.ptr_to_var.erase(t1.var);
                            } else if (t1.fields.empty() && is_tracked_ptr_type(t1.var->getType())) {
                                if (v0) state.ptr_prov[t1.var] = true;
                                state.ptr_to_var.erase(t1.var);
                            } else {
                                state.update_agg_field_bool(t1, v0);
                            }
                        }
                        return;
                    }
                    if (is_tracked_rw_type(a0->getType()) && is_tracked_rw_type(a1->getType())) {
                        const bool v0 =
                            expr_ref_wrapper_targets_local_stack(a0, context, 0, &prov_ctx);
                        const bool v1 =
                            expr_ref_wrapper_targets_local_stack(a1, context, 0, &prov_ctx);
                        bool u0 = false;
                        bool u1 = false;
                        TrackedSlot t0 = resolve_tracked_slot(a0, state, u0);
                        TrackedSlot t1 = resolve_tracked_slot(a1, state, u1);
                        if (t0.valid()) {
                            if (t0.fields.empty() && is_tracked_rw_type(t0.var->getType())) {
                                if (!t0.is_weak) state.rw_prov[t0.var] = v1;
                                else if (v1) state.rw_prov[t0.var] = true;
                            } else {
                                state.update_agg_field_bool(t0, v1);
                            }
                        }
                        if (t1.valid()) {
                            if (t1.fields.empty() && is_tracked_rw_type(t1.var->getType())) {
                                if (!t1.is_weak) state.rw_prov[t1.var] = v0;
                                else if (v0) state.rw_prov[t1.var] = true;
                            } else {
                                state.update_agg_field_bool(t1, v0);
                            }
                        }
                        return;
                    }
                    if (type_can_hold_stack_prov(context, a0->getType()) &&
                        type_can_hold_stack_prov(context, a1->getType())) {
                        AggTaintSet v0 = eval_agg_taint(a0, context, 0, &prov_ctx);
                        AggTaintSet v1 = eval_agg_taint(a1, context, 0, &prov_ctx);
                        bool u0 = false;
                        bool u1 = false;
                        TrackedSlot t0 = resolve_tracked_slot(a0, state, u0);
                        TrackedSlot t1 = resolve_tracked_slot(a1, state, u1);
                        if (t0.valid()) state.update_agg_slot(t0, v1);
                        if (t1.valid()) state.update_agg_slot(t1, v0);
                        return;
                    }
                }
                if (name == "exchange" && call->getNumArgs() == 2) {
                    const Expr* a0 = call->getArg(0);
                    const Expr* a1 = call->getArg(1);
                    if (is_tracked_ptr_type(a0->getType())) {
                        const bool old_val = expr_points_to_local_stack(a0, context, 0, &prov_ctx);
                        const bool new_val = expr_points_to_local_stack(a1, context, 0, &prov_ctx);
                        state.expr_prov[call] = old_val;
                        bool unknown_deref = false;
                        TrackedSlot t0 = resolve_tracked_slot(a0, state, unknown_deref);
                        if (t0.valid()) {
                            if (t0.fields.empty() && is_tracked_ptr_type(t0.var->getType())) {
                                if (!t0.is_weak) {
                                    state.ptr_prov[t0.var] = new_val;
                                    if (TrackedSlot addr_target =
                                            resolve_addr_of_tracked_slot(a1, state);
                                        addr_target.valid()) {
                                        state.addr_taken.insert(addr_target.var);
                                        state.ptr_to_var[t0.var] = std::move(addr_target);
                                    } else {
                                        state.ptr_to_var.erase(t0.var);
                                    }
                                } else {
                                    if (new_val) state.ptr_prov[t0.var] = true;
                                    state.ptr_to_var.erase(t0.var);
                                }
                            } else {
                                state.update_agg_field_bool(t0, new_val);
                            }
                        } else if (unknown_deref && new_val) {
                            for (const VarDecl* v : state.addr_taken) {
                                if (is_tracked_ptr_type(v->getType())) {
                                    state.ptr_prov[v] = true;
                                } else if (type_can_hold_stack_prov(context, v->getType())) {
                                    state.weak_taint_agg_slot(TrackedSlot{v, {}, false}, context,
                                                              v->getType());
                                }
                            }
                        }
                        return;
                    }
                    if (is_tracked_rw_type(a0->getType())) {
                        const bool old_val =
                            expr_ref_wrapper_targets_local_stack(a0, context, 0, &prov_ctx);
                        const bool new_val =
                            expr_ref_wrapper_targets_local_stack(a1, context, 0, &prov_ctx);
                        state.expr_prov[call] = old_val;
                        bool unknown_deref = false;
                        TrackedSlot t0 = resolve_tracked_slot(a0, state, unknown_deref);
                        if (t0.valid()) {
                            if (t0.fields.empty() && is_tracked_rw_type(t0.var->getType())) {
                                if (!t0.is_weak) state.rw_prov[t0.var] = new_val;
                                else if (new_val) state.rw_prov[t0.var] = true;
                            } else {
                                state.update_agg_field_bool(t0, new_val);
                            }
                        } else if (unknown_deref && new_val) {
                            for (const VarDecl* v : state.addr_taken) {
                                if (is_tracked_rw_type(v->getType())) {
                                    state.rw_prov[v] = true;
                                } else if (type_can_hold_stack_prov(context, v->getType())) {
                                    state.weak_taint_agg_slot(TrackedSlot{v, {}, false}, context,
                                                              v->getType());
                                }
                            }
                        }
                        return;
                    }
                    if (type_can_hold_stack_prov(context, a0->getType())) {
                        AggTaintSet old_val = eval_agg_taint(a0, context, 0, &prov_ctx);
                        AggTaintSet new_val = eval_agg_taint(a1, context, 0, &prov_ctx);
                        state.expr_agg_prov[call] = old_val;
                        bool unknown_deref = false;
                        TrackedSlot t0 = resolve_tracked_slot(a0, state, unknown_deref);
                        if (t0.valid()) {
                            state.update_agg_slot(t0, new_val);
                        } else if (unknown_deref && !new_val.empty()) {
                            for (const VarDecl* v : state.addr_taken) {
                                if (type_can_hold_stack_prov(context, v->getType())) {
                                    state.weak_taint_agg_slot(TrackedSlot{v, {}, false}, context,
                                                              v->getType());
                                }
                            }
                        }
                        return;
                    }
                }
            }

            // Calling a local lambda closure that captured tracked variables by reference.
            auto apply_lambda_ref_capture_taint = [&](const FunctionDecl* fn) {
                const auto* md = dyn_cast_or_null<CXXMethodDecl>(fn);
                if (!md || !md->getParent() || !md->getParent()->isLambda()) return;
                const CXXRecordDecl* lrd = md->getParent();
                llvm::SmallVector<const VarDecl*, 4> ref_tracked;
                bool has_other_local = false;
                for (const LambdaCapture& cap : lrd->captures()) {
                    if (!cap.capturesVariable()) continue;
                    const auto* vd = dyn_cast_or_null<VarDecl>(cap.getCapturedVar());
                    if (!vd) continue;
                    const VarDecl* canon = vd->getCanonicalDecl();
                    const bool is_tracked = is_tracked_slot_type(context, vd->getType());
                    if (cap.getCaptureKind() == LCK_ByRef && is_tracked) {
                        ref_tracked.push_back(canon);
                    } else if (cap.getCaptureKind() == LCK_ByRef &&
                               (is_local_stack_var(vd) ||
                                (vd->getType()->isReferenceType() &&
                                 state.ref_prov.lookup(canon)))) {
                        has_other_local = true;
                    } else if (cap.getCaptureKind() == LCK_ByCopy &&
                               is_tracked_ptr_type(vd->getType()) &&
                               state.ptr_prov.lookup(canon)) {
                        has_other_local = true;
                    } else if (cap.getCaptureKind() == LCK_ByCopy &&
                               is_tracked_rw_type(vd->getType()) &&
                               state.rw_prov.lookup(canon)) {
                        has_other_local = true;
                    } else if (cap.getCaptureKind() == LCK_ByCopy &&
                               type_can_hold_stack_prov(context, vd->getType())) {
                        if (auto ait = state.agg_prov.find(canon);
                            ait != state.agg_prov.end() && !ait->second.empty()) {
                            has_other_local = true;
                        }
                    }
                }
                for (const VarDecl* v : ref_tracked) {
                    apply_weak_local_taint_to_slot(context, state, TrackedSlot{v, {}, false},
                                                   v->getType(), has_other_local);
                }
            };

            const bool is_std_invoke_call =
                callee && callee->getIdentifier() &&
                (callee->getName() == "invoke" || callee->getName() == "invoke_r") &&
                is_in_std_namespace(callee->getDeclContext()) && call->getNumArgs() >= 1;
            llvm::SmallVector<const Expr*, 8> args(call->arguments().begin(),
                                                   call->arguments().end());
            if (is_std_invoke_call && !resolved_targets.empty()) {
                for (const ResolvedCallTarget& target : resolved_targets) {
                    const FunctionDecl* fn = target.callee;
                    if (!fn) continue;
                    apply_lambda_ref_capture_taint(fn);
                    const Expr* mutable_receiver = nullptr;
                    if (const auto* md = dyn_cast<CXXMethodDecl>(fn);
                        md && !md->isStatic() && !md->isExplicitObjectMemberFunction() &&
                        !md->isConst() && target.receiver) {
                        const Expr* recv_expr = target.receiver;
                        if (const Expr* inner = unwrap_inline_ref_wrapper(recv_expr)) {
                            recv_expr = inner;
                        }
                        if (const Expr* stripped_r = strip_wrappers(recv_expr)) {
                            if (const auto* uo = dyn_cast<UnaryOperator>(stripped_r);
                                uo && uo->getOpcode() == UO_AddrOf) {
                                recv_expr = uo->getSubExpr();
                                stripped_r = strip_wrappers(recv_expr);
                            } else if (const auto* rc = dyn_cast<CallExpr>(stripped_r)) {
                                if (const FunctionDecl* rfn = rc->getDirectCallee();
                                    rfn && rfn->getIdentifier() &&
                                    is_in_std_namespace(rfn->getDeclContext()) &&
                                    rc->getNumArgs() == 1 &&
                                    (rfn->getName() == "addressof" || rfn->getName() == "move" ||
                                     rfn->getName() == "forward")) {
                                    recv_expr = rc->getArg(0);
                                    stripped_r = strip_wrappers(recv_expr);
                                }
                            }
                            if (stripped_r &&
                                !stripped_r->getType().getNonReferenceType()->isPointerType()) {
                                mutable_receiver = recv_expr;
                            }
                        }
                    }
                    apply_call_arg_mutations(context, args, fn, target.arg_offset, state, prov_ctx,
                                             mutable_receiver);
                }
                return;
            }

            apply_lambda_ref_capture_taint(callee);

            const unsigned arg_offset = call_expr_param_arg_offset(call, callee);
            const Expr* mutable_receiver = nullptr;
            if (isa<CXXOperatorCallExpr>(call)) {
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                    md && !md->isStatic() && !md->isExplicitObjectMemberFunction() &&
                    !md->isConst() && call->getNumArgs() > 0) {
                    mutable_receiver = call->getArg(0);
                }
            } else if (const auto* mce = dyn_cast<CXXMemberCallExpr>(call)) {
                if (const CXXMethodDecl* md = mce->getMethodDecl();
                    md && !md->isStatic() && !md->isExplicitObjectMemberFunction() &&
                    !md->isConst()) {
                    mutable_receiver = mce->getImplicitObjectArgument();
                }
            }
            apply_call_arg_mutations(context, args, callee, arg_offset, state, prov_ctx,
                                     mutable_receiver);
            return;
        }

        for (const Stmt* child : s->children()) {
            if (child) {
                eval_stack_stmt(child, current_fn, state, collect, cfg_stmts, unevaluated_stmts,
                                false, default_depth);
            }
        }
    }

    void eval_stack_cfg_elem(const CFGElement& elem,
                             const FunctionDecl* current_fn,
                             StackProvState& cur,
                             bool collect,
                             const llvm::DenseSet<const Stmt*>& cfg_stmts,
                             const llvm::DenseSet<const Stmt*>& unevaluated_stmts) {
        if (const auto cs = elem.getAs<CFGStmt>()) {
            eval_stack_stmt(cs->getStmt(), current_fn, cur, collect, cfg_stmts, unevaluated_stmts,
                            true);
        } else if (const auto init_elem = elem.getAs<CFGInitializer>()) {
            if (const CXXCtorInitializer* ci = init_elem->getInitializer()) {
                if (const Expr* init_expr = ci->getInit()) {
                    eval_stack_stmt(init_expr, current_fn, cur, collect, cfg_stmts,
                                    unevaluated_stmts, false);
                }
            }
        } else if (const auto dtor = elem.getAs<CFGAutomaticObjDtor>()) {
            if (const VarDecl* vd = dtor->getVarDecl()) {
                const VarDecl* canon = vd->getCanonicalDecl();
                cur.ptr_prov.erase(canon);
                cur.rw_prov.erase(canon);
                cur.ref_prov.erase(canon);
                cur.ref_alias.erase(canon);
                cur.ptr_to_var.erase(canon);
                cur.agg_prov.erase(canon);
            }
        }
    }

    void analyze_stack_provenance_cfg(const FunctionDecl* fn) {
        if (!fn || !fn->doesThisDeclarationHaveABody() || fn->isDependentContext()) return;
        if (!analyzed_stack_cfg_fns.insert(fn).second) return;
        Stmt* body = fn->getBody();
        if (!body) return;
        if (!safecpp_plugin::is_in_scope(context, checkout, fn->getLocation())) return;

        StackEscapeBoundaryDetector detector(context, detached_thread_ctors);
        if (const auto* ctor_fn = dyn_cast<CXXConstructorDecl>(fn)) {
            for (const CXXCtorInitializer* ci : ctor_fn->inits()) {
                if (ci && ci->getInit()) {
                    detector.TraverseStmt(const_cast<Expr*>(ci->getInit()));
                }
            }
        }
        detector.TraverseStmt(body);
        if (!detector.has_boundary()) return;

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = false;
        opts.AddLifetime = false;
        opts.AddInitializers = isa<CXXConstructorDecl>(fn);

        const std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, body, &context, opts);
        if (!cfg || cfg->getNumBlockIDs() == 0 || cfg->getNumBlockIDs() > 4096) return;
        const unsigned num_blocks = cfg->getNumBlockIDs();

        llvm::BitVector reachable(num_blocks, false);
        llvm::SmallVector<const CFGBlock*, 64> stack;
        stack.push_back(&cfg->getEntry());
        reachable.set(cfg->getEntry().getBlockID());
        while (!stack.empty()) {
            const CFGBlock* b = stack.pop_back_val();
            const auto* consteval_if = dyn_cast_or_null<IfStmt>(b->getTerminatorStmt());
            const bool skip_consteval = consteval_if && consteval_if->isConsteval();
            const unsigned active_idx =
                (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;
            unsigned succ_idx = 0;
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                if (skip_consteval && succ_idx != active_idx) {
                    ++succ_idx;
                    continue;
                }
                const CFGBlock* s = succ.getReachableBlock();
                if (s && !reachable.test(s->getBlockID())) {
                    reachable.set(s->getBlockID());
                    stack.push_back(s);
                }
                ++succ_idx;
            }
        }

        llvm::DenseSet<const Stmt*> cfg_stmts;
        llvm::DenseSet<const Stmt*> unevaluated_stmts;
        if (const auto* ctor_fn = dyn_cast<CXXConstructorDecl>(fn)) {
            for (const CXXCtorInitializer* ci : ctor_fn->inits()) {
                if (ci && ci->getInit()) {
                    collect_unevaluated_stmts(ci->getInit(), unevaluated_stmts);
                }
            }
        }
        collect_unevaluated_stmts(body, unevaluated_stmts);
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            for (const CFGElement& elem : *b) {
                if (const auto cs = elem.getAs<CFGStmt>()) {
                    cfg_stmts.insert(cs->getStmt());
                }
            }
        }

        std::vector<StackProvState> in_states(num_blocks);
        const unsigned entry_bid = cfg->getEntry().getBlockID();
        in_states[entry_bid].initialized = true;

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

            StackProvState cur = in_states[bid];
            for (const CFGElement& elem : *b) {
                eval_stack_cfg_elem(elem, fn, cur, /*collect=*/false, cfg_stmts, unevaluated_stmts);
            }
            if (const Stmt* tc = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(tc)) {
                    eval_stack_stmt(tc, fn, cur, /*collect=*/false, cfg_stmts, unevaluated_stmts,
                                    true);
                }
            }

            if (!b->hasNoReturnElement()) {
                const auto* consteval_if = dyn_cast_or_null<IfStmt>(b->getTerminatorStmt());
                const bool skip_consteval = consteval_if && consteval_if->isConsteval();
                const unsigned active_idx =
                    (skip_consteval && consteval_if->isNegatedConsteval()) ? 0u : 1u;
                unsigned succ_idx = 0;
                for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                    if (skip_consteval && succ_idx != active_idx) {
                        ++succ_idx;
                        continue;
                    }
                    const CFGBlock* s = succ.getReachableBlock();
                    if (s && reachable.test(s->getBlockID())) {
                        const unsigned sid = s->getBlockID();
                        if (in_states[sid].join_from(cur)) {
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

        // Collection pass over converged states.
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            if (!in_states[b->getBlockID()].initialized) continue;

            StackProvState cur = in_states[b->getBlockID()];
            for (const CFGElement& elem : *b) {
                eval_stack_cfg_elem(elem, fn, cur, /*collect=*/true, cfg_stmts, unevaluated_stmts);
            }
            if (const Stmt* tc = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(tc)) {
                    eval_stack_stmt(tc, fn, cur, /*collect=*/true, cfg_stmts, unevaluated_stmts,
                                    true);
                }
            }
        }
    }

public:
    static constexpr llvm::StringLiteral gate_name = "concurrency";
    safecpp_plugin::GateWarnings warnings;

    ConcurrencyGateVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    // Skip unevaluated operands (sizeof, alignof, noexcept, decltype, typeof,
    // requires-expressions, static_assert, and non-polymorphic typeid).
    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
    bool TraverseCXXTypeidExpr(CXXTypeidExpr* te) {
        if (!te || !te->isPotentiallyEvaluated() || te->isTypeOperand()) return true;
        return TraverseStmt(te->getExprOperand());
    }
    bool TraverseRequiresExpr(RequiresExpr*) { return true; }
    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
    bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
    bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
    bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }
    bool TraverseStaticAssertDecl(StaticAssertDecl*) { return true; }

    // Skip discarded `if constexpr` branches and compile-time-only `if consteval`
    // branches while preserving temp-lock checks on init and non-discarded branches.
    bool TraverseIfStmt(IfStmt* s) {
        if (!s) return true;
        if (s->isConsteval()) {
            Stmt* active_branch = s->isNegatedConsteval() ? s->getThen() : s->getElse();
            check_discarded_stmt_for_temp_lock(active_branch);
            return active_branch ? TraverseStmt(active_branch) : true;
        }
        if (s->isConstexpr()) {
            if (std::optional<Stmt*> non_discarded = s->getNondiscardedCase(context)) {
                check_discarded_stmt_for_temp_lock(s->getInit());
                if (Stmt* init = s->getInit()) {
                    if (!TraverseStmt(init)) return false;
                }
                if (DeclStmt* cond_var = s->getConditionVariableDeclStmt()) {
                    if (!TraverseStmt(cond_var)) return false;
                }
                if (Stmt* branch = *non_discarded) {
                    check_discarded_stmt_for_temp_lock(branch);
                    if (!TraverseStmt(branch)) return false;
                }
                return true;
            }
        }
        return RecursiveASTVisitor<ConcurrencyGateVisitor>::TraverseIfStmt(s);
    }

    bool TraverseFunctionDecl(FunctionDecl* fn) {
        if (fn && fn->getIdentifier() && is_in_std_namespace(fn->getDeclContext())) {
            const llvm::StringRef name = fn->getName();
            if (name == "invoke" || name == "invoke_r" || name.starts_with("__invoke")) {
                return true;
            }
        }
        return RecursiveASTVisitor<ConcurrencyGateVisitor>::TraverseFunctionDecl(fn);
    }

    bool TraverseCXXMethodDecl(CXXMethodDecl* md) {
        if (md && md->getOverloadedOperator() == OO_Call &&
            is_std_record_named(md->getParent(), "reference_wrapper")) {
            return true;
        }
        return RecursiveASTVisitor<ConcurrencyGateVisitor>::TraverseCXXMethodDecl(md);
    }

    bool VisitFunctionDecl(const FunctionDecl* fn) {
        if (!fn) return true;
        if (has_any_annotation(fn, kAnnSignalHandler)) {
            signal_handlers.insert(fn->getDefinition() ? fn->getDefinition()
                                                       : fn->getCanonicalDecl());
        }
        if (fn->doesThisDeclarationHaveABody() && !fn->isDependentContext()) {
            // Pre-scan via CFG reaching-constructions for detached std::thread /
            // std::jthread objects.
            analyze_thread_detach_cfg(fn);

            // Run flow-sensitive CFG stack-provenance analysis for functions
            // containing stack-checked spawn boundaries.
            analyze_stack_provenance_cfg(fn);

            // Run CFG mutex check on this function.
            analyze_mutex_cfg(fn);
        }
        return true;
    }

    bool VisitLambdaExpr(const LambdaExpr* lambda) {
        if (!lambda) return true;
        if (const FunctionTemplateDecl* ftd = lambda->getDependentCallOperator()) {
            for (FunctionDecl* spec : ftd->specializations()) {
                if (!spec || !spec->doesThisDeclarationHaveABody()) continue;
                if (visited_lambda_specs.insert(spec).second) {
                    TraverseDecl(spec);
                }
            }
        }
        return true;
    }

    // Check (a) for std::thread / std::jthread / SAFECPP_SPAWN_THREAD constructors.
    bool VisitCXXConstructExpr(const CXXConstructExpr* ctor) {
        if (!ctor) return true;
        const CXXConstructorDecl* cd = ctor->getConstructor();
        if (!cd) return true;
        if (cd->isCopyOrMoveConstructor() || ctor->getNumArgs() == 0) return true;

        const CXXRecordDecl* parent = cd->getParent();
        const bool is_std_thread_like = is_std_thread_record(parent);
        const bool is_annotated_spawn = has_any_annotation(cd, kAnnSpawnThread);
        if (!is_std_thread_like && !is_annotated_spawn) return true;

        const bool check_stack =
            is_annotated_spawn || (is_std_thread_like && detached_thread_ctors.count(ctor));
        for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
            const bool param_ref = is_annotated_spawn && param_is_explicit_ref(cd, i);
            check_thread_arg(ctor->getArg(i), ctor->getBeginLoc(), ctor->getSourceRange(),
                             check_stack, /*is_pthread_arg=*/false, param_ref);
        }
        return true;
    }

    // Check (a), (b), and (c) registration for CallExpr.
    bool VisitCallExpr(const CallExpr* call) {
        if (!call) return true;
        const auto targets = resolve_call_targets(context, call);
        if (targets.empty()) return true;

        const auto* mce = dyn_cast<CXXMemberCallExpr>(call);
        for (const ResolvedCallTarget& target : targets) {
            const FunctionDecl* fn = target.callee;
            if (!fn) continue;
            const unsigned arg_offset = target.arg_offset;

            // Check (a): SAFECPP_SPAWN_THREAD functions/methods.
            if (has_any_annotation(fn, kAnnSpawnThread)) {
                for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                    const unsigned param_idx = i - arg_offset;
                    if (target.via_std_invoke) {
                        check_invoked_thread_arg(call->getArg(i), fn, param_idx,
                                                 call->getExprLoc(), call->getSourceRange(),
                                                 /*check_stack=*/true, /*is_pthread_arg=*/false);
                    } else {
                        const bool param_ref = param_is_explicit_ref(fn, param_idx);
                        check_thread_arg(call->getArg(i), call->getExprLoc(),
                                         call->getSourceRange(), /*check_stack=*/true,
                                         /*is_pthread_arg=*/false, param_ref);
                    }
                }
            }

            // Check (b): std::atomic / std::atomic_ref member calls (direct or via PMF).
            if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
                if (md->getIdentifier() &&
                    (is_std_atomic_record(md->getParent()) ||
                     (mce && is_std_atomic_record(get_member_call_receiver_record(mce))) ||
                     (target.receiver &&
                      is_std_atomic_record(get_receiver_record(target.receiver))))) {
                    const llvm::StringRef mname = md->getName();
                    if (mname == "load") {
                        check_atomic_load_order(call, arg_offset + 0);
                    } else if (mname == "store") {
                        check_atomic_store_order(call, arg_offset + 1);
                    } else if (mname == "compare_exchange_weak" ||
                               mname == "compare_exchange_strong") {
                        if (call->getNumArgs() >= arg_offset + 4) {
                            check_atomic_cmpxchg_order(call, arg_offset + 2, arg_offset + 3);
                        }
                    }
                }
                continue;
            }

            if (!fn->getIdentifier()) continue;
            const llvm::StringRef name = fn->getName();

            // Check (a): std::async
            if (name == "async" && is_in_std_namespace(fn->getDeclContext())) {
                const bool is_deferred_only =
                    call->getNumArgs() >= arg_offset + 2 &&
                    is_provably_deferred_launch(context, call->getArg(arg_offset));
                if (!is_deferred_only) {
                    for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                        check_thread_arg(call->getArg(i), call->getExprLoc(),
                                         call->getSourceRange(), /*check_stack=*/false,
                                         /*is_pthread_arg=*/false, /*param_is_lval_ref=*/false);
                    }
                }
            }

            // Check (a): pthread_create(thread, attr, start_routine, arg)
            if (name == "pthread_create" && is_global_or_std_context(fn->getDeclContext())) {
                if (call->getNumArgs() >= arg_offset + 4) {
                    if (target.via_std_invoke) {
                        check_invoked_thread_arg(call->getArg(arg_offset + 3), fn, 3,
                                                 call->getExprLoc(), call->getSourceRange(),
                                                 /*check_stack=*/true, /*is_pthread_arg=*/true);
                    } else {
                        check_thread_arg(call->getArg(arg_offset + 3), call->getExprLoc(),
                                         call->getSourceRange(), /*check_stack=*/true,
                                         /*is_pthread_arg=*/true, /*param_is_lval_ref=*/false);
                    }
                }
            }

            // Check (b): free atomic functions and atomic_thread_fence
            if (is_global_or_std_context(fn->getDeclContext())) {
                if (name == "atomic_thread_fence") {
                    check_atomic_fence_order(call, arg_offset + 0);
                } else if (name == "atomic_load_explicit") {
                    check_atomic_load_order(call, arg_offset + 1);
                } else if (name == "atomic_store_explicit") {
                    check_atomic_store_order(call, arg_offset + 2);
                } else if (name == "atomic_compare_exchange_weak_explicit" ||
                           name == "atomic_compare_exchange_strong_explicit") {
                    check_atomic_cmpxchg_order(call, arg_offset + 3, arg_offset + 4);
                }
            }

            // Check (c): signal(sig, handler)
            if (name == "signal" && is_global_or_std_context(fn->getDeclContext())) {
                if (call->getNumArgs() >= arg_offset + 2) {
                    register_signal_handlers(call->getArg(arg_offset + 1));
                }
            }
        }

        return true;
    }

    void register_signal_handlers(const Expr* e) {
        for (const FunctionDecl* handler : extract_handler_functions(context, e)) {
            signal_handlers.insert(handler);
        }
    }

    // Check (c): sa.sa_handler = fn / sa.sa_sigaction = fn
    bool VisitBinaryOperator(const BinaryOperator* bo) {
        if (!bo || bo->getOpcode() != BO_Assign) return true;
        const Expr* lhs = strip_wrappers(bo->getLHS());
        if (const auto* me = dyn_cast_or_null<MemberExpr>(lhs)) {
            if (const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
                is_sigaction_handler_field(fd)) {
                register_signal_handlers(bo->getRHS());
            }
        }
        return true;
    }

    // Check (c): aggregate initialization `struct sigaction sa = { .sa_handler = fn };`
    bool VisitInitListExpr(const InitListExpr* ile) {
        if (!ile) return true;
        if (!ile->isSemanticForm()) {
            ile = ile->getSemanticForm();
            if (!ile) return true;
        }
        const RecordDecl* rd = ile->getType()->getAsRecordDecl();
        if (!rd) return true;
        if (rd->isUnion()) {
            if (const FieldDecl* fd = ile->getInitializedFieldInUnion()) {
                if (is_sigaction_handler_field(fd) && ile->getNumInits() == 1) {
                    register_signal_handlers(ile->getInit(0));
                }
            }
            return true;
        }
        unsigned idx = 0;
        if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
            idx += cxx_rd->getNumBases();
        }
        for (const FieldDecl* fd : rd->fields()) {
            if (fd->isUnnamedBitField()) continue;
            if (idx >= ile->getNumInits()) break;
            if (is_sigaction_handler_field(fd)) {
                register_signal_handlers(ile->getInit(idx));
            }
            ++idx;
        }
        return true;
    }

    // Check (d.1): unnamed temporary lock guards as discarded full-expression statements.
    bool VisitCompoundStmt(const CompoundStmt* cs) {
        if (!cs) return true;
        for (const Stmt* s : cs->body()) {
            check_discarded_stmt_for_temp_lock(s);
        }
        return true;
    }

    bool VisitIfStmt(const IfStmt* s) {
        if (!s) return true;
        check_discarded_stmt_for_temp_lock(s->getInit());
        check_discarded_stmt_for_temp_lock(s->getThen());
        check_discarded_stmt_for_temp_lock(s->getElse());
        return true;
    }

    bool VisitWhileStmt(const WhileStmt* s) {
        if (!s) return true;
        check_discarded_stmt_for_temp_lock(s->getBody());
        return true;
    }

    bool VisitDoStmt(const DoStmt* s) {
        if (!s) return true;
        check_discarded_stmt_for_temp_lock(s->getBody());
        return true;
    }

    bool VisitForStmt(const ForStmt* s) {
        if (!s) return true;
        check_discarded_stmt_for_temp_lock(s->getInit());
        check_discarded_stmt_for_temp_lock(s->getInc());
        check_discarded_stmt_for_temp_lock(s->getBody());
        return true;
    }

    bool VisitSwitchCase(const SwitchCase* s) {
        if (!s) return true;
        check_discarded_stmt_for_temp_lock(s->getSubStmt());
        return true;
    }

    bool VisitLabelStmt(const LabelStmt* s) {
        if (!s) return true;
        check_discarded_stmt_for_temp_lock(s->getSubStmt());
        return true;
    }

    // Post-traversal pass: analyze all collected signal handlers so forward
    // declarations registered before their definitions are covered.
    bool finish() {
        for (const FunctionDecl* fn : signal_handlers) {
            const FunctionDecl* def = fn ? fn->getDefinition() : nullptr;
            if (!def || !def->hasBody()) continue;
            if (!safecpp_plugin::is_in_scope(context, checkout, def->getLocation())) continue;
            llvm::SmallPtrSet<const FunctionDecl*, 16> active;
            scan_signal_callee(def, /*depth=*/0, def->getLocation(), def->getSourceRange(), active);
        }
        return true;
    }
};

using ConcurrencyGateAction =
    safecpp_plugin::GateAction<ConcurrencyGateVisitor, &ConcurrencyGateVisitor::finish>;

static FrontendPluginRegistry::Add<ConcurrencyGateAction> safecpp_concurrency_gate_registration(
    "safecpp-concurrency-gate",
    "Detect cross-thread Send/Sync and stack-address bugs, atomic memory_order misuse, "
    "async-signal-unsafe signal handlers, and mutex/lock misuse");

}  // namespace
