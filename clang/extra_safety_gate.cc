#include "gate_common.h"

#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecordLayout.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/StmtCXX.h"
#include "clang/AST/Type.h"
#include "clang/Analysis/CFG.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/Diagnostic.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Basic/TargetInfo.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <deque>
#include <functional>
#include <limits>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace {

using namespace clang;

enum DiagKind : unsigned {
    kConstCast = 1,
    kObjectSlicing = 2,
    kPolymorphicNonVirtualDtor = 3,
    kUnboundedScanf = 4,
    kWeakPrng = 5,
    kVariadicDef = 6,
    kMemcpyIdentical = 7,
    kMemsetZeroLength = 8,
    kOptionalUnwrap = 9,
    kOutParamUninit = 10,
    kPaddingLeak = 11,
};

constexpr llvm::StringLiteral kWarnConstCast =
    "const_cast removes cv-qualification and risks undefined behavior";
constexpr llvm::StringLiteral kWarnObjectSlicing =
    "object slicing drops derived subobject when copying or assigning by value";
constexpr llvm::StringLiteral kWarnPolymorphicNonVirtualDtor =
    "deleting polymorphic object through class without virtual destructor";
constexpr llvm::StringLiteral kWarnUnboundedScanf =
    "unbounded string specifier in scanf-family function";
constexpr llvm::StringLiteral kWarnWeakPrng =
    "call to weak PRNG; use a cryptographically secure RNG";
constexpr llvm::StringLiteral kWarnVariadicDef =
    "C-style variadic function bypasses type safety; use variadic templates";
constexpr llvm::StringLiteral kWarnMemcpyIdentical =
    "memcpy with identical source and destination; use memmove";
constexpr llvm::StringLiteral kWarnMemsetZeroLength =
    "memset called with zero length (arguments may be transposed)";
constexpr llvm::StringLiteral kWarnOptionalUnwrap =
    "unchecked dereference of optional/expected value";
constexpr llvm::StringLiteral kWarnOutParamUninit =
    "SAFECPP_OUT_PARAM parameter may be left uninitialized on return";
constexpr llvm::StringLiteral kWarnPaddingLeak =
    "raw byte operation on struct with padding bytes may leak uninitialized memory";

// ============================================================================
// Shared AST Helpers
// ============================================================================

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

bool is_global_or_std_free_function(const FunctionDecl* fn) {
    if (!fn || isa<CXXMethodDecl>(fn)) return false;
    return is_global_or_std_context(fn->getDeclContext());
}

bool is_evaluated_vla_sizeof(const UnaryExprOrTypeTraitExpr* uett) {
    if (!uett || uett->getKind() != UETT_SizeOf) return false;
    const QualType arg_ty =
        uett->isArgumentType()
            ? uett->getArgumentType()
            : (uett->getArgumentExpr() ? uett->getArgumentExpr()->getType() : QualType());
    return !arg_ty.isNull() && !arg_ty->isDependentType() &&
           arg_ty.getNonReferenceType()->isArrayType() &&
           arg_ty->isVariablyModifiedType();
}

void collect_syntactic_vla_size_exprs(const TypeSourceInfo* tsi,
                                      llvm::SmallVectorImpl<const Expr*>& out) {
    if (!tsi) return;
    TypeLoc tl = tsi->getTypeLoc();
    while (!tl.isNull()) {
        tl = tl.getUnqualifiedLoc();
        if (auto ptl = tl.getAs<ParenTypeLoc>()) {
            tl = ptl.getInnerLoc();
            continue;
        }
        if (auto atl = tl.getAs<AttributedTypeLoc>()) {
            tl = atl.getModifiedLoc();
            continue;
        }
        if (auto arr_tl = tl.getAs<ArrayTypeLoc>()) {
            if (auto vla_tl = arr_tl.getAs<VariableArrayTypeLoc>()) {
                if (const Expr* sz = vla_tl.getSizeExpr()) {
                    out.push_back(sz);
                }
            }
            tl = arr_tl.getElementLoc();
            continue;
        }
        break;
    }
}

// Collect all statements inside unevaluated contexts so CFG evaluation ignores them.
class UnevaluatedStmtCollector : public RecursiveASTVisitor<UnevaluatedStmtCollector> {
    const ASTContext& context;
    llvm::DenseSet<const Stmt*>& out;
    bool in_unevaluated = false;

    void mark_subtree(Stmt* s) {
        if (!s) return;
        const bool prev = in_unevaluated;
        in_unevaluated = true;
        out.insert(s);
        RecursiveASTVisitor<UnevaluatedStmtCollector>::TraverseStmt(s);
        in_unevaluated = prev;
    }

    void mark_type_loc(TypeSourceInfo* tsi) {
        if (!tsi) return;
        const bool prev = in_unevaluated;
        in_unevaluated = true;
        RecursiveASTVisitor<UnevaluatedStmtCollector>::TraverseTypeLoc(tsi->getTypeLoc());
        in_unevaluated = prev;
    }

public:
    UnevaluatedStmtCollector(const ASTContext& context, llvm::DenseSet<const Stmt*>& out)
        : context(context), out(out) {}

    void collect_for_function(const FunctionDecl* fn) {
        if (!fn) return;
        if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fn)) {
            for (const CXXCtorInitializer* init : ctor->inits()) {
                if (init && init->getInit()) {
                    TraverseStmt(init->getInit());
                }
            }
        }
        if (Stmt* body = fn->getBody()) {
            TraverseStmt(body);
        }
    }

    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc tl, bool traverse_qualifier = true) {
        if (tl.isNull()) return true;
        const bool prev = in_unevaluated;
        in_unevaluated = true;
        const bool res = RecursiveASTVisitor<UnevaluatedStmtCollector>::TraverseDecltypeTypeLoc(
            tl, traverse_qualifier);
        in_unevaluated = prev;
        return res;
    }

    bool TraverseDecltypeType(DecltypeType* type, bool traverse_qualifier = true) {
        if (!type) return true;
        const bool prev = in_unevaluated;
        in_unevaluated = true;
        const bool res = RecursiveASTVisitor<UnevaluatedStmtCollector>::TraverseDecltypeType(
            type, traverse_qualifier);
        in_unevaluated = prev;
        return res;
    }

    bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc tl, bool traverse_qualifier = true) {
        if (tl.isNull()) return true;
        const bool prev = in_unevaluated;
        in_unevaluated = true;
        const bool res = RecursiveASTVisitor<UnevaluatedStmtCollector>::TraverseTypeOfExprTypeLoc(
            tl, traverse_qualifier);
        in_unevaluated = prev;
        return res;
    }

    bool TraverseTypeOfExprType(TypeOfExprType* type, bool traverse_qualifier = true) {
        if (!type) return true;
        const bool prev = in_unevaluated;
        in_unevaluated = true;
        const bool res = RecursiveASTVisitor<UnevaluatedStmtCollector>::TraverseTypeOfExprType(
            type, traverse_qualifier);
        in_unevaluated = prev;
        return res;
    }

    bool TraverseStmt(Stmt* s) {
        if (!s) return true;
        if (in_unevaluated) {
            out.insert(s);
            return RecursiveASTVisitor::TraverseStmt(s);
        }
        if (auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(s)) {
            if (is_evaluated_vla_sizeof(uett)) {
                return RecursiveASTVisitor::TraverseStmt(s);
            }
            if (!uett->isArgumentType()) {
                mark_subtree(uett->getArgumentExpr());
            } else {
                mark_type_loc(uett->getArgumentTypeInfo());
            }
            return true;
        }
        if (auto* ne = dyn_cast<CXXNoexceptExpr>(s)) {
            mark_subtree(ne->getOperand());
            return true;
        }
        if (auto* re = dyn_cast<RequiresExpr>(s)) {
            mark_subtree(re);
            return true;
        }
        if (auto* et = dyn_cast<ExpressionTraitExpr>(s)) {
            mark_subtree(et->getQueriedExpression());
            return true;
        }
        if (auto* ti = dyn_cast<CXXTypeidExpr>(s)) {
            if (!ti->isTypeOperand()) {
                if (!ti->isPotentiallyEvaluated()) {
                    mark_subtree(ti->getExprOperand());
                    return true;
                }
            } else {
                mark_type_loc(ti->getTypeOperandSourceInfo());
                return true;
            }
        }
        if (auto* call = dyn_cast<CallExpr>(s)) {
            if (call->isUnevaluatedBuiltinCall(context)) {
                mark_subtree(call);
                return true;
            }
        }
        if (auto* gse = dyn_cast<GenericSelectionExpr>(s)) {
            if (gse->isExprPredicate()) {
                mark_subtree(gse->getControllingExpr());
            } else {
                mark_type_loc(gse->getControllingType());
            }
            for (const GenericSelectionExpr::Association assoc : gse->associations()) {
                mark_type_loc(assoc.getTypeSourceInfo());
                if (!gse->isResultDependent() && assoc.isSelected()) {
                    TraverseStmt(assoc.getAssociationExpr());
                } else {
                    mark_subtree(assoc.getAssociationExpr());
                }
            }
            return true;
        }
        if (auto* ce = dyn_cast<ChooseExpr>(s)) {
            if (Expr* cond = ce->getCond()) {
                TraverseStmt(cond);
            }
            if (!ce->isConditionDependent()) {
                if (Expr* chosen = ce->getChosenSubExpr()) {
                    TraverseStmt(chosen);
                }
                Expr* unselected = ce->isConditionTrue() ? ce->getRHS() : ce->getLHS();
                mark_subtree(unselected);
            } else {
                mark_subtree(ce->getLHS());
                mark_subtree(ce->getRHS());
            }
            return true;
        }
        if (auto* lam = dyn_cast<LambdaExpr>(s)) {
            for (Expr* ci : lam->capture_inits()) {
                TraverseStmt(ci);
            }
            return true;
        }
        return RecursiveASTVisitor::TraverseStmt(s);
    }
};

// ============================================================================
// Check 2 Helpers: Object Slicing
// ============================================================================

bool is_std_slicing_passthrough_call(const CallExpr* call) {
    if (!call || call->getNumArgs() != 1) return false;
    const FunctionDecl* fn = call->getDirectCallee();
    if (!fn || isa<CXXMethodDecl>(fn) || !fn->getIdentifier() || !fn->isInStdNamespace()) {
        return false;
    }
    const llvm::StringRef name = fn->getName();
    if (name == "addressof") {
        return fn->getReturnType()->isPointerType();
    }
    if (!fn->getReturnType()->isReferenceType()) return false;
    return name == "move" || name == "forward" || name == "as_const" ||
           name == "move_if_noexcept" || name == "forward_like";
}

bool has_derived_to_base_conversion(const Expr* expr, unsigned depth = 0) {
    if (!expr || depth > 32) return false;
    if (const auto* cast = dyn_cast<CastExpr>(expr)) {
        const CastKind ck = cast->getCastKind();
        if (ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase) {
            return true;
        }
        if (ck == CK_NoOp || ck == CK_LValueToRValue) {
            return has_derived_to_base_conversion(cast->getSubExpr(), depth + 1);
        }
        return false;
    }
    if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(expr)) {
        return has_derived_to_base_conversion(mte->getSubExpr(), depth + 1);
    }
    if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
        return has_derived_to_base_conversion(bte->getSubExpr(), depth + 1);
    }
    if (const auto* fe = dyn_cast<FullExpr>(expr)) {
        return has_derived_to_base_conversion(fe->getSubExpr(), depth + 1);
    }
    if (const auto* paren = dyn_cast<ParenExpr>(expr)) {
        return has_derived_to_base_conversion(paren->getSubExpr(), depth + 1);
    }
    if (const auto* ove = dyn_cast<OpaqueValueExpr>(expr)) {
        return has_derived_to_base_conversion(ove->getSourceExpr(), depth + 1);
    }
    if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(expr)) {
        return has_derived_to_base_conversion(dae->getExpr(), depth + 1);
    }
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(expr)) {
        return has_derived_to_base_conversion(die->getExpr(), depth + 1);
    }
    if (const auto* ile = dyn_cast<InitListExpr>(expr)) {
        if (ile->isTransparent() && ile->getNumInits() == 1) {
            return has_derived_to_base_conversion(ile->getInit(0), depth + 1);
        }
        return false;
    }
    if (const auto* cond = dyn_cast<AbstractConditionalOperator>(expr)) {
        return has_derived_to_base_conversion(cond->getTrueExpr(), depth + 1) ||
               has_derived_to_base_conversion(cond->getFalseExpr(), depth + 1);
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(expr)) {
        if (bo->getOpcode() == BO_Comma) {
            return has_derived_to_base_conversion(bo->getRHS(), depth + 1);
        }
        return false;
    }
    if (const auto* choose = dyn_cast<ChooseExpr>(expr)) {
        if (!choose->isConditionDependent()) {
            return has_derived_to_base_conversion(choose->getChosenSubExpr(), depth + 1);
        }
        return false;
    }
    if (const auto* gse = dyn_cast<GenericSelectionExpr>(expr)) {
        if (!gse->isResultDependent()) {
            return has_derived_to_base_conversion(gse->getResultExpr(), depth + 1);
        }
        return false;
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(expr)) {
        const UnaryOperatorKind op = uo->getOpcode();
        if (op == UO_Deref || op == UO_AddrOf) {
            return has_derived_to_base_conversion(uo->getSubExpr(), depth + 1);
        }
        return false;
    }
    if (const auto* ase = dyn_cast<ArraySubscriptExpr>(expr)) {
        return has_derived_to_base_conversion(ase->getBase(), depth + 1);
    }
    if (const auto* call = dyn_cast<CallExpr>(expr)) {
        if (is_std_slicing_passthrough_call(call)) {
            return has_derived_to_base_conversion(call->getArg(0), depth + 1);
        }
        return false;
    }
    return false;
}

bool is_this_or_base_of_this(const Expr* expr, unsigned depth = 0) {
    if (!expr || depth > 16) return false;
    if (isa<CXXThisExpr>(expr)) return true;
    if (const auto* paren = dyn_cast<ParenExpr>(expr)) {
        return is_this_or_base_of_this(paren->getSubExpr(), depth + 1);
    }
    if (const auto* cast = dyn_cast<CastExpr>(expr)) {
        const CastKind ck = cast->getCastKind();
        if (ck == CK_NoOp || ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase) {
            return is_this_or_base_of_this(cast->getSubExpr(), depth + 1);
        }
        return false;
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(expr)) {
        if (uo->getOpcode() == UO_Deref) {
            return is_this_or_base_of_this(uo->getSubExpr(), depth + 1);
        }
    }
    return false;
}

// ============================================================================
// Checks 4, 5, 7 Helpers: scanf, Weak PRNG, memcpy identical / memset(dst, nz, 0)
// ============================================================================

bool is_weak_prng(llvm::StringRef name) {
    return name == "rand" || name == "srand" || name == "random" || name == "srandom";
}

std::optional<unsigned> scanf_format_arg_index(llvm::StringRef name) {
    if (name == "scanf" || name == "vscanf") return 0;
    if (name == "fscanf" || name == "sscanf" || name == "vfscanf" || name == "vsscanf") return 1;
    return std::nullopt;
}

struct ResolvedFormatLiteral {
    const StringLiteral* literal = nullptr;
    int64_t offset = 0;
};

bool is_immutable_format_var(const VarDecl* vd) {
    if (!vd || isa<ParmVarDecl>(vd)) return false;
    if (vd->isConstexpr()) return true;
    const QualType ty = vd->getType();
    if (ty.isNull() || ty.isVolatileQualified()) return false;
    if (ty->isArrayType()) {
        return ty.isConstQualified();
    }
    if (ty->isPointerType()) {
        return ty.isConstQualified() && ty->getPointeeType().isConstQualified() &&
               !ty->getPointeeType().isVolatileQualified();
    }
    return false;
}

bool is_char_pointer_type(const ASTContext& context, QualType ty) {
    if (ty.isNull()) return false;
    ty = ty.getCanonicalType();
    if (!ty->isPointerType()) return false;
    const QualType pointee = ty->getPointeeType().getCanonicalType().getUnqualifiedType();
    if (pointee->isIncompleteType() || pointee->isDependentType() || pointee->isVoidType()) {
        return false;
    }
    return pointee->isCharType() && context.getTypeSizeInChars(pointee).getQuantity() == 1;
}

bool add_checked_format_offset(int64_t base,
                               const llvm::APSInt& delta_aps,
                               bool is_sub,
                               int64_t& out) {
    int64_t delta = 0;
    if (delta_aps.isUnsigned()) {
        if (delta_aps.getActiveBits() > 63) return false;
        delta = static_cast<int64_t>(delta_aps.getZExtValue());
    } else {
        if (delta_aps.getSignificantBits() > 64) return false;
        delta = delta_aps.getSExtValue();
    }
    if (is_sub) {
        return !__builtin_sub_overflow(base, delta, &out);
    }
    return !__builtin_add_overflow(base, delta, &out);
}

void collect_format_literals(const ASTContext& context,
                             const Expr* expr,
                             llvm::SmallVectorImpl<ResolvedFormatLiteral>& out,
                             int64_t offset,
                             unsigned depth,
                             llvm::SmallPtrSetImpl<const VarDecl*>& active_vars) {
    if (!expr || depth > 32) return;
    expr = expr->IgnoreParenImpCasts();
    if (!expr) return;
    while (expr) {
        if (const auto* cast = dyn_cast<CastExpr>(expr)) {
            const CastKind ck = cast->getCastKind();
            if (ck == CK_NoOp || ck == CK_ArrayToPointerDecay || ck == CK_LValueToRValue) {
                expr = cast->getSubExpr();
                if (expr) expr = expr->IgnoreParenImpCasts();
                continue;
            }
        } else if (const auto* fe = dyn_cast<FullExpr>(expr)) {
            expr = fe->getSubExpr();
            if (expr) expr = expr->IgnoreParenImpCasts();
            continue;
        } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(expr)) {
            expr = mte->getSubExpr();
            if (expr) expr = expr->IgnoreParenImpCasts();
            continue;
        } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
            expr = bte->getSubExpr();
            if (expr) expr = expr->IgnoreParenImpCasts();
            continue;
        }
        break;
    }
    if (!expr) return;
    if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(expr)) {
        collect_format_literals(context, dae->getExpr(), out, offset, depth + 1, active_vars);
        return;
    }
    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(expr)) {
        collect_format_literals(context, die->getExpr(), out, offset, depth + 1, active_vars);
        return;
    }
    if (const auto* ove = dyn_cast<OpaqueValueExpr>(expr)) {
        collect_format_literals(context, ove->getSourceExpr(), out, offset, depth + 1, active_vars);
        return;
    }
    if (const auto* lit = dyn_cast<StringLiteral>(expr)) {
        out.push_back(ResolvedFormatLiteral{lit, offset});
        return;
    }
    if (const auto* ile = dyn_cast<InitListExpr>(expr)) {
        if (ile->getNumInits() == 1) {
            collect_format_literals(context, ile->getInit(0), out, offset, depth + 1, active_vars);
        }
        return;
    }
    if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
        collect_format_literals(context, cond->getTrueExpr(), out, offset, depth + 1, active_vars);
        collect_format_literals(context, cond->getFalseExpr(), out, offset, depth + 1, active_vars);
        return;
    }
    if (const auto* bco = dyn_cast<BinaryConditionalOperator>(expr)) {
        collect_format_literals(context, bco->getCommon(), out, offset, depth + 1, active_vars);
        collect_format_literals(context, bco->getFalseExpr(), out, offset, depth + 1, active_vars);
        return;
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(expr)) {
        const BinaryOperatorKind op = bo->getOpcode();
        if (op == BO_Comma) {
            collect_format_literals(context, bo->getRHS(), out, offset, depth + 1, active_vars);
            return;
        }
        if (op == BO_Add || op == BO_Sub) {
            const Expr* lhs = bo->getLHS();
            const Expr* rhs = bo->getRHS();
            const Expr* ptr_op = nullptr;
            const Expr* int_op = nullptr;
            if (lhs && rhs) {
                if (rhs->getType()->isIntegerType() &&
                    is_char_pointer_type(context, lhs->getType())) {
                    ptr_op = lhs;
                    int_op = rhs;
                } else if (op == BO_Add && lhs->getType()->isIntegerType() &&
                           is_char_pointer_type(context, rhs->getType())) {
                    ptr_op = rhs;
                    int_op = lhs;
                }
            }
            if (ptr_op && int_op && !int_op->isTypeDependent() && !int_op->isValueDependent()) {
                if (const auto val = int_op->getIntegerConstantExpr(context)) {
                    int64_t next_offset = 0;
                    if (add_checked_format_offset(offset, *val, op == BO_Sub, next_offset)) {
                        collect_format_literals(
                            context, ptr_op, out, next_offset, depth + 1, active_vars);
                    }
                }
            }
            return;
        }
        return;
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(expr)) {
        if (uo->getOpcode() == UO_AddrOf) {
            const Expr* sub = uo->getSubExpr();
            if (sub) sub = sub->IgnoreParenImpCasts();
            if (const auto* ase = dyn_cast_or_null<ArraySubscriptExpr>(sub)) {
                const Expr* base = ase->getBase();
                const Expr* idx = ase->getIdx();
                const QualType elem_ty = ase->getType().getCanonicalType().getUnqualifiedType();
                if (base && idx && !idx->isTypeDependent() && !idx->isValueDependent() &&
                    elem_ty->isCharType() && is_char_pointer_type(context, base->getType())) {
                    if (const auto val = idx->getIntegerConstantExpr(context)) {
                        int64_t next_offset = 0;
                        if (add_checked_format_offset(
                                offset, *val, /*is_sub=*/false, next_offset)) {
                            collect_format_literals(
                                context, base, out, next_offset, depth + 1, active_vars);
                        }
                    }
                }
            } else if (const auto* deref = dyn_cast_or_null<UnaryOperator>(sub);
                       deref && deref->getOpcode() == UO_Deref) {
                const Expr* ptr = deref->getSubExpr();
                if (ptr && is_char_pointer_type(context, ptr->getType())) {
                    collect_format_literals(context, ptr, out, offset, depth + 1, active_vars);
                }
            }
        }
        return;
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(expr)) {
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
            if (is_immutable_format_var(vd)) {
                const VarDecl* canon = vd->getCanonicalDecl();
                if (active_vars.insert(canon).second) {
                    if (const Expr* init = vd->getAnyInitializer()) {
                        collect_format_literals(
                            context, init, out, offset, depth + 1, active_vars);
                    }
                    active_vars.erase(canon);
                }
            }
        }
        return;
    }
    if (const auto* me = dyn_cast<MemberExpr>(expr)) {
        if (const auto* vd = dyn_cast<VarDecl>(me->getMemberDecl())) {
            if (is_immutable_format_var(vd)) {
                const VarDecl* canon = vd->getCanonicalDecl();
                if (active_vars.insert(canon).second) {
                    if (const Expr* init = vd->getAnyInitializer()) {
                        collect_format_literals(
                            context, init, out, offset, depth + 1, active_vars);
                    }
                    active_vars.erase(canon);
                }
            }
        }
        return;
    }
}

const NamedDecl* unwrap_using_shadow(const NamedDecl* nd) {
    while (const auto* usd = dyn_cast_or_null<UsingShadowDecl>(nd)) {
        nd = usd->getUnderlyingDecl();
    }
    return nd;
}

QualType unique_ptr_pointer_type(const CXXRecordDecl* rd) {
    if (!rd) return QualType();
    const CXXRecordDecl* def = rd->getDefinition();
    if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return QualType();
    if (!def->isInStdNamespace() || !def->getIdentifier() || def->getName() != "unique_ptr") {
        return QualType();
    }
    ASTContext& ctx = def->getASTContext();
    const IdentifierInfo& ptr_id = ctx.Idents.get("pointer");
    for (const NamedDecl* nd : def->lookup(&ptr_id)) {
        const NamedDecl* target = unwrap_using_shadow(nd);
        if (const auto* tnd = dyn_cast_or_null<TypedefNameDecl>(target)) {
            return tnd->getUnderlyingType().getCanonicalType();
        }
    }
    const IdentifierInfo& get_id = ctx.Idents.get("get");
    for (const NamedDecl* nd : def->lookup(&get_id)) {
        const NamedDecl* target = unwrap_using_shadow(nd);
        if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(target); md && md->getNumParams() == 0) {
            return md->getReturnType().getCanonicalType();
        }
    }
    return QualType();
}

bool unique_ptr_has_builtin_pointer_type(const CXXRecordDecl* rd) {
    const QualType pty = unique_ptr_pointer_type(rd);
    return !pty.isNull() && pty->isPointerType();
}

bool has_unbounded_scanf_specifier(llvm::StringRef fmt) {
    const size_t n = fmt.size();
    size_t i = 0;
    while (i < n) {
        if (fmt[i] != '%') {
            ++i;
            continue;
        }
        ++i;
        if (i >= n) break;
        if (fmt[i] == '%') {
            ++i;
            continue;
        }

        bool suppressed = false;
        bool has_width = false;

        // Optional POSIX positional argument: digits followed by '$'
        {
            size_t j = i;
            while (j < n && std::isdigit(static_cast<unsigned char>(fmt[j]))) ++j;
            if (j > i && j < n && fmt[j] == '$') {
                i = j + 1;
            }
        }

        // Optional assignment-suppression '*'
        if (i < n && fmt[i] == '*') {
            suppressed = true;
            ++i;
        }

        // Optional maximum field width
        if (i < n && std::isdigit(static_cast<unsigned char>(fmt[i]))) {
            bool any_nonzero = false;
            while (i < n && std::isdigit(static_cast<unsigned char>(fmt[i]))) {
                if (fmt[i] != '0') any_nonzero = true;
                ++i;
            }
            if (any_nonzero) has_width = true;
        }

        // Optional length modifiers: hh, h, ll, l, j, z, t, L, q
        if (i < n) {
            const char c = fmt[i];
            if (c == 'h' || c == 'l') {
                ++i;
                if (i < n && fmt[i] == c) ++i;
            } else if (c == 'j' || c == 'z' || c == 't' || c == 'L' || c == 'q') {
                ++i;
            }
        }

        if (i >= n) break;
        const char spec = fmt[i];
        if (spec == 's' || spec == 'S') {
            if (!suppressed && !has_width) return true;
            ++i;
        } else if (spec == '[') {
            if (!suppressed && !has_width) return true;
            ++i;
            if (i < n && fmt[i] == '^') ++i;
            if (i < n && fmt[i] == ']') ++i;
            while (i < n && fmt[i] != ']') ++i;
            if (i < n && fmt[i] == ']') ++i;
        } else {
            ++i;
        }
    }
    return false;
}

struct AccessPath {
    const VarDecl* base_var = nullptr;
    bool base_this = false;
    bool addr_of = false;
    llvm::SmallVector<std::pair<const ValueDecl*, bool>, 4> members;

    bool is_valid() const { return base_var != nullptr || base_this; }

    bool operator==(const AccessPath& other) const {
        return is_valid() && other.is_valid() && base_var == other.base_var &&
               base_this == other.base_this && addr_of == other.addr_of &&
               members == other.members;
    }
};

AccessPath extract_access_path(const Expr* expr) {
    AccessPath path;
    if (!expr) return path;
    expr = expr->IgnoreParenImpCasts();
    if (const auto* uo = dyn_cast<UnaryOperator>(expr)) {
        if (uo->getOpcode() == UO_AddrOf) {
            path.addr_of = true;
            expr = uo->getSubExpr()->IgnoreParenImpCasts();
        }
    }
    while (const auto* me = dyn_cast<MemberExpr>(expr)) {
        const ValueDecl* member = me->getMemberDecl();
        if (!member) return {};
        path.members.emplace_back(cast<ValueDecl>(member->getCanonicalDecl()), me->isArrow());
        expr = me->getBase()->IgnoreParenImpCasts();
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(expr)) {
        if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
            path.base_var = vd->getCanonicalDecl();
            return path;
        }
        return {};
    }
    if (isa<CXXThisExpr>(expr)) {
        path.base_this = true;
        return path;
    }
    return {};
}

bool is_from_template_parm(const Expr* e) {
    while (e) {
        if (isa<SubstNonTypeTemplateParmExpr>(e)) return true;
        if (const auto* p = dyn_cast<ParenExpr>(e)) {
            e = p->getSubExpr();
            continue;
        }
        if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
            e = ice->getSubExpr();
            continue;
        }
        if (const auto* ce = dyn_cast<ConstantExpr>(e)) {
            e = ce->getSubExpr();
            continue;
        }
        break;
    }
    return false;
}

// ============================================================================
// Check 8 Helpers: CFG Optional/Expected Engagement Analysis
// ============================================================================

// 4-element engagement lattice:
//   Unknown (0b00) < {Empty (0b01), Engaged (0b10)} < MaybeEmpty (0b11)
// Join is bitwise OR, guaranteeing finite height (2) and monotone convergence.
enum class EngageState : uint8_t {
    Unknown = 0,
    Empty = 1,
    Engaged = 2,
    MaybeEmpty = 3,
};

inline EngageState join_engage(EngageState a, EngageState b) {
    return static_cast<EngageState>(static_cast<uint8_t>(a) | static_cast<uint8_t>(b));
}

struct OptPlaceStep {
    enum class Kind : uint8_t {
        None = 0,
        Field = 1,
        Index = 2,
    };
    Kind kind = Kind::None;
    const FieldDecl* field = nullptr;
    int64_t index = 0;

    static OptPlaceStep make_field(const FieldDecl* fd) {
        return OptPlaceStep{Kind::Field, fd, 0};
    }
    static OptPlaceStep make_index(int64_t idx) {
        return OptPlaceStep{Kind::Index, nullptr, idx};
    }

    bool is_none() const { return kind == Kind::None; }
    bool is_field() const { return kind == Kind::Field; }
    bool is_index() const { return kind == Kind::Index; }

    bool operator==(const OptPlaceStep& o) const {
        return kind == o.kind && field == o.field && index == o.index;
    }
    bool operator!=(const OptPlaceStep& o) const { return !(*this == o); }
};

struct OptPlaceKey {
    static constexpr unsigned kMaxSteps = 3;
    const ValueDecl* base = nullptr;  // nullptr represents `this`
    OptPlaceStep steps[kMaxSteps] = {};

    OptPlaceKey() = default;
    explicit OptPlaceKey(const ValueDecl* b) : base(b) {}
    OptPlaceKey(const ValueDecl* b, OptPlaceStep s0) : base(b), steps{s0, {}, {}} {}
    OptPlaceKey(const ValueDecl* b, OptPlaceStep s0, OptPlaceStep s1)
        : base(b), steps{s0, s1, {}} {}
    OptPlaceKey(const ValueDecl* b, OptPlaceStep s0, OptPlaceStep s1, OptPlaceStep s2)
        : base(b), steps{s0, s1, s2} {}

    unsigned depth() const {
        unsigned n = 0;
        while (n < kMaxSteps && !steps[n].is_none()) ++n;
        return n;
    }

    bool has_steps() const { return !steps[0].is_none(); }

    bool is_prefix_of(const OptPlaceKey& other) const {
        if (base != other.base) return false;
        const unsigned d = depth();
        if (d > other.depth()) return false;
        for (unsigned i = 0; i < d; ++i) {
            if (steps[i] != other.steps[i]) return false;
        }
        return true;
    }

    bool is_strict_prefix_of(const OptPlaceKey& other) const {
        return depth() < other.depth() && is_prefix_of(other);
    }

    std::optional<OptPlaceKey> append(OptPlaceStep step) const {
        if (step.is_none()) return *this;
        const unsigned d = depth();
        if (d >= kMaxSteps) return std::nullopt;
        OptPlaceKey res = *this;
        res.steps[d] = step;
        return res;
    }

    OptPlaceKey parent() const {
        const unsigned d = depth();
        OptPlaceKey res = *this;
        if (d > 0) res.steps[d - 1] = OptPlaceStep{};
        return res;
    }

    const FieldDecl* leaf_field() const {
        const unsigned d = depth();
        if (d > 0 && steps[d - 1].is_field()) return steps[d - 1].field;
        return nullptr;
    }

    bool operator==(const OptPlaceKey& o) const {
        if (base != o.base) return false;
        for (unsigned i = 0; i < kMaxSteps; ++i) {
            if (steps[i] != o.steps[i]) return false;
        }
        return true;
    }
    bool operator!=(const OptPlaceKey& o) const { return !(*this == o); }
};

}  // namespace

namespace llvm {
template <>
struct DenseMapInfo<OptPlaceKey> {
    static inline OptPlaceKey getEmptyKey() {
        return OptPlaceKey(reinterpret_cast<const clang::ValueDecl*>(~uintptr_t{0}));
    }
    static inline OptPlaceKey getTombstoneKey() {
        return OptPlaceKey(reinterpret_cast<const clang::ValueDecl*>(~uintptr_t{1}));
    }
    static unsigned getHashValue(const OptPlaceKey& k) {
        uintptr_t h = reinterpret_cast<uintptr_t>(k.base);
        for (unsigned i = 0; i < OptPlaceKey::kMaxSteps; ++i) {
            h = (h * 1315423911u) ^ static_cast<uintptr_t>(k.steps[i].kind);
            if (k.steps[i].is_field()) {
                h = (h * 1315423911u) ^ reinterpret_cast<uintptr_t>(k.steps[i].field);
            } else if (k.steps[i].is_index()) {
                h = (h * 1315423911u) ^ static_cast<uintptr_t>(k.steps[i].index);
            }
        }
        return static_cast<unsigned>(h ^ (h >> 32));
    }
    static bool isEqual(const OptPlaceKey& a, const OptPlaceKey& b) { return a == b; }
};
}  // namespace llvm

namespace {

const ClassTemplateSpecializationDecl* get_std_array_spec(QualType qt) {
    if (qt.isNull()) return nullptr;
    qt = qt.getNonReferenceType();
    const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
    if (!rd) return nullptr;
    const CXXRecordDecl* def = rd->getDefinition();
    if (!def) def = rd;
    if (!def->isInStdNamespace() || !def->getIdentifier() || def->getName() != "array") {
        return nullptr;
    }
    return dyn_cast<ClassTemplateSpecializationDecl>(def);
}

QualType get_std_array_elem_type(QualType qt) {
    if (const auto* spec = get_std_array_spec(qt)) {
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
            return targs[0].getAsType();
        }
    }
    return QualType();
}

std::optional<uint64_t> get_std_array_size(QualType qt) {
    if (const auto* spec = get_std_array_spec(qt)) {
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        if (targs.size() >= 2 && targs[1].getKind() == TemplateArgument::Integral) {
            return targs[1].getAsIntegral().getZExtValue();
        }
    }
    return std::nullopt;
}

QualType step_place_type(QualType cur_ty,
                         const OptPlaceStep& step,
                         bool* was_indirect = nullptr,
                         bool* was_ptr = nullptr) {
    if (was_indirect) *was_indirect = false;
    if (was_ptr) *was_ptr = false;
    if (step.is_field()) {
        if (!step.field) return QualType();
        const QualType fty = step.field->getType();
        if (was_indirect && (fty->isReferenceType() || fty->isPointerType())) {
            *was_indirect = true;
        }
        if (was_ptr && fty.getNonReferenceType()->isPointerType()) {
            *was_ptr = true;
        }
        return fty;
    }
    if (step.is_index()) {
        if (cur_ty.isNull()) return QualType();
        QualType t = cur_ty.getNonReferenceType();
        QualType elem;
        if (const auto* at = dyn_cast<ArrayType>(t.getCanonicalType().getTypePtr())) {
            elem = at->getElementType();
        } else if (t->isPointerType()) {
            elem = t->getPointeeType();
        } else {
            elem = get_std_array_elem_type(t);
        }
        if (elem.isNull()) return QualType();
        if (was_indirect && elem->isPointerType()) {
            *was_indirect = true;
        }
        if (was_ptr && elem->isPointerType()) {
            *was_ptr = true;
        }
        return elem;
    }
    return cur_ty;
}

struct OptBoolPredicate {
    OptPlaceKey target;
    // Engagement implied when the cached boolean is true or false.
    // EngageState::MaybeEmpty means no refinement is established on that branch.
    EngageState on_true = EngageState::Engaged;
    EngageState on_false = EngageState::Empty;

    bool operator==(const OptBoolPredicate& o) const {
        return target == o.target && on_true == o.on_true && on_false == o.on_false;
    }
    bool operator!=(const OptBoolPredicate& o) const { return !(*this == o); }
};

const ValueDecl* canonical_value_decl(const ValueDecl* d) {
    if (!d) return nullptr;
    return dyn_cast<ValueDecl>(d->getCanonicalDecl());
}

const FieldDecl* canonical_field_decl(const FieldDecl* f) {
    if (!f) return nullptr;
    return cast<FieldDecl>(f->getCanonicalDecl());
}

struct LogicalExprFact {
    bool can_be_true = false;
    bool can_be_false = false;
    // Places whose engagement state is definitely Empty or Engaged when the
    // logical expression evaluates to true/false. Missing key means MaybeEmpty.
    llvm::DenseMap<OptPlaceKey, EngageState> true_places;
    llvm::DenseMap<OptPlaceKey, EngageState> false_places;

    void add_outcome(bool truth, const llvm::DenseMap<OptPlaceKey, EngageState>& st_places) {
        bool& can = truth ? can_be_true : can_be_false;
        auto& dst = truth ? true_places : false_places;
        if (!can) {
            can = true;
            dst.clear();
            for (const auto& entry : st_places) {
                if (entry.second == EngageState::Engaged || entry.second == EngageState::Empty) {
                    dst[entry.first] = entry.second;
                }
            }
            return;
        }
        llvm::SmallVector<OptPlaceKey, 4> to_drop;
        for (auto& entry : dst) {
            const auto it = st_places.find(entry.first);
            const EngageState ov =
                (it != st_places.end()) ? it->second : EngageState::MaybeEmpty;
            const EngageState joined = join_engage(entry.second, ov);
            if (joined == EngageState::MaybeEmpty) {
                to_drop.push_back(entry.first);
            } else {
                entry.second = joined;
            }
        }
        for (const OptPlaceKey& pk : to_drop) dst.erase(pk);
    }

    bool join_from(const LogicalExprFact& other) {
        bool changed = false;
        auto join_side = [&](bool& dst_can, llvm::DenseMap<OptPlaceKey, EngageState>& dst_map,
                             bool src_can,
                             const llvm::DenseMap<OptPlaceKey, EngageState>& src_map) {
            if (!src_can) return;
            if (!dst_can) {
                dst_can = true;
                dst_map = src_map;
                changed = true;
                return;
            }
            llvm::SmallVector<OptPlaceKey, 4> to_drop;
            for (auto& entry : dst_map) {
                const auto it = src_map.find(entry.first);
                const EngageState sv =
                    (it != src_map.end()) ? it->second : EngageState::MaybeEmpty;
                const EngageState joined = join_engage(entry.second, sv);
                if (joined != entry.second) {
                    changed = true;
                    if (joined == EngageState::MaybeEmpty) {
                        to_drop.push_back(entry.first);
                    } else {
                        entry.second = joined;
                    }
                }
            }
            for (const OptPlaceKey& pk : to_drop) dst_map.erase(pk);
        };
        join_side(can_be_true, true_places, other.can_be_true, other.true_places);
        join_side(can_be_false, false_places, other.can_be_false, other.false_places);
        return changed;
    }
};

struct TernaryEngageFact {
    EngageState state = EngageState::Unknown;
    bool is_glvalue = false;

    bool join_from(const TernaryEngageFact& other) {
        bool changed = false;
        const EngageState joined = join_engage(state, other.state);
        if (joined != state) {
            state = joined;
            changed = true;
        }
        if (other.is_glvalue && !is_glvalue) {
            is_glvalue = true;
            changed = true;
        }
        return changed;
    }
};

struct OptCfgState {
    bool initialized = false;
    bool terminated = false;
    bool terminated_by_throw = false;
    QualType current_this_type;
    const llvm::DenseSet<const ValueDecl*>* by_ref_captures = nullptr;
    llvm::DenseMap<OptPlaceKey, EngageState> places;
    llvm::DenseMap<const ValueDecl*, OptBoolPredicate> bool_facts;
    // Outcome-indexed optional engagement facts captured at merge points of
    // materialized `&&`/`||` expressions (and inline default-arg evaluation).
    llvm::DenseMap<const BinaryOperator*, LogicalExprFact> expr_facts;
    // Evaluation-time engagement facts captured on incoming CFG edges of
    // optional/expected conditional operators (and inline default-arg evaluation)
    // so post-arm mutations to condition operands cannot mis-select the other arm.
    llvm::DenseMap<const AbstractConditionalOperator*, TernaryEngageFact> ternary_facts;
    // Must-alias map for reference declarations: canonical ref ValueDecl -> target OptPlaceKey.
    llvm::DenseMap<const ValueDecl*, OptPlaceKey> ref_aliases;
    // Tracked optional places that may be aliased by an untracked reference or pointer
    // (e.g., `auto& r = cond ? a : b;`, `auto* p = &opt;`).
    llvm::DenseSet<OptPlaceKey> escaped_places;
    // Tracked custom optional-like places whose read-only engagement observer reads
    // external state (globals/statics/pointer derefs), so direct writes to external
    // state also invalidate their engagement.
    llvm::DenseSet<OptPlaceKey> external_backed_places;
    // Canonical unqualified optional types escaped through ref/ptr indirections deeper than
    // OptPlaceKey's 2-field tracking depth.
    llvm::DenseSet<const Type*> escaped_indirect_opt_types;
    // Local bool variables that escaped to a non-const pointer or lambda by-ref capture.
    llvm::DenseSet<const ValueDecl*> escaped_bools;

    OptPlaceKey resolve_place(OptPlaceKey k) const {
        for (unsigned iter = 0; iter < 16; ++iter) {
            if (!k.base) break;
            const auto it = ref_aliases.find(k.base);
            if (it == ref_aliases.end()) break;
            const OptPlaceKey& target = it->second;
            const unsigned td = target.depth();
            const unsigned kd = k.depth();
            if (td + kd > OptPlaceKey::kMaxSteps) break;
            OptPlaceKey combined = target;
            for (unsigned i = 0; i < kd; ++i) {
                combined.steps[td + i] = k.steps[i];
            }
            k = combined;
        }
        return k;
    }

    static bool is_global_var(const ValueDecl* base) {
        const auto* vd = dyn_cast_or_null<VarDecl>(base);
        return vd && vd->hasGlobalStorage();
    }

    static bool is_indirect_field(const FieldDecl* fd) {
        if (!fd) return false;
        const QualType ty = fd->getType();
        return ty->isReferenceType() || ty->isPointerType();
    }

    QualType place_raw_type(const OptPlaceKey& k) const {
        QualType ty = k.base ? k.base->getType() : current_this_type;
        const unsigned d = k.depth();
        for (unsigned i = 0; i < d; ++i) {
            ty = step_place_type(ty, k.steps[i]);
            if (ty.isNull()) return QualType();
        }
        return ty;
    }

    bool has_indirect_step(const OptPlaceKey& k, unsigned from_idx = 0) const {
        QualType ty = k.base ? k.base->getType() : current_this_type;
        const unsigned d = k.depth();
        for (unsigned i = 0; i < d; ++i) {
            bool indirect = false;
            ty = step_place_type(ty, k.steps[i], &indirect);
            if (i >= from_idx && indirect) return true;
        }
        return false;
    }

    bool has_pointer_step(const OptPlaceKey& k, unsigned from_idx = 0) const {
        QualType ty = k.base ? k.base->getType() : current_this_type;
        const unsigned d = k.depth();
        for (unsigned i = 0; i < d; ++i) {
            bool is_ptr = false;
            ty = step_place_type(ty, k.steps[i], nullptr, &is_ptr);
            if (i >= from_idx && is_ptr) return true;
        }
        return false;
    }

    bool is_untracked_ref_or_ptr_base(const ValueDecl* base) const {
        if (!base || ref_aliases.count(base)) return false;
        const QualType ty = base->getType();
        return ty->isReferenceType() || ty->isPointerType();
    }

    bool is_by_ref_capture_base(const ValueDecl* base) const {
        return base && by_ref_captures && by_ref_captures->count(base) != 0;
    }

    bool is_external_base(const ValueDecl* base) const {
        return !base || is_untracked_ref_or_ptr_base(base) || is_global_var(base) ||
               is_by_ref_capture_base(base);
    }

    bool is_external_place(const OptPlaceKey& k) const {
        return is_external_base(k.base) || has_indirect_step(k);
    }

    bool has_indirect_access(const OptPlaceKey& k) const {
        return !k.base || is_untracked_ref_or_ptr_base(k.base) || is_by_ref_capture_base(k.base) ||
               has_indirect_step(k);
    }

    QualType place_object_type(const OptPlaceKey& k) const {
        QualType ty = place_raw_type(k);
        if (ty.isNull()) return QualType();
        ty = ty.getNonReferenceType();
        if (ty->isPointerType()) {
            ty = ty->getPointeeType();
        }
        return ty.getCanonicalType().getUnqualifiedType();
    }

    bool is_const_leaf_from_prefix(const OptPlaceKey& prefix, const OptPlaceKey& pk) const {
        QualType ty = prefix.base ? prefix.base->getType() : current_this_type;
        const unsigned pd = prefix.depth();
        const unsigned d = pk.depth();
        for (unsigned i = 0; i < pd; ++i) {
            ty = step_place_type(ty, pk.steps[i]);
        }
        for (unsigned i = pd; i < d; ++i) {
            const OptPlaceStep& step = pk.steps[i];
            if (step.is_field() && step.field) {
                const QualType raw_fty = step.field->getType();
                if (raw_fty->isReferenceType()) {
                    const QualType rty = raw_fty.getNonReferenceType();
                    if (rty->isPointerType()) {
                        if (rty->getPointeeType().isConstQualified()) return true;
                    } else if (rty.isConstQualified()) {
                        return true;
                    }
                } else if (raw_fty->isPointerType()) {
                    if (raw_fty->getPointeeType().isConstQualified()) return true;
                } else if (raw_fty.isConstQualified() && !step.field->isMutable()) {
                    return true;
                }
                ty = raw_fty;
            } else if (step.is_index()) {
                ty = step_place_type(ty, step);
                if (!ty.isNull() && !ty->isPointerType() && ty.isConstQualified()) {
                    return true;
                }
            }
        }
        return false;
    }

    bool is_place_escaped(const OptPlaceKey& pk) const {
        if (escaped_places.count(pk) != 0) return true;
        OptPlaceKey cur = pk;
        while (cur.has_steps()) {
            cur = cur.parent();
            if (escaped_places.count(cur) != 0 && !is_const_leaf_from_prefix(cur, pk)) {
                return true;
            }
        }
        return false;
    }

    static bool opt_types_compatible(QualType a, QualType b) {
        if (a.isNull() || b.isNull()) return true;
        if (a == b) return true;
        const CXXRecordDecl* ra = a->getAsCXXRecordDecl();
        const CXXRecordDecl* rb = b->getAsCXXRecordDecl();
        if (ra && rb) {
            ra = ra->getDefinition();
            rb = rb->getDefinition();
            if (!ra || !rb) return true;
            return ra->isDerivedFrom(rb) || rb->isDerivedFrom(ra);
        }
        return false;
    }

    bool distinct_non_union_direct_fields(const OptPlaceKey& a, const OptPlaceKey& b) const {
        if (a.base == b.base) {
            const unsigned da = a.depth();
            const unsigned db = b.depth();
            const unsigned min_d = std::min(da, db);
            QualType cur_ty = a.base ? a.base->getType() : current_this_type;
            auto is_direct_elem_ptr = [&](QualType qt) -> bool {
                if (qt.isNull()) return false;
                const QualType nr = qt.getNonReferenceType();
                if (!nr->isPointerType()) return false;
                const QualType pty = nr->getPointeeType().getNonReferenceType();
                return !pty->isPointerType() && !pty->isArrayType() && !get_std_array_spec(pty);
            };
            for (unsigned i = 0; i < min_d; ++i) {
                if (a.steps[i] == b.steps[i]) {
                    cur_ty = step_place_type(cur_ty, a.steps[i]);
                    continue;
                }
                if (has_indirect_step(a, i) || has_indirect_step(b, i)) return false;
                if (a.steps[i].is_index() && b.steps[i].is_index()) {
                    return a.steps[i].index != b.steps[i].index;
                }
                if (a.steps[i].is_field() && b.steps[i].is_field()) {
                    return !a.steps[i].field->getParent()->isUnion() &&
                           !b.steps[i].field->getParent()->isUnion();
                }
                // Zero-offset pointer field access (`p->field` / `p[0].field`) and non-zero
                // indexed access (`p[k].field` for k != 0) refer to distinct array elements.
                if (is_direct_elem_ptr(cur_ty)) {
                    if ((a.steps[i].is_index() && a.steps[i].index != 0 && b.steps[i].is_field()) ||
                        (b.steps[i].is_index() && b.steps[i].index != 0 && a.steps[i].is_field())) {
                        return true;
                    }
                }
                return false;
            }
            if (da != db && is_direct_elem_ptr(cur_ty)) {
                const OptPlaceKey& longer = (da > db) ? a : b;
                if (longer.steps[min_d].is_index() && longer.steps[min_d].index != 0 &&
                    !has_indirect_step(longer, min_d)) {
                    return true;
                }
            }
        }
        if (has_indirect_step(a) || has_indirect_step(b)) return false;
        const FieldDecl* fa = a.leaf_field();
        const FieldDecl* fb = b.leaf_field();
        if (fa && fb && fa != fb) {
            const RecordDecl* pa = fa->getParent();
            const RecordDecl* pb = fb->getParent();
            if (pa && pb && pa->getCanonicalDecl() == pb->getCanonicalDecl() && !pa->isUnion()) {
                return true;
            }
        }
        return false;
    }

    bool places_may_alias(const OptPlaceKey& a, const OptPlaceKey& b) const {
        if (a == b) return false;
        const bool a_ext = is_external_place(a);
        const bool b_ext = is_external_place(b);
        const bool a_esc = is_place_escaped(a);
        const bool b_esc = is_place_escaped(b);

        if ((!a_ext && !a_esc) || (!b_ext && !b_esc)) return false;
        if (!a_ext && !b_ext) return false;
        if (!has_indirect_access(a) && !has_indirect_access(b)) return false;
        if (distinct_non_union_direct_fields(a, b)) return false;
        if (!opt_types_compatible(place_object_type(a), place_object_type(b))) return false;
        return true;
    }

    static bool type_may_contain_or_alias_opt(QualType container_ty,
                                              QualType target_opt_ty,
                                              unsigned depth = 0) {
        if (container_ty.isNull() || target_opt_ty.isNull() || depth > 8) return true;
        container_ty = container_ty.getNonReferenceType();
        while (const auto* at =
                   dyn_cast<ArrayType>(container_ty.getCanonicalType().getTypePtr())) {
            container_ty = at->getElementType();
        }
        if (container_ty.isNull()) return false;
        if (container_ty->isPointerType()) {
            const QualType pty = container_ty->getPointeeType();
            if (pty->isVoidType() || pty->isCharType() || pty->isAnyCharacterType()) {
                return true;
            }
            return type_may_contain_or_alias_opt(pty, target_opt_ty, depth + 1);
        }
        const QualType canon = container_ty.getCanonicalType().getUnqualifiedType();
        if (opt_types_compatible(canon, target_opt_ty)) return true;
        if (canon->isArithmeticType() || canon->isEnumeralType() || canon->isNullPtrType() ||
            canon->isMemberPointerType()) {
            return false;
        }
        const RecordDecl* rd = container_ty->getAsRecordDecl();
        if (!rd) return false;
        const RecordDecl* def = rd->getDefinition();
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return true;

        if (const auto* cxx = dyn_cast<CXXRecordDecl>(def)) {
            if (cxx->isInStdNamespace() && cxx->getIdentifier()) {
                const llvm::StringRef name = cxx->getName();
                if (name == "basic_string" || name == "basic_string_view" || name == "bitset" ||
                    name == "error_code" || name == "error_condition" || name == "monostate" ||
                    name == "type_index") {
                    return false;
                }
                if (name == "function" || name == "move_only_function" ||
                    name == "copyable_function") {
                    return true;
                }
                if (name == "vector" || name == "deque" || name == "list" ||
                    name == "forward_list" || name == "set" || name == "multiset" ||
                    name == "map" || name == "multimap" || name == "unordered_set" ||
                    name == "unordered_multiset" || name == "unordered_map" ||
                    name == "unordered_multimap" || name == "span" || name == "array" ||
                    name == "pair" || name == "tuple" || name == "variant" ||
                    name == "optional" || name == "expected" || name == "unexpected" ||
                    name == "unique_ptr" || name == "shared_ptr" || name == "weak_ptr" ||
                    name == "reference_wrapper") {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(cxx)) {
                        if (name == "unique_ptr") {
                            const QualType pty = unique_ptr_pointer_type(cxx);
                            if (pty.isNull()) return true;
                            if (!pty->isPointerType() &&
                                type_may_contain_or_alias_opt(pty, target_opt_ty, depth + 1)) {
                                return true;
                            }
                        }
                        for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                            if (targ.getKind() == TemplateArgument::Type) {
                                if (type_may_contain_or_alias_opt(targ.getAsType(), target_opt_ty,
                                                                  depth + 1)) {
                                    return true;
                                }
                            } else if (targ.getKind() == TemplateArgument::Pack) {
                                for (const TemplateArgument& pt : targ.pack_elements()) {
                                    if (pt.getKind() == TemplateArgument::Type &&
                                        type_may_contain_or_alias_opt(pt.getAsType(),
                                                                      target_opt_ty, depth + 1)) {
                                        return true;
                                    }
                                }
                            }
                        }
                        return false;
                    }
                }
            }
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (type_may_contain_or_alias_opt(base.getType(), target_opt_ty, depth + 1)) {
                    return true;
                }
            }
        }
        for (const FieldDecl* fd : def->fields()) {
            if (type_may_contain_or_alias_opt(fd->getType(), target_opt_ty, depth + 1)) {
                return true;
            }
        }
        return false;
    }

    static bool type_has_mutable_indirection(QualType qt, unsigned depth = 0) {
        if (qt.isNull() || depth > 8) return true;
        qt = qt.getNonReferenceType();
        while (const auto* at = dyn_cast<ArrayType>(qt.getCanonicalType().getTypePtr())) {
            qt = at->getElementType();
        }
        if (qt.isNull()) return false;
        if (qt->isPointerType()) {
            return !qt->getPointeeType().isConstQualified();
        }
        const QualType canon = qt.getCanonicalType().getUnqualifiedType();
        if (canon->isArithmeticType() || canon->isEnumeralType() || canon->isNullPtrType() ||
            canon->isMemberPointerType()) {
            return false;
        }
        const RecordDecl* rd = qt->getAsRecordDecl();
        if (!rd) return false;
        const RecordDecl* def = rd->getDefinition();
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return true;
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(def)) {
            if (cxx->isInStdNamespace() && cxx->getIdentifier()) {
                const llvm::StringRef name = cxx->getName();
                if (name == "basic_string" || name == "basic_string_view" || name == "bitset" ||
                    name == "error_code" || name == "error_condition" || name == "monostate" ||
                    name == "type_index") {
                    return false;
                }
                if (name == "function" || name == "move_only_function" ||
                    name == "copyable_function") {
                    return true;
                }
                if (name == "optional" || name == "expected" || name == "unexpected" ||
                    name == "variant" || name == "tuple" || name == "pair" || name == "array" ||
                    name == "vector" || name == "deque" || name == "list" ||
                    name == "forward_list" || name == "set" || name == "multiset" ||
                    name == "map" || name == "multimap" || name == "unordered_set" ||
                    name == "unordered_multiset" || name == "unordered_map" ||
                    name == "unordered_multimap") {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(cxx)) {
                        for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                            if (targ.getKind() == TemplateArgument::Type) {
                                if (type_has_mutable_indirection(targ.getAsType(), depth + 1)) {
                                    return true;
                                }
                            } else if (targ.getKind() == TemplateArgument::Pack) {
                                for (const TemplateArgument& pt : targ.pack_elements()) {
                                    if (pt.getKind() == TemplateArgument::Type &&
                                        type_has_mutable_indirection(pt.getAsType(), depth + 1)) {
                                        return true;
                                    }
                                }
                            }
                        }
                        return false;
                    }
                }
            }
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (type_has_mutable_indirection(base.getType(), depth + 1)) return true;
            }
        }
        for (const FieldDecl* fd : def->fields()) {
            const QualType fty = fd->getType();
            if (fty->isReferenceType()) {
                if (!fty.getNonReferenceType().isConstQualified()) return true;
                if (type_has_mutable_indirection(fty.getNonReferenceType(), depth + 1)) return true;
                continue;
            }
            if (type_has_mutable_indirection(fty, depth + 1)) return true;
        }
        return false;
    }

    EngageState lookup(const OptPlaceKey& raw_k) const {
        const OptPlaceKey k = resolve_place(raw_k);
        const auto it = places.find(k);
        if (it != places.end()) return it->second;
        return EngageState::MaybeEmpty;
    }

    template <typename Pred>
    void erase_expr_fact_places(Pred&& pred) {
        for (auto& entry : expr_facts) {
            auto erase_from = [&](llvm::DenseMap<OptPlaceKey, EngageState>& m) {
                llvm::SmallVector<OptPlaceKey, 4> stale;
                for (const auto& pe : m) {
                    if (pred(pe.first)) stale.push_back(pe.first);
                }
                for (const OptPlaceKey& pk : stale) m.erase(pk);
            };
            erase_from(entry.second.true_places);
            erase_from(entry.second.false_places);
        }
    }

    void widen_glvalue_ternary_facts() {
        for (auto& entry : ternary_facts) {
            if (entry.second.is_glvalue) {
                entry.second.state = EngageState::MaybeEmpty;
            }
        }
    }

    void set_place_direct(const OptPlaceKey& k, EngageState es) {
        places[k] = es;
        auto matches_k = [&](const OptPlaceKey& t) { return k.is_prefix_of(t); };
        llvm::SmallVector<const ValueDecl*, 4> stale;
        for (const auto& entry : bool_facts) {
            if (matches_k(entry.second.target)) {
                stale.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : stale) bool_facts.erase(bv);
        erase_expr_fact_places(matches_k);
    }

    void propagate_alias_mutation(const OptPlaceKey& k, EngageState es) {
        const EngageState eff_es =
            (es == EngageState::Unknown) ? EngageState::MaybeEmpty : es;
        for (auto& entry : places) {
            if (entry.first == k) continue;
            if (!places_may_alias(k, entry.first)) continue;
            const EngageState old_es =
                (entry.second == EngageState::Unknown) ? EngageState::MaybeEmpty : entry.second;
            entry.second = join_engage(old_es, eff_es);
        }
        llvm::SmallVector<const ValueDecl*, 4> stale;
        for (auto& entry : bool_facts) {
            const OptPlaceKey& t = entry.second.target;
            if (t == k) continue;
            if (!places_may_alias(k, t)) continue;
            OptBoolPredicate& pred = entry.second;
            if (pred.on_true != EngageState::MaybeEmpty) {
                const EngageState cur_t =
                    (pred.on_true == EngageState::Unknown) ? EngageState::MaybeEmpty : pred.on_true;
                pred.on_true = join_engage(cur_t, eff_es);
            }
            if (pred.on_false != EngageState::MaybeEmpty) {
                const EngageState cur_f = (pred.on_false == EngageState::Unknown)
                                              ? EngageState::MaybeEmpty
                                              : pred.on_false;
                pred.on_false = join_engage(cur_f, eff_es);
            }
            if (pred.on_true == EngageState::MaybeEmpty &&
                pred.on_false == EngageState::MaybeEmpty) {
                stale.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : stale) bool_facts.erase(bv);
        for (auto& entry : expr_facts) {
            auto widen_map = [&](llvm::DenseMap<OptPlaceKey, EngageState>& m) {
                llvm::SmallVector<OptPlaceKey, 4> to_drop;
                for (auto& pe : m) {
                    if (pe.first == k || !places_may_alias(k, pe.first)) continue;
                    const EngageState joined = join_engage(pe.second, eff_es);
                    if (joined == EngageState::MaybeEmpty) {
                        to_drop.push_back(pe.first);
                    } else {
                        pe.second = joined;
                    }
                }
                for (const OptPlaceKey& pk : to_drop) m.erase(pk);
            };
            widen_map(entry.second.true_places);
            widen_map(entry.second.false_places);
        }
    }

    void invalidate_object_aliases(const OptPlaceKey& mut_obj, QualType mut_ty) {
        bool has_escaped_under = is_place_escaped(mut_obj);
        if (!has_escaped_under) {
            for (const OptPlaceKey& pk : escaped_places) {
                if (mut_obj.is_prefix_of(pk)) {
                    has_escaped_under = true;
                    break;
                }
            }
        }
        const bool mut_ext = is_external_place(mut_obj);
        const bool mut_has_ind = type_has_mutable_indirection(mut_ty);
        if (!mut_ext && !has_escaped_under && !mut_has_ind) return;

        auto obj_may_alias_place = [&](const OptPlaceKey& other) -> bool {
            if (mut_obj.is_prefix_of(other)) {
                return false;
            }
            const bool other_ext = is_external_place(other);
            const bool other_esc = is_place_escaped(other);
            if (!other_ext && !other_esc) return false;
            if (!mut_ext && !other_ext && !mut_has_ind) return false;
            if (!has_indirect_access(mut_obj) && !has_indirect_access(other) && !mut_has_ind) {
                return false;
            }
            if (!mut_has_ind && distinct_non_union_direct_fields(mut_obj, other)) {
                return false;
            }
            return type_may_contain_or_alias_opt(mut_ty, place_object_type(other));
        };

        llvm::SmallVector<OptPlaceKey, 8> to_inv;
        for (const auto& entry : places) {
            if (obj_may_alias_place(entry.first)) {
                to_inv.push_back(entry.first);
            }
        }
        for (const OptPlaceKey& pk : to_inv) {
            set_place_direct(pk, EngageState::MaybeEmpty);
        }
        llvm::SmallVector<const ValueDecl*, 4> stale;
        for (const auto& entry : bool_facts) {
            if (obj_may_alias_place(entry.second.target)) {
                stale.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : stale) bool_facts.erase(bv);
        erase_expr_fact_places(obj_may_alias_place);
        widen_glvalue_ternary_facts();
    }

    void invalidate_external_backed_places() {
        if (external_backed_places.empty()) return;
        widen_glvalue_ternary_facts();
        llvm::SmallVector<OptPlaceKey, 4> to_inv;
        for (const OptPlaceKey& pk : external_backed_places) {
            to_inv.push_back(pk);
        }
        for (const OptPlaceKey& pk : to_inv) {
            set_place_direct(pk, EngageState::MaybeEmpty);
        }
    }

    void invalidate_escaped_places() {
        widen_glvalue_ternary_facts();
        llvm::SmallVector<OptPlaceKey, 8> to_inv;
        for (const auto& entry : places) {
            if (is_place_escaped(entry.first)) {
                to_inv.push_back(entry.first);
            }
        }
        for (const OptPlaceKey& pk : to_inv) {
            set_place_direct(pk, EngageState::MaybeEmpty);
        }
        llvm::SmallVector<const ValueDecl*, 4> esc_stale;
        for (const auto& entry : bool_facts) {
            if (is_place_escaped(entry.second.target)) {
                esc_stale.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : esc_stale) bool_facts.erase(bv);
        erase_expr_fact_places([&](const OptPlaceKey& t) { return is_place_escaped(t); });
        if (!escaped_indirect_opt_types.empty()) {
            auto matches_deep_escaped = [&](const OptPlaceKey& t) {
                if (!is_external_place(t) && !is_place_escaped(t)) return false;
                const QualType oty = place_object_type(t);
                return !oty.isNull() && escaped_indirect_opt_types.count(oty.getTypePtr()) != 0;
            };
            llvm::SmallVector<OptPlaceKey, 8> deep_inv;
            for (const auto& entry : places) {
                if (matches_deep_escaped(entry.first)) {
                    deep_inv.push_back(entry.first);
                }
            }
            for (const OptPlaceKey& pk : deep_inv) {
                set_place_direct(pk, EngageState::MaybeEmpty);
            }
            llvm::SmallVector<const ValueDecl*, 4> deep_stale;
            for (const auto& entry : bool_facts) {
                if (matches_deep_escaped(entry.second.target)) {
                    deep_stale.push_back(entry.first);
                }
            }
            for (const ValueDecl* bv : deep_stale) bool_facts.erase(bv);
            erase_expr_fact_places(matches_deep_escaped);
        }
    }

    void invalidate_untracked_refs() {
        auto matches_untracked = [&](const OptPlaceKey& t) {
            return is_untracked_ref_or_ptr_base(t.base) || has_indirect_step(t);
        };
        llvm::SmallVector<OptPlaceKey, 8> to_inv;
        for (const auto& entry : places) {
            if (matches_untracked(entry.first)) {
                to_inv.push_back(entry.first);
            }
        }
        for (const OptPlaceKey& pk : to_inv) {
            set_place_direct(pk, EngageState::MaybeEmpty);
        }
        llvm::SmallVector<const ValueDecl*, 4> stale;
        for (const auto& entry : bool_facts) {
            if (matches_untracked(entry.second.target)) {
                stale.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : stale) bool_facts.erase(bv);
        erase_expr_fact_places(matches_untracked);
        widen_glvalue_ternary_facts();
    }

    void invalidate_escaped_bools() {
        for (const ValueDecl* bv : escaped_bools) {
            bool_facts.erase(bv);
        }
    }

    void invalidate_untracked_bool_refs(const ValueDecl* exclude = nullptr) {
        llvm::SmallVector<const ValueDecl*, 4> stale;
        for (const auto& entry : bool_facts) {
            if (entry.first == exclude) continue;
            if (is_untracked_ref_or_ptr_base(entry.first) ||
                is_by_ref_capture_base(entry.first)) {
                stale.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : stale) bool_facts.erase(bv);
    }

    void invalidate_external_bools(const ValueDecl* exclude = nullptr) {
        llvm::SmallVector<const ValueDecl*, 4> stale;
        for (const auto& entry : bool_facts) {
            if (entry.first == exclude) continue;
            if (is_external_base(entry.first)) {
                stale.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : stale) bool_facts.erase(bv);
    }

    void invalidate_aliasing_bools_for_indirect_write(const ValueDecl* exclude = nullptr) {
        for (const ValueDecl* bv : escaped_bools) {
            if (bv != exclude) {
                bool_facts.erase(bv);
            }
        }
        invalidate_external_bools(exclude);
    }

    void set_place(const OptPlaceKey& raw_k, EngageState es, bool is_mutation = true) {
        const OptPlaceKey k = resolve_place(raw_k);
        set_place_direct(k, es);
        if (!is_mutation) return;
        propagate_alias_mutation(k, es);
        widen_glvalue_ternary_facts();
    }

    void detach_ref_aliases_to_place(const OptPlaceKey& raw_k) {
        const OptPlaceKey k = resolve_place(raw_k);
        if (!k.base && !k.has_steps()) return;
        const QualType base_ty =
            (!k.has_steps() && k.base)
                ? k.base->getType().getNonReferenceType().getCanonicalType().getUnqualifiedType()
                : QualType();
        llvm::SmallVector<const ValueDecl*, 4> to_drop;
        for (const auto& entry : ref_aliases) {
            const OptPlaceKey& t = entry.second;
            if (!k.is_prefix_of(t)) continue;
            // A reference to the pointer variable itself (e.g., `T*& rp = p;`) still
            // aliases `p` after `p` is rebound; only pointee/field references detach.
            if (!k.has_steps() && !t.has_steps() && !base_ty.isNull()) {
                const QualType rv_ty = entry.first->getType()
                                           .getNonReferenceType()
                                           .getCanonicalType()
                                           .getUnqualifiedType();
                if (rv_ty == base_ty) continue;
            }
            to_drop.push_back(entry.first);
        }
        for (const ValueDecl* rv : to_drop) {
            ref_aliases.erase(rv);
            places.erase(OptPlaceKey(rv));
        }
    }

    void detach_ref_aliases_to_base(const ValueDecl* base) {
        if (!base) return;
        detach_ref_aliases_to_place(OptPlaceKey(base));
    }

    void detach_ptr_field_ref_aliases(const OptPlaceKey& k) {
        llvm::SmallVector<const ValueDecl*, 4> to_drop;
        for (const auto& entry : ref_aliases) {
            const OptPlaceKey& t = entry.second;
            if (!k.is_prefix_of(t)) continue;
            if (has_pointer_step(t)) {
                to_drop.push_back(entry.first);
            }
        }
        for (const ValueDecl* rv : to_drop) {
            ref_aliases.erase(rv);
            places.erase(OptPlaceKey(rv));
        }
    }

    void rebind_pointer_place(const OptPlaceKey& raw_k) {
        const OptPlaceKey k = resolve_place(raw_k);
        llvm::SmallVector<OptPlaceKey, 8> to_invalidate;
        for (const auto& entry : places) {
            if (k.is_prefix_of(entry.first)) {
                to_invalidate.push_back(entry.first);
            }
        }
        for (const OptPlaceKey& pk : to_invalidate) {
            set_place_direct(pk, EngageState::MaybeEmpty);
        }
        auto under_k = [&](const OptPlaceKey& t) { return k.is_prefix_of(t); };
        llvm::SmallVector<const ValueDecl*, 4> stale_bools;
        for (const auto& entry : bool_facts) {
            if (under_k(entry.second.target)) {
                stale_bools.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : stale_bools) bool_facts.erase(bv);
        erase_expr_fact_places(under_k);
        detach_ref_aliases_to_place(k);
        widen_glvalue_ternary_facts();
    }

    void invalidate_place_tree(const OptPlaceKey& raw_k) {
        const OptPlaceKey k = resolve_place(raw_k);
        if (!k.has_steps()) {
            invalidate_fields_of(k.base);
            return;
        }
        llvm::SmallVector<OptPlaceKey, 8> to_invalidate;
        for (const auto& entry : places) {
            if (k.is_prefix_of(entry.first)) {
                to_invalidate.push_back(entry.first);
            }
        }
        for (const OptPlaceKey& pk : to_invalidate) {
            set_place(pk, EngageState::MaybeEmpty);
        }
        invalidate_object_aliases(k, place_object_type(k));
        auto under_k = [&](const OptPlaceKey& t) { return k.is_prefix_of(t); };
        llvm::SmallVector<const ValueDecl*, 4> stale;
        for (const auto& entry : bool_facts) {
            if (under_k(entry.second.target)) {
                stale.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : stale) bool_facts.erase(bv);
        erase_expr_fact_places(under_k);
        detach_ptr_field_ref_aliases(k);
        widen_glvalue_ternary_facts();
    }

    void invalidate_fields_of(const ValueDecl* base) {
        if (base) {
            // Erase cached boolean predicate if `base` itself is a mutated bool variable.
            bool_facts.erase(base);
            const auto ait = ref_aliases.find(base);
            if (ait != ref_aliases.end()) {
                invalidate_place_tree(ait->second);
                return;
            }
        }
        llvm::SmallVector<OptPlaceKey, 8> to_invalidate;
        for (const auto& entry : places) {
            if (entry.first.base == base) {
                to_invalidate.push_back(entry.first);
            }
        }
        for (const OptPlaceKey& pk : to_invalidate) {
            set_place(pk, EngageState::MaybeEmpty);
        }
        const OptPlaceKey root_k(base);
        const QualType root_ty = base ? place_object_type(root_k) : current_this_type;
        invalidate_object_aliases(root_k, root_ty);
        llvm::SmallVector<const ValueDecl*, 4> stale;
        for (const auto& entry : bool_facts) {
            if (entry.second.target.base == base) {
                stale.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : stale) bool_facts.erase(bv);
        erase_expr_fact_places([&](const OptPlaceKey& t) { return t.base == base; });
        detach_ptr_field_ref_aliases(root_k);
        widen_glvalue_ternary_facts();
    }

    void invalidate_globals() {
        llvm::SmallVector<OptPlaceKey, 8> to_invalidate;
        for (const auto& entry : places) {
            if (is_external_place(entry.first)) {
                to_invalidate.push_back(entry.first);
            }
        }
        for (const OptPlaceKey& pk : to_invalidate) {
            set_place_direct(pk, EngageState::MaybeEmpty);
            if (is_untracked_ref_or_ptr_base(pk.base)) {
                invalidate_escaped_places();
            }
        }
        llvm::SmallVector<const ValueDecl*, 4> ptr_bases;
        llvm::SmallVector<OptPlaceKey, 4> ptr_field_bases;
        for (const auto& entry : ref_aliases) {
            const OptPlaceKey& target = entry.second;
            if (!is_external_place(target)) continue;
            const bool base_is_external_ptr =
                target.base &&
                target.base->getType().getNonReferenceType()->isPointerType() &&
                (is_global_var(target.base) ||
                 target.base->getType()->isReferenceType() ||
                 is_by_ref_capture_base(target.base) ||
                 is_place_escaped(OptPlaceKey(target.base)));
            if (base_is_external_ptr) {
                ptr_bases.push_back(target.base);
                continue;
            }
            QualType ty = target.base ? target.base->getType() : current_this_type;
            bool prefix_ext = is_external_base(target.base);
            const unsigned td = target.depth();
            for (unsigned i = 0; i < td; ++i) {
                bool is_indirect = false;
                bool is_ptr = false;
                ty = step_place_type(ty, target.steps[i], &is_indirect, &is_ptr);
                if (is_ptr && prefix_ext) {
                    OptPlaceKey pref(target.base);
                    if (!is_external_base(target.base)) {
                        for (unsigned j = 0; j < i; ++j) pref.steps[j] = target.steps[j];
                    }
                    ptr_field_bases.push_back(pref);
                    break;
                }
                if (is_indirect) prefix_ext = true;
            }
        }
        for (const ValueDecl* vd : ptr_bases) {
            detach_ref_aliases_to_base(vd);
        }
        for (const OptPlaceKey& pk : ptr_field_bases) {
            detach_ptr_field_ref_aliases(pk);
        }
        llvm::SmallVector<const ValueDecl*, 4> stale_bools;
        for (const auto& entry : bool_facts) {
            if (is_external_base(entry.first) || is_external_place(entry.second.target)) {
                stale_bools.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : stale_bools) bool_facts.erase(bv);
        erase_expr_fact_places([&](const OptPlaceKey& t) { return is_external_place(t); });
        widen_glvalue_ternary_facts();
    }

    bool join_from(const OptCfgState& other) {
        if (!initialized) {
            initialized = true;
            terminated = false;
            terminated_by_throw = false;
            current_this_type = other.current_this_type;
            by_ref_captures = other.by_ref_captures;
            places = other.places;
            bool_facts = other.bool_facts;
            expr_facts = other.expr_facts;
            ternary_facts = other.ternary_facts;
            ref_aliases = other.ref_aliases;
            escaped_places = other.escaped_places;
            external_backed_places = other.external_backed_places;
            escaped_indirect_opt_types = other.escaped_indirect_opt_types;
            escaped_bools = other.escaped_bools;
            return true;
        }
        bool changed = false;
        for (auto& entry : places) {
            const auto oit = other.places.find(entry.first);
            const EngageState ov =
                (oit != other.places.end()) ? oit->second : EngageState::MaybeEmpty;
            const EngageState joined = join_engage(entry.second, ov);
            if (joined != entry.second) {
                entry.second = joined;
                changed = true;
            }
        }
        for (const auto& entry : other.places) {
            if (places.count(entry.first)) continue;
            const EngageState joined = join_engage(EngageState::MaybeEmpty, entry.second);
            if (joined != EngageState::MaybeEmpty) {
                places[entry.first] = joined;
                changed = true;
            }
        }
        llvm::SmallVector<const ValueDecl*, 4> drop_facts;
        for (const auto& entry : bool_facts) {
            const auto oit = other.bool_facts.find(entry.first);
            if (oit == other.bool_facts.end() || oit->second != entry.second) {
                drop_facts.push_back(entry.first);
            }
        }
        for (const ValueDecl* bv : drop_facts) {
            bool_facts.erase(bv);
            changed = true;
        }
        llvm::SmallVector<const BinaryOperator*, 4> drop_expr_facts;
        for (auto& entry : expr_facts) {
            const auto oit = other.expr_facts.find(entry.first);
            if (oit == other.expr_facts.end()) {
                drop_expr_facts.push_back(entry.first);
            } else if (entry.second.join_from(oit->second)) {
                changed = true;
            }
        }
        for (const BinaryOperator* bo : drop_expr_facts) {
            expr_facts.erase(bo);
            changed = true;
        }
        llvm::SmallVector<const AbstractConditionalOperator*, 4> drop_ternary_facts;
        for (auto& entry : ternary_facts) {
            const auto oit = other.ternary_facts.find(entry.first);
            if (oit == other.ternary_facts.end()) {
                drop_ternary_facts.push_back(entry.first);
            } else if (entry.second.join_from(oit->second)) {
                changed = true;
            }
        }
        for (const AbstractConditionalOperator* aco : drop_ternary_facts) {
            ternary_facts.erase(aco);
            changed = true;
        }
        llvm::SmallVector<const ValueDecl*, 4> drop_aliases;
        for (const auto& entry : ref_aliases) {
            const auto oit = other.ref_aliases.find(entry.first);
            if (oit == other.ref_aliases.end() || oit->second != entry.second) {
                drop_aliases.push_back(entry.first);
            }
        }
        for (const ValueDecl* rv : drop_aliases) {
            ref_aliases.erase(rv);
            changed = true;
        }
        for (const OptPlaceKey& pk : other.escaped_places) {
            if (escaped_places.insert(pk).second) {
                changed = true;
            }
        }
        for (const OptPlaceKey& pk : other.external_backed_places) {
            if (external_backed_places.insert(pk).second) {
                changed = true;
            }
        }
        for (const Type* ty : other.escaped_indirect_opt_types) {
            if (escaped_indirect_opt_types.insert(ty).second) {
                changed = true;
            }
        }
        for (const ValueDecl* bv : other.escaped_bools) {
            if (escaped_bools.insert(bv).second) {
                changed = true;
            }
        }
        return changed;
    }
};

bool is_std_nullopt_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType();
    const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
    if (!rd || !rd->getIdentifier()) return false;
    const CXXRecordDecl* def = rd->getDefinition();
    if (!def) def = rd;
    return def->isInStdNamespace() && def->getName() == "nullopt_t";
}

bool is_std_unexpect_tag_type(QualType qt) {
    qt = qt.getNonReferenceType();
    const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
    if (!rd || !rd->getIdentifier()) return false;
    const CXXRecordDecl* def = rd->getDefinition();
    if (!def) def = rd;
    return def->isInStdNamespace() && def->getName() == "unexpect_t";
}

bool is_std_expected_type(QualType qt) {
    qt = qt.getNonReferenceType();
    const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
    if (!rd) return false;
    const CXXRecordDecl* def = rd->getDefinition();
    if (!def) def = rd;
    return def->isInStdNamespace() && def->getIdentifier() && def->getName() == "expected";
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

bool is_conditional_terminator(const Stmt* term) {
    if (!term) return false;
    if (isa<IfStmt>(term) || isa<WhileStmt>(term) || isa<ForStmt>(term) || isa<DoStmt>(term) ||
        isa<ConditionalOperator>(term) || isa<BinaryConditionalOperator>(term)) {
        return true;
    }
    if (const auto* bo = dyn_cast<BinaryOperator>(term)) {
        return bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr;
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
                case CK_PointerToBoolean:
                case CK_IntegralToBoolean:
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

std::optional<bool> extract_bool_literal(const Expr* e) {
    e = strip_transparent(e);
    while (const auto* ice = dyn_cast_or_null<ImplicitCastExpr>(e)) {
        if (ice->getCastKind() == CK_IntegralCast || ice->getCastKind() == CK_NoOp ||
            ice->getCastKind() == CK_LValueToRValue) {
            e = strip_transparent(ice->getSubExpr());
        } else {
            break;
        }
    }
    if (const auto* lit = dyn_cast_or_null<CXXBoolLiteralExpr>(e)) {
        return lit->getValue();
    }
    return std::nullopt;
}

const Expr* strip_bool_promotion(const Expr* e) {
    e = strip_transparent(e);
    if (const auto* ice = dyn_cast_or_null<ImplicitCastExpr>(e)) {
        if (ice->getCastKind() == CK_IntegralCast &&
            ice->getSubExpr()->getType()->isBooleanType()) {
            return strip_transparent(ice->getSubExpr());
        }
    }
    return e;
}

bool is_materialized_temp_expr(const Expr* e) {
    while (e) {
        if (const auto* p = dyn_cast<ParenExpr>(e)) {
            e = p->getSubExpr();
        } else if (const auto* c = dyn_cast<ExprWithCleanups>(e)) {
            e = c->getSubExpr();
        } else if (isa<MaterializeTemporaryExpr>(e)) {
            return true;
        } else {
            return false;
        }
    }
    return false;
}

const Expr* unwrap_addr_of_expr(const Expr* e) {
    while (e) {
        e = strip_place_casts(e);
        if (!e) return nullptr;
        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            const CastKind ck = cast->getCastKind();
            if (ck == CK_BitCast || ck == CK_NoOp || ck == CK_DerivedToBase ||
                ck == CK_UncheckedDerivedToBase || ck == CK_BaseToDerived ||
                ck == CK_AddressSpaceConversion) {
                e = cast->getSubExpr();
                continue;
            }
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_AddrOf) {
                return uo->getSubExpr();
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier() &&
                    callee->getName() == "addressof" && call->getNumArgs() == 1) {
                    return call->getArg(0);
                }
            }
        }
        break;
    }
    return nullptr;
}

bool is_nothrow_exception_spec(ExceptionSpecificationType est) {
    return est == EST_BasicNoexcept || est == EST_NoexceptTrue || est == EST_DynamicNone ||
           est == EST_NoThrow;
}

bool is_proto_nothrow(const FunctionProtoType* proto) {
    if (!proto) return false;
    return is_nothrow_exception_spec(proto->getExceptionSpecType());
}

bool func_decl_is_nothrow(const FunctionDecl* decl) {
    if (!decl) return false;
    if (const auto* proto = decl->getType()->getAs<FunctionProtoType>()) {
        return is_proto_nothrow(proto);
    }
    return is_nothrow_exception_spec(decl->getExceptionSpecType());
}

bool is_scalar_or_ptr_type(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getNonReferenceType().getCanonicalType();
    return qt->isScalarType();
}

QualType unwrap_derived_to_base_type(const Expr* e) {
    if (!e) return QualType();
    const Expr* cur = e;
    while (cur) {
        cur = strip_transparent(cur);
        if (!cur) break;
        if (const auto* ice = dyn_cast<ImplicitCastExpr>(cur)) {
            const CastKind ck = ice->getCastKind();
            if (ck == CK_NoOp || ck == CK_DerivedToBase ||
                ck == CK_UncheckedDerivedToBase || ck == CK_LValueToRValue) {
                cur = ice->getSubExpr();
                continue;
            }
        }
        break;
    }
    if (!cur) return QualType();
    return cur->getType().getNonReferenceType();
}

QualType unwrap_call_receiver_type(const Expr* raw_recv) {
    QualType qt = unwrap_derived_to_base_type(raw_recv);
    if (qt.isNull()) return qt;
    if (qt->isPointerType()) {
        qt = qt->getPointeeType().getNonReferenceType();
    }
    return qt;
}

bool is_std_opt_or_exp_scalar_spec(const CXXRecordDecl* rd) {
    if (!rd || !rd->isInStdNamespace() || !rd->getIdentifier()) return false;
    const llvm::StringRef name = rd->getName();
    if (name != "optional" && name != "expected") return false;
    const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd);
    if (!spec) return false;
    const TemplateArgumentList& targs = spec->getTemplateArgs();
    if (targs.size() == 0) return false;
    for (const TemplateArgument& targ : targs.asArray()) {
        if (targ.getKind() != TemplateArgument::Type) return false;
        if (!is_scalar_or_ptr_type(targ.getAsType())) return false;
    }
    return true;
}

bool is_std_optional_nothrow_scalar_op(const CallExpr* call) {
    if (!call) return false;
    if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
        const CXXMethodDecl* md = mcall->getMethodDecl();
        const QualType recv_ty = unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
        const CXXRecordDecl* rd =
            !recv_ty.isNull() ? recv_ty->getAsCXXRecordDecl() : mcall->getRecordDecl();
        if (!rd || !md || !md->getParent() || !md->getParent()->isInStdNamespace() ||
            !is_std_opt_or_exp_scalar_spec(rd)) {
            return false;
        }
        if (md->getIdentifier() && md->getName() == "emplace") {
            for (const Expr* arg : mcall->arguments()) {
                if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                if (!is_scalar_or_ptr_type(arg->getType())) return false;
            }
            return true;
        }
        if (md->getOverloadedOperator() == OO_Equal && mcall->getNumArgs() == 1) {
            const QualType rhs_ty = unwrap_derived_to_base_type(mcall->getArg(0));
            if (rhs_ty.isNull()) return false;
            if (is_scalar_or_ptr_type(rhs_ty) || is_std_nullopt_type(rhs_ty)) return true;
            const CXXRecordDecl* rhs_rd = rhs_ty->getAsCXXRecordDecl();
            if (rhs_rd && is_std_opt_or_exp_scalar_spec(rhs_rd)) return true;
        }
        return false;
    }
    if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(call)) {
        if (ocall->getOperator() != OO_Equal || ocall->getNumArgs() != 2) return false;
        const auto* md = dyn_cast_or_null<CXXMethodDecl>(ocall->getDirectCallee());
        if (!md || !md->getParent() || !md->getParent()->isInStdNamespace()) return false;
        const QualType lhs_ty = unwrap_call_receiver_type(ocall->getArg(0));
        const CXXRecordDecl* lhs_rd =
            !lhs_ty.isNull() ? lhs_ty->getAsCXXRecordDecl() : nullptr;
        if (!is_std_opt_or_exp_scalar_spec(lhs_rd)) return false;
        const QualType rhs_ty = unwrap_derived_to_base_type(ocall->getArg(1));
        if (rhs_ty.isNull()) return false;
        if (is_scalar_or_ptr_type(rhs_ty) || is_std_nullopt_type(rhs_ty)) return true;
        const CXXRecordDecl* rhs_rd = rhs_ty->getAsCXXRecordDecl();
        if (rhs_rd && is_std_opt_or_exp_scalar_spec(rhs_rd)) return true;
        return false;
    }
    return false;
}

bool call_may_throw(const CallExpr* call) {
    if (!call) return false;
    if (is_std_optional_nothrow_scalar_op(call)) return false;
    if (const FunctionDecl* callee = call->getDirectCallee()) {
        if (const auto* proto = callee->getType()->getAs<FunctionProtoType>()) {
            if (is_proto_nothrow(proto)) return false;
        }
        if (is_nothrow_exception_spec(callee->getExceptionSpecType())) return false;
        const unsigned bid = callee->getBuiltinID();
        if (bid == Builtin::BI__builtin_trap || bid == Builtin::BI__builtin_unreachable) {
            return false;
        }
        return true;
    }
    if (const Expr* callee_expr = call->getCallee()) {
        QualType qt = callee_expr->getType();
        while (qt->isPointerType() || qt->isReferenceType()) qt = qt->getPointeeType();
        if (const auto* proto = qt->getAs<FunctionProtoType>()) {
            return !is_proto_nothrow(proto);
        }
    }
    return true;
}

bool ctor_may_throw(const CXXConstructExpr* ctor) {
    if (!ctor || !ctor->getConstructor()) return false;
    return !func_decl_is_nothrow(ctor->getConstructor());
}

bool dtor_may_throw(ASTContext& context, const CFGImplicitDtor& dtor_elem) {
    const CXXDestructorDecl* dtor = dtor_elem.getDestructorDecl(context);
    if (!dtor) return true;
    return !func_decl_is_nothrow(dtor);
}

bool expr_has_throwing_call(const Expr* e, unsigned depth = 0) {
    if (!e || depth > 16) return true;
    e = strip_transparent(e);
    if (!e) return false;
    if (isa<CXXNoexceptExpr, RequiresExpr, ExpressionTraitExpr>(e)) return false;
    if (const auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(e)) {
        if (!is_evaluated_vla_sizeof(uett)) return false;
    }
    if (const auto* ti = dyn_cast<CXXTypeidExpr>(e)) {
        if (ti->isTypeOperand() || !ti->isPotentiallyEvaluated()) return false;
        return true;
    }
    if (const auto* call = dyn_cast<CallExpr>(e)) {
        if (call_may_throw(call)) return true;
    } else if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
        if (ctor_may_throw(ctor)) return true;
    } else if (isa<CXXThrowExpr, CXXNewExpr, CXXDynamicCastExpr>(e)) {
        return true;
    }
    for (const Stmt* child : e->children()) {
        if (const auto* ce = dyn_cast_or_null<Expr>(child)) {
            if (expr_has_throwing_call(ce, depth + 1)) return true;
        }
    }
    return false;
}

bool default_arg_may_throw(const Expr* arg) {
    const auto* da = dyn_cast_or_null<CXXDefaultArgExpr>(arg);
    if (!da) return false;
    return expr_has_throwing_call(da->getExpr());
}

enum class TailEhKind : uint8_t {
    None,
    NonThrowing,
    PotentiallyThrowing,
};

bool is_try_dispatch_block(const CFGBlock* b) {
    if (!b) return false;
    return isa_and_nonnull<CXXTryStmt>(b->getTerminatorStmt()) ||
           isa_and_nonnull<CXXTryStmt>(b->getLabel());
}

bool is_eh_dispatch_or_catch_block(const CFGBlock* b) {
    if (!b) return false;
    if (const Stmt* lbl = b->getLabel()) {
        if (isa<CXXTryStmt>(lbl) || isa<CXXCatchStmt>(lbl)) return true;
    }
    if (const Stmt* term = b->getTerminatorStmt()) {
        if (isa<CXXTryStmt>(term)) return true;
    }
    if (!b->empty()) {
        if (const auto cs = b->front().getAs<CFGStmt>()) {
            if (isa<CXXCatchStmt>(cs->getStmt())) return true;
        }
    }
    return false;
}

bool block_has_eh_successor(const CFGBlock* b) {
    if (!b) return false;
    for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
        if (is_eh_dispatch_or_catch_block(succ.getReachableBlock())) return true;
    }
    return false;
}

TailEhKind classify_cfg_tail_eh(ASTContext& context, const CFGBlock* b) {
    if (!b || b->empty() || b->getTerminator().isValid()) return TailEhKind::None;
    if (const auto item = b->back().getAs<CFGStmt>()) {
        const Expr* expr = dyn_cast<Expr>(item->getStmt());
        if (!expr) return TailEhKind::PotentiallyThrowing;
        expr = expr->IgnoreParenImpCasts();
        if (const auto* cleanups = dyn_cast<ExprWithCleanups>(expr)) {
            expr = cleanups->getSubExpr()->IgnoreParenImpCasts();
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (call_may_throw(call)) return TailEhKind::PotentiallyThrowing;
            for (const Expr* arg : call->arguments()) {
                if (default_arg_may_throw(arg)) return TailEhKind::PotentiallyThrowing;
            }
            return TailEhKind::NonThrowing;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            if (ctor_may_throw(ctor)) return TailEhKind::PotentiallyThrowing;
            for (const Expr* arg : ctor->arguments()) {
                if (default_arg_may_throw(arg)) return TailEhKind::PotentiallyThrowing;
            }
            return TailEhKind::NonThrowing;
        }
        return TailEhKind::PotentiallyThrowing;
    }
    if (const auto dtor_item = b->back().getAs<CFGImplicitDtor>()) {
        return dtor_may_throw(context, *dtor_item) ? TailEhKind::PotentiallyThrowing
                                                   : TailEhKind::NonThrowing;
    }
    return TailEhKind::PotentiallyThrowing;
}

// ============================================================================
// Check 9a Helpers: SAFECPP_OUT_PARAM Definite-Write CFG Analyzer
// ============================================================================

enum class OutInitState : uint8_t {
    Uninit = 0,
    MaybeUninit = 1,
    Init = 2,
};

OutInitState join_out_init(OutInitState a, OutInitState b) {
    if (a == b) return a;
    return OutInitState::MaybeUninit;
}

bool has_out_param_annotation(const FunctionDecl* fn, unsigned param_idx) {
    if (!fn || param_idx >= fn->getNumParams()) return false;
    auto check_single = [&](const FunctionDecl* candidate) -> bool {
        if (!candidate || param_idx >= candidate->getNumParams()) return false;
        if (safecpp_plugin::has_annotation(candidate->getParamDecl(param_idx),
                                           "safecpp.out_param")) {
            return true;
        }
        for (const FunctionDecl* redecl : candidate->redecls()) {
            if (param_idx < redecl->getNumParams() &&
                safecpp_plugin::has_annotation(redecl->getParamDecl(param_idx),
                                               "safecpp.out_param")) {
                return true;
            }
        }
        return false;
    };
    if (check_single(fn)) return true;
    if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
        llvm::SmallVector<const CXXMethodDecl*, 8> worklist(md->overridden_methods().begin(),
                                                            md->overridden_methods().end());
        llvm::DenseSet<const CXXMethodDecl*> seen;
        while (!worklist.empty()) {
            const CXXMethodDecl* base_md = worklist.pop_back_val();
            if (!base_md || !seen.insert(base_md->getCanonicalDecl()).second) continue;
            if (check_single(base_md)) return true;
            for (const CXXMethodDecl* next : base_md->overridden_methods()) {
                worklist.push_back(next);
            }
        }
    }
    return false;
}

class OutParamAnalyzer {
    ASTContext& context;
    const FunctionDecl* fn;
    std::function<void(SourceLocation, SourceRange, DiagKind, llvm::StringRef)> report_fn;

    bool fn_returns_void = false;
    bool fn_returns_bool = false;
    llvm::SmallVector<const ParmVarDecl*, 4> out_params;
    llvm::SmallVector<std::optional<uint64_t>, 4> out_param_byte_sizes;

    struct ObjectModel {
        static constexpr uint32_t kInvalidNode = std::numeric_limits<uint32_t>::max();
        static constexpr uint32_t kEmptyNode = std::numeric_limits<uint32_t>::max() - 1;
        static constexpr unsigned kMaxNodes = 256;
        static constexpr uint64_t kMaxExpandedArrayLen = 32;

        enum class NodeKind : uint8_t {
            Leaf,
            Product,
            Union,
        };

        struct Node {
            NodeKind kind = NodeKind::Leaf;
            uint32_t parent = kInvalidNode;
            uint32_t subtree_end = 0;
            uint32_t nearest_union = kInvalidNode;
            llvm::SmallVector<uint32_t, 4> children;
            std::optional<uint64_t> bit_offset;
            uint64_t bit_size = 0;
            const RecordDecl* record_decl = nullptr;
            const FieldDecl* field_decl = nullptr;
            const CXXRecordDecl* base_decl = nullptr;
            bool is_virtual_base = false;
            bool is_complete_obj = false;
            bool is_array = false;
            bool is_std_array = false;
            uint64_t array_len = 0;
            uint64_t array_index = 0;
            uint64_t elem_byte_size = 0;
        };

        bool is_vacuously_init = false;
        bool is_void_pointee = false;
        llvm::SmallVector<Node, 8> nodes;

        bool is_descendant(uint32_t ancestor, uint32_t u) const {
            return ancestor < nodes.size() && u >= ancestor && u < nodes[ancestor].subtree_end;
        }

        bool is_strict_descendant(uint32_t ancestor, uint32_t u) const {
            return ancestor < nodes.size() && u > ancestor && u < nodes[ancestor].subtree_end;
        }

        uint32_t find_field_child(uint32_t u, const FieldDecl* can_fd) const {
            if (u >= nodes.size() || !can_fd) return kInvalidNode;
            for (uint32_t c : nodes[u].children) {
                if (nodes[c].field_decl == can_fd) return c;
            }
            return kInvalidNode;
        }

        uint32_t find_field_child_by_name(uint32_t u, llvm::StringRef name) const {
            if (u >= nodes.size()) return kInvalidNode;
            for (uint32_t c : nodes[u].children) {
                if (const FieldDecl* fd = nodes[c].field_decl;
                    fd && fd->getIdentifier() && fd->getName() == name) {
                    return c;
                }
            }
            return kInvalidNode;
        }

        uint32_t find_base_child(uint32_t u, const CXXRecordDecl* can_rd, bool is_virtual) const {
            if (u >= nodes.size() || !can_rd) return kInvalidNode;
            for (uint32_t c : nodes[u].children) {
                if (nodes[c].base_decl == can_rd && nodes[c].is_virtual_base == is_virtual) {
                    return c;
                }
            }
            return kInvalidNode;
        }

        uint32_t find_array_element_child(uint32_t u, int64_t idx) const {
            if (u >= nodes.size() || idx < 0) return kInvalidNode;
            const Node& nd = nodes[u];
            if (nd.kind != NodeKind::Product || !nd.is_array) return kInvalidNode;
            const uint64_t uidx = static_cast<uint64_t>(idx);
            if (uidx >= nd.children.size()) return kInvalidNode;
            return nd.children[static_cast<size_t>(uidx)];
        }

        uint32_t step_derived_to_base(uint32_t cur_node, const CastExpr* cast) const {
            if (!cast || cur_node >= nodes.size()) return kInvalidNode;
            llvm::SmallVector<const CXXBaseSpecifier*, 8> path(cast->path_begin(),
                                                               cast->path_end());
            if (path.empty()) return cur_node;
            int last_virt = -1;
            for (int i = 0; i < static_cast<int>(path.size()); ++i) {
                if (path[i] && path[i]->isVirtual()) {
                    last_virt = i;
                }
            }
            int start_idx = 0;
            if (last_virt >= 0) {
                const CXXRecordDecl* vbase_rd = path[last_virt]->getType()->getAsCXXRecordDecl();
                if (!vbase_rd) return kInvalidNode;
                uint32_t comp = cur_node;
                while (comp != kInvalidNode && !nodes[comp].is_complete_obj) {
                    comp = nodes[comp].parent;
                }
                if (comp == kInvalidNode) return kInvalidNode;
                cur_node = find_base_child(comp, vbase_rd->getCanonicalDecl(), /*is_virtual=*/true);
                if (cur_node == kInvalidNode) return kInvalidNode;
                start_idx = last_virt + 1;
            }
            for (int i = start_idx; i < static_cast<int>(path.size()); ++i) {
                const CXXBaseSpecifier* bs = path[i];
                if (!bs) return kInvalidNode;
                const CXXRecordDecl* base_rd = bs->getType()->getAsCXXRecordDecl();
                if (!base_rd) return kInvalidNode;
                cur_node = find_base_child(cur_node, base_rd->getCanonicalDecl(),
                                           /*is_virtual=*/false);
                if (cur_node == kInvalidNode) return kInvalidNode;
            }
            return cur_node;
        }
    };

    llvm::SmallVector<ObjectModel, 4> out_param_models;
    llvm::SmallVector<unsigned, 4> out_param_node_bases;
    unsigned total_nodes = 0;
    llvm::DenseSet<const Stmt*> cfg_split_ops;
    mutable unsigned default_expr_depth = 0;

    struct CondOutFact {
        bool can_be_true = true;
        bool can_be_false = true;
        llvm::BitVector on_true;
        llvm::BitVector on_false;

        static CondOutFact top(unsigned n) {
            CondOutFact f;
            f.can_be_true = true;
            f.can_be_false = true;
            f.on_true.resize(n, false);
            f.on_false.resize(n, false);
            return f;
        }

        static CondOutFact always_true(unsigned n) {
            CondOutFact f;
            f.can_be_true = true;
            f.can_be_false = false;
            f.on_true.resize(n, false);
            f.on_false.resize(n, false);
            return f;
        }

        static CondOutFact always_false(unsigned n) {
            CondOutFact f;
            f.can_be_true = false;
            f.can_be_false = true;
            f.on_true.resize(n, false);
            f.on_false.resize(n, false);
            return f;
        }

        bool is_top() const {
            return can_be_true && can_be_false && on_true.none() && on_false.none();
        }

        CondOutFact negated() const {
            CondOutFact res;
            res.can_be_true = can_be_false;
            res.can_be_false = can_be_true;
            res.on_true = on_false;
            res.on_false = on_true;
            return res;
        }

        CondOutFact lifted_with(const llvm::BitVector& init_mask,
                                const OutParamAnalyzer& analyzer) const {
            CondOutFact res = *this;
            if (res.can_be_true) {
                res.on_true |= init_mask;
                analyzer.propagate_flat_upward(res.on_true);
            } else {
                res.on_true.reset();
            }
            if (res.can_be_false) {
                res.on_false |= init_mask;
                analyzer.propagate_flat_upward(res.on_false);
            } else {
                res.on_false.reset();
            }
            return res;
        }

        bool operator==(const CondOutFact& o) const {
            return can_be_true == o.can_be_true && can_be_false == o.can_be_false &&
                   on_true == o.on_true && on_false == o.on_false;
        }

        bool operator!=(const CondOutFact& o) const { return !(*this == o); }
    };

    CondOutFact join_cond_facts(const CondOutFact& a,
                                const llvm::BitVector& init_a,
                                const CondOutFact& b,
                                const llvm::BitVector& init_b) const {
        const unsigned n = static_cast<unsigned>(init_a.size());
        CondOutFact res;
        res.can_be_true = a.can_be_true || b.can_be_true;
        res.can_be_false = a.can_be_false || b.can_be_false;
        if (a.can_be_true && b.can_be_true) {
            res.on_true = a.on_true;
            res.on_true |= init_a;
            propagate_flat_upward(res.on_true);
            llvm::BitVector tb = b.on_true;
            tb |= init_b;
            propagate_flat_upward(tb);
            res.on_true &= tb;
        } else if (a.can_be_true) {
            res.on_true = a.on_true;
            res.on_true |= init_a;
            propagate_flat_upward(res.on_true);
        } else if (b.can_be_true) {
            res.on_true = b.on_true;
            res.on_true |= init_b;
            propagate_flat_upward(res.on_true);
        } else {
            res.on_true.resize(n, false);
        }

        if (a.can_be_false && b.can_be_false) {
            res.on_false = a.on_false;
            res.on_false |= init_a;
            propagate_flat_upward(res.on_false);
            llvm::BitVector fb = b.on_false;
            fb |= init_b;
            propagate_flat_upward(fb);
            res.on_false &= fb;
        } else if (a.can_be_false) {
            res.on_false = a.on_false;
            res.on_false |= init_a;
            propagate_flat_upward(res.on_false);
        } else if (b.can_be_false) {
            res.on_false = b.on_false;
            res.on_false |= init_b;
            propagate_flat_upward(res.on_false);
        } else {
            res.on_false.resize(n, false);
        }
        return res;
    }

    struct ByteInterval {
        uint64_t lo = 0;
        uint64_t hi = 0;

        bool operator==(const ByteInterval& o) const { return lo == o.lo && hi == o.hi; }
        bool operator!=(const ByteInterval& o) const { return !(*this == o); }
    };

    struct ByteCoverage {
        // Sorted, disjoint, coalesced half-open byte intervals [lo, hi) in [0, obj_size).
        llvm::SmallVector<ByteInterval, 4> intervals;

        void clear() { intervals.clear(); }

        bool operator==(const ByteCoverage& o) const { return intervals == o.intervals; }
        bool operator!=(const ByteCoverage& o) const { return intervals != o.intervals; }

        bool is_full(uint64_t limit) const {
            if (limit == 0) return true;
            return intervals.size() == 1 && intervals[0].lo == 0 && intervals[0].hi >= limit;
        }

        bool covers_range(uint64_t lo, uint64_t hi) const {
            if (lo >= hi) return true;
            for (const ByteInterval& iv : intervals) {
                if (iv.hi <= lo) continue;
                if (iv.lo > lo) return false;
                return iv.hi >= hi;
            }
            return false;
        }

        bool add_range(uint64_t lo, uint64_t hi, uint64_t limit) {
            if (limit == 0) return true;
            if (lo >= limit || lo >= hi) return is_full(limit);
            if (hi > limit) hi = limit;

            llvm::SmallVector<ByteInterval, 4> next;
            next.reserve(intervals.size() + 1);
            bool inserted = false;
            for (const ByteInterval& iv : intervals) {
                if (iv.hi < lo) {
                    next.push_back(iv);
                } else if (hi < iv.lo) {
                    if (!inserted) {
                        next.push_back({lo, hi});
                        inserted = true;
                    }
                    next.push_back(iv);
                } else {
                    lo = std::min(lo, iv.lo);
                    hi = std::max(hi, iv.hi);
                }
            }
            if (!inserted) {
                next.push_back({lo, hi});
            }
            if (next.size() > 32) {
                next.resize(32);
            }
            intervals = std::move(next);
            return is_full(limit);
        }

        static ByteCoverage intersect(const ByteCoverage& a, const ByteCoverage& b) {
            ByteCoverage res;
            size_t i = 0;
            size_t j = 0;
            while (i < a.intervals.size() && j < b.intervals.size()) {
                const uint64_t lo = std::max(a.intervals[i].lo, b.intervals[j].lo);
                const uint64_t hi = std::min(a.intervals[i].hi, b.intervals[j].hi);
                if (lo < hi) {
                    res.intervals.push_back({lo, hi});
                }
                if (a.intervals[i].hi < b.intervals[j].hi) {
                    ++i;
                } else {
                    ++j;
                }
            }
            return res;
        }
    };

    struct AliasTarget {
        unsigned idx = 0;
        // Subobject node in out_param_models[idx], or ObjectModel::kInvalidNode when not a
        // typed subobject (e.g., pointer-arithmetic shifted raw byte pointer or bitcast).
        uint32_t node = ObjectModel::kInvalidNode;
        // Exact non-negative byte offset from the start of out_params[idx], if known.
        std::optional<uint64_t> byte_offset;
        // True iff this pointer is a decayed array pointer pointing to element 0 of `node`
        // (an array node, e.g., from `int arr[4]` param or `CK_ArrayToPointerDecay`).
        bool is_decayed_array_ptr = false;

        bool has_subobject() const { return node != ObjectModel::kInvalidNode; }

        bool operator==(const AliasTarget& o) const {
            return idx == o.idx && node == o.node && byte_offset == o.byte_offset &&
                   is_decayed_array_ptr == o.is_decayed_array_ptr;
        }
        bool operator!=(const AliasTarget& o) const { return !(*this == o); }
    };

    struct CfgState {
        bool visited = false;
        bool terminated = false;
        bool terminated_by_throw = false;
        llvm::SmallVector<OutInitState, 4> out_params;
        // Must-covered byte ranges per out-param when out_params[i] != OutInitState::Init.
        llvm::SmallVector<ByteCoverage, 4> byte_coverage;
        // Must-initialized subobject nodes per out-param when out_params[i] != OutInitState::Init.
        llvm::SmallVector<llvm::BitVector, 4> node_init;
        // Must-alias map: canonical VarDecl -> out-param alias target + byte offset.
        // Includes the out-parameters themselves so pointer rebinding invalidates them.
        llvm::DenseMap<const VarDecl*, AliasTarget> aliases;
        // Pointer variables whose address was taken or that were bound to a non-const
        // reference/capture; a surviving alias may rebind them indirectly later.
        llvm::DenseSet<const VarDecl*> escaped_ptr_vars;
        // Must-alias map for evaluated postfix ++/-- pointer expressions:
        // UnaryOperator -> out-param target of the pointer's pre-mutation value.
        llvm::DenseMap<const UnaryOperator*, AliasTarget> postfix_expr_aliases;
        // Conditional out-param initialization facts tracked on boolean variables
        // (e.g. `bool ok = try_fill(p);`) and evaluated boolean expressions.
        llvm::DenseMap<const VarDecl*, CondOutFact> bool_guards;
        llvm::DenseSet<const VarDecl*> escaped_bool_vars;
        llvm::DenseMap<const Expr*, CondOutFact> expr_guards;
    };

    static void propagate_node_init_upward(const ObjectModel& model, llvm::BitVector& cov) {
        const uint32_t n = static_cast<uint32_t>(model.nodes.size());
        if (cov.size() < n) return;
        for (uint32_t i = n; i > 0; --i) {
            const uint32_t u = i - 1;
            if (cov.test(u)) continue;
            const ObjectModel::Node& nd = model.nodes[u];
            if (nd.kind == ObjectModel::NodeKind::Product && !nd.children.empty()) {
                bool all = true;
                for (uint32_t c : nd.children) {
                    if (!cov.test(c)) {
                        all = false;
                        break;
                    }
                }
                if (all) cov.set(u);
            } else if (nd.kind == ObjectModel::NodeKind::Union && !nd.children.empty()) {
                for (uint32_t c : nd.children) {
                    if (cov.test(c)) {
                        cov.set(u);
                        break;
                    }
                }
            }
        }
    }

    void propagate_flat_upward(llvm::BitVector& flat) const {
        if (flat.size() < total_nodes) return;
        for (unsigned pi = 0; pi < out_params.size(); ++pi) {
            const ObjectModel& model = out_param_models[pi];
            const unsigned base = out_param_node_bases[pi];
            const uint32_t n = static_cast<uint32_t>(model.nodes.size());
            for (uint32_t i = n; i > 0; --i) {
                const uint32_t u = i - 1;
                if (flat.test(base + u)) continue;
                const ObjectModel::Node& nd = model.nodes[u];
                if (nd.kind == ObjectModel::NodeKind::Product && !nd.children.empty()) {
                    bool all = true;
                    for (uint32_t c : nd.children) {
                        if (!flat.test(base + c)) {
                            all = false;
                            break;
                        }
                    }
                    if (all) flat.set(base + u);
                } else if (nd.kind == ObjectModel::NodeKind::Union && !nd.children.empty()) {
                    for (uint32_t c : nd.children) {
                        if (flat.test(base + c)) {
                            flat.set(base + u);
                            break;
                        }
                    }
                }
            }
        }
    }

    void set_subtree_in_flat_mask(llvm::BitVector& flat, unsigned idx, uint32_t node) const {
        if (idx >= out_param_models.size()) return;
        const ObjectModel& model = out_param_models[idx];
        if (node >= model.nodes.size()) return;
        const unsigned base = out_param_node_bases[idx];
        for (uint32_t u = node; u < model.nodes[node].subtree_end; ++u) {
            flat.set(base + u);
        }
        const ObjectModel::Node& target_nd = model.nodes[node];
        if (!target_nd.is_complete_obj && target_nd.record_decl) {
            if (const auto* cxx = dyn_cast<CXXRecordDecl>(target_nd.record_decl);
                cxx && cxx->getNumVBases() > 0) {
                uint32_t comp = target_nd.parent;
                while (comp != ObjectModel::kInvalidNode && !model.nodes[comp].is_complete_obj) {
                    comp = model.nodes[comp].parent;
                }
                if (comp != ObjectModel::kInvalidNode) {
                    for (const CXXBaseSpecifier& vb : cxx->vbases()) {
                        if (const CXXRecordDecl* vrd = vb.getType()->getAsCXXRecordDecl()) {
                            const uint32_t vnode = model.find_base_child(
                                comp, vrd->getCanonicalDecl(), /*is_virtual=*/true);
                            if (vnode != ObjectModel::kInvalidNode) {
                                for (uint32_t u = vnode; u < model.nodes[vnode].subtree_end; ++u) {
                                    flat.set(base + u);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    llvm::BitVector build_init_mask(const CfgState& state) const {
        llvm::BitVector mask(total_nodes, false);
        for (unsigned i = 0; i < out_params.size(); ++i) {
            const unsigned base = out_param_node_bases[i];
            const unsigned count = static_cast<unsigned>(out_param_models[i].nodes.size());
            if (state.out_params[i] == OutInitState::Init) {
                mask.set(base, base + count);
            } else if (i < state.node_init.size()) {
                for (unsigned u : state.node_init[i].set_bits()) {
                    if (u < count) mask.set(base + u);
                }
            }
        }
        return mask;
    }

    bool join_cfg_state(CfgState& dst, const CfgState& other) const {
        if (!other.visited) return false;
        if (!dst.visited) {
            dst = other;
            dst.terminated = false;
            dst.terminated_by_throw = false;
            return true;
        }
        bool changed = false;
        const llvm::BitVector init_a = build_init_mask(dst);
        const llvm::BitVector init_b = build_init_mask(other);
        const unsigned n = total_nodes;

        for (size_t i = 0; i < dst.out_params.size(); ++i) {
            const OutInitState prev_init = dst.out_params[i];
            const OutInitState next_init = join_out_init(dst.out_params[i], other.out_params[i]);
            ByteCoverage next_cov;
            llvm::BitVector next_nodes(out_param_models[i].nodes.size(), false);
            if (next_init == OutInitState::Init) {
                // Both paths fully initialized; OutInitState::Init subsumes coverage.
            } else if (prev_init == OutInitState::Init) {
                next_cov = other.byte_coverage[i];
                next_nodes = other.node_init[i];
            } else if (other.out_params[i] == OutInitState::Init) {
                next_cov = dst.byte_coverage[i];
                next_nodes = dst.node_init[i];
            } else {
                next_cov = ByteCoverage::intersect(dst.byte_coverage[i], other.byte_coverage[i]);
                next_nodes = dst.node_init[i];
                next_nodes &= other.node_init[i];
            }
            if (next_init != dst.out_params[i]) {
                dst.out_params[i] = next_init;
                changed = true;
            }
            if (next_cov != dst.byte_coverage[i]) {
                dst.byte_coverage[i] = std::move(next_cov);
                changed = true;
            }
            if (next_nodes != dst.node_init[i]) {
                dst.node_init[i] = std::move(next_nodes);
                changed = true;
            }
        }
        for (const VarDecl* vd : other.escaped_ptr_vars) {
            if (dst.escaped_ptr_vars.insert(vd).second) {
                changed = true;
            }
        }
        llvm::SmallVector<const VarDecl*, 4> drop_aliases;
        for (const auto& entry : dst.aliases) {
            const auto oit = other.aliases.find(entry.first);
            if (dst.escaped_ptr_vars.count(entry.first) || oit == other.aliases.end() ||
                oit->second != entry.second) {
                drop_aliases.push_back(entry.first);
            }
        }
        for (const VarDecl* vd : drop_aliases) {
            dst.aliases.erase(vd);
            changed = true;
        }
        llvm::SmallVector<const UnaryOperator*, 4> drop_postfix_aliases;
        for (const auto& entry : dst.postfix_expr_aliases) {
            const auto oit = other.postfix_expr_aliases.find(entry.first);
            if (oit == other.postfix_expr_aliases.end() || oit->second != entry.second) {
                drop_postfix_aliases.push_back(entry.first);
            }
        }
        for (const UnaryOperator* uo : drop_postfix_aliases) {
            dst.postfix_expr_aliases.erase(uo);
            changed = true;
        }

        for (const VarDecl* vd : other.escaped_bool_vars) {
            if (dst.escaped_bool_vars.insert(vd).second) {
                changed = true;
            }
        }

        llvm::SmallVector<const VarDecl*, 8> bool_keys;
        bool_keys.reserve(dst.bool_guards.size() + other.bool_guards.size());
        for (const auto& entry : dst.bool_guards) bool_keys.push_back(entry.first);
        for (const auto& entry : other.bool_guards) {
            if (!dst.bool_guards.count(entry.first)) bool_keys.push_back(entry.first);
        }
        for (const VarDecl* vd : bool_keys) {
            if (dst.escaped_bool_vars.count(vd)) {
                if (dst.bool_guards.erase(vd)) changed = true;
                continue;
            }
            const auto it_a = dst.bool_guards.find(vd);
            const auto it_b = other.bool_guards.find(vd);
            const CondOutFact fa =
                (it_a != dst.bool_guards.end()) ? it_a->second : CondOutFact::top(n);
            const CondOutFact fb =
                (it_b != other.bool_guards.end()) ? it_b->second : CondOutFact::top(n);
            CondOutFact merged = join_cond_facts(fa, init_a, fb, init_b);
            if (merged.is_top()) {
                if (it_a != dst.bool_guards.end()) {
                    dst.bool_guards.erase(it_a);
                    changed = true;
                }
            } else if (it_a == dst.bool_guards.end() || it_a->second != merged) {
                dst.bool_guards[vd] = std::move(merged);
                changed = true;
            }
        }

        llvm::SmallVector<const Expr*, 8> expr_keys;
        expr_keys.reserve(dst.expr_guards.size() + other.expr_guards.size());
        for (const auto& entry : dst.expr_guards) expr_keys.push_back(entry.first);
        for (const auto& entry : other.expr_guards) {
            if (!dst.expr_guards.count(entry.first)) expr_keys.push_back(entry.first);
        }
        for (const Expr* ex : expr_keys) {
            const auto it_a = dst.expr_guards.find(ex);
            const auto it_b = other.expr_guards.find(ex);
            const CondOutFact fa =
                (it_a != dst.expr_guards.end()) ? it_a->second : CondOutFact::top(n);
            const CondOutFact fb =
                (it_b != other.expr_guards.end()) ? it_b->second : CondOutFact::top(n);
            CondOutFact merged = join_cond_facts(fa, init_a, fb, init_b);
            if (merged.is_top()) {
                if (it_a != dst.expr_guards.end()) {
                    dst.expr_guards.erase(it_a);
                    changed = true;
                }
            } else if (it_a == dst.expr_guards.end() || it_a->second != merged) {
                dst.expr_guards[ex] = std::move(merged);
                changed = true;
            }
        }
        return changed;
    }

    static const Expr* strip_lvalue_wrappers(const Expr* e) {
        while (e) {
            e = e->IgnoreParens();
            if (const auto* cast = dyn_cast<ImplicitCastExpr>(e)) {
                const CastKind ck = cast->getCastKind();
                if (ck == CK_NoOp || ck == CK_ArrayToPointerDecay) {
                    e = cast->getSubExpr();
                    continue;
                }
            }
            if (const auto* clean = dyn_cast<ExprWithCleanups>(e)) {
                e = clean->getSubExpr();
                continue;
            }
            break;
        }
        return e;
    }

    static const Expr* strip_ptr_casts(const Expr* e) {
        while (e) {
            e = e->IgnoreParens();
            if (const auto* cast = dyn_cast<CastExpr>(e)) {
                e = cast->getSubExpr();
                continue;
            }
            if (const auto* clean = dyn_cast<ExprWithCleanups>(e)) {
                e = clean->getSubExpr();
                continue;
            }
            break;
        }
        return e;
    }

    static const Expr* strip_parens_and_cleanups(const Expr* e) {
        while (e) {
            e = e->IgnoreParens();
            if (const auto* clean = dyn_cast<ExprWithCleanups>(e)) {
                e = clean->getSubExpr();
                continue;
            }
            break;
        }
        return e;
    }

    static const Expr* unwrap_xvalue_move_or_forward(const Expr* expr) {
        const Expr* cur = strip_lvalue_wrappers(expr);
        const Expr* unwrapped = nullptr;
        for (unsigned depth = 0; depth < 16; ++depth) {
            const auto* call = dyn_cast_or_null<CallExpr>(cur);
            if (!call) break;
            const FunctionDecl* callee = call->getDirectCallee();
            if (!callee || !callee->isInStdNamespace() || !callee->getIdentifier() ||
                call->getNumArgs() != 1) {
                break;
            }
            const llvm::StringRef name = callee->getName();
            if (name != "move" && name != "forward") break;
            unwrapped = call->getArg(0);
            cur = strip_lvalue_wrappers(unwrapped);
        }
        return unwrapped;
    }

    std::optional<uint64_t> get_pointee_byte_size(QualType ty) const {
        if (ty.isNull() || ty->isDependentType() || ty->isVoidType() || ty->isIncompleteType() ||
            ty->isFunctionType() || !ty->isConstantSizeType()) {
            return std::nullopt;
        }
        const CharUnits sz = context.getTypeSizeInChars(ty);
        if (sz.isNegative()) return std::nullopt;
        return static_cast<uint64_t>(sz.getQuantity());
    }

    QualType get_out_param_target_type(const ParmVarDecl* param) const {
        if (!param) return QualType();
        const QualType pt = param->getType();
        if (pt.isNull()) return QualType();
        if (const auto* dt = pt->getAs<DecayedType>()) {
            const QualType orig = dt->getOriginalType();
            if (!orig.isNull() && orig->isConstantArrayType()) {
                return orig;
            }
            const QualType decayed = dt->getDecayedType().getCanonicalType();
            if (!decayed->isPointerType()) return QualType();
            return decayed->getPointeeType();
        }
        const QualType can = pt.getCanonicalType();
        if (can->isReferenceType()) {
            return can.getNonReferenceType();
        }
        if (can->isPointerType()) {
            return can->getPointeeType();
        }
        return QualType();
    }

    bool decompose_std_array_for_out_param(QualType qt,
                                           QualType& elem_ty,
                                           uint64_t& count) const {
        if (qt.isNull() || qt->isDependentType() || qt->isIncompleteType()) return false;
        qt = qt.getCanonicalType().getUnqualifiedType();
        const auto* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const auto* ctsd = dyn_cast<ClassTemplateSpecializationDecl>(rd);
        if (!ctsd || !ctsd->isInStdNamespace() || !ctsd->getIdentifier() ||
            ctsd->getName() != "array") {
            return false;
        }
        const TemplateArgumentList& targs = ctsd->getTemplateArgs();
        if (targs.size() < 2) return false;
        if (targs[0].getKind() != TemplateArgument::Type ||
            targs[1].getKind() != TemplateArgument::Integral) {
            return false;
        }
        const llvm::APSInt n_val = targs[1].getAsIntegral();
        if (n_val.isNegative() || n_val.getActiveBits() > 64) return false;
        const uint64_t n = n_val.getZExtValue();
        const QualType et = targs[0].getAsType().getCanonicalType();
        if (et.isNull() || et->isIncompleteType() || et->isDependentType()) return false;
        if (n == 0) {
            elem_ty = et;
            count = 0;
            return true;
        }
        const auto arr_bytes = get_pointee_byte_size(qt);
        const auto elem_bytes = get_pointee_byte_size(et);
        if (!arr_bytes || !elem_bytes || *elem_bytes == 0 ||
            n > std::numeric_limits<uint64_t>::max() / *elem_bytes ||
            *arr_bytes != n * *elem_bytes) {
            return false;
        }
        elem_ty = et;
        count = n;
        return true;
    }

    bool is_encapsulated_system_record(const RecordDecl* rd) const {
        if (!rd || rd->isUnion()) return false;
        const auto* cxx = dyn_cast<CXXRecordDecl>(rd);
        if (!cxx) return false;
        if (!context.getSourceManager().isInSystemHeader(rd->getLocation())) return false;
        if (const auto* ctsd = dyn_cast<ClassTemplateSpecializationDecl>(cxx);
            ctsd && ctsd->isInStdNamespace() && ctsd->getIdentifier() &&
            ctsd->getName() == "pair") {
            return false;
        }
        for (const FieldDecl* fd : rd->fields()) {
            if (fd->isUnnamedBitField()) continue;
            if (fd->getAccess() != AS_public) return true;
        }
        for (const CXXBaseSpecifier& bs : cxx->bases()) {
            if (bs.getAccessSpecifier() != AS_public) {
                if (const CXXRecordDecl* base_rd = bs.getType()->getAsCXXRecordDecl();
                    base_rd && base_rd->isCompleteDefinition() && !base_rd->isEmpty()) {
                    return true;
                }
            }
        }
        return false;
    }

    enum class StdArrayAccessorKind : uint8_t {
        None,
        Subscript,
        At,
        Front,
        Back,
        Data,
        BeginEnd,
    };

    static StdArrayAccessorKind classify_std_array_accessor(const FunctionDecl* callee) {
        const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
        if (!md || !md->isInstance()) return StdArrayAccessorKind::None;
        const auto* ctsd = dyn_cast_or_null<ClassTemplateSpecializationDecl>(md->getParent());
        if (!ctsd || !ctsd->isInStdNamespace() || !ctsd->getIdentifier() ||
            ctsd->getName() != "array") {
            return StdArrayAccessorKind::None;
        }
        if (md->getOverloadedOperator() == OO_Subscript) {
            return StdArrayAccessorKind::Subscript;
        }
        if (const IdentifierInfo* id = md->getIdentifier()) {
            const llvm::StringRef name = id->getName();
            if (name == "at") return StdArrayAccessorKind::At;
            if (name == "front") return StdArrayAccessorKind::Front;
            if (name == "back") return StdArrayAccessorKind::Back;
            if (name == "data") return StdArrayAccessorKind::Data;
            if (name == "begin" || name == "end" || name == "rbegin" || name == "rend" ||
                name == "cbegin" || name == "cend" || name == "crbegin" || name == "crend") {
                return StdArrayAccessorKind::BeginEnd;
            }
        }
        return StdArrayAccessorKind::None;
    }

    static bool is_std_get_on_pair_or_array(const FunctionDecl* callee,
                                            const Expr* arg0,
                                            uint64_t& index_out,
                                            bool& is_array_out) {
        if (!callee || !arg0 || !callee->isInStdNamespace() || !callee->getIdentifier() ||
            callee->getName() != "get") {
            return false;
        }
        const TemplateArgumentList* targs = callee->getTemplateSpecializationArgs();
        if (!targs || targs->size() < 1 || targs->get(0).getKind() != TemplateArgument::Integral) {
            return false;
        }
        const llvm::APSInt iv = targs->get(0).getAsIntegral();
        if (iv.isNegative() || iv.getActiveBits() > 64) return false;
        const QualType at = arg0->getType().getNonReferenceType().getCanonicalType().getUnqualifiedType();
        const auto* ctsd = dyn_cast_or_null<ClassTemplateSpecializationDecl>(at->getAsCXXRecordDecl());
        if (!ctsd || !ctsd->isInStdNamespace() || !ctsd->getIdentifier()) return false;
        const llvm::StringRef cname = ctsd->getName();
        if (cname == "array") {
            is_array_out = true;
        } else if (cname == "pair") {
            is_array_out = false;
        } else {
            return false;
        }
        index_out = iv.getZExtValue();
        return true;
    }

    ObjectModel build_object_model(QualType target_ty) const {
        ObjectModel model;
        if (target_ty.isNull()) {
            ObjectModel::Node root;
            root.kind = ObjectModel::NodeKind::Leaf;
            root.subtree_end = 1;
            root.is_complete_obj = true;
            model.nodes.push_back(std::move(root));
            return model;
        }
        const QualType can = target_ty.getCanonicalType().getUnqualifiedType();
        if (can->isVoidType()) {
            model.is_void_pointee = true;
        }
        if (const auto* ctsd =
                dyn_cast_or_null<ClassTemplateSpecializationDecl>(can->getAsCXXRecordDecl());
            ctsd && ctsd->isInStdNamespace() && ctsd->getIdentifier() &&
            ctsd->getName() == "array") {
            const TemplateArgumentList& targs = ctsd->getTemplateArgs();
            if (targs.size() >= 2 && targs[1].getKind() == TemplateArgument::Integral &&
                targs[1].getAsIntegral() == 0) {
                model.is_vacuously_init = true;
                ObjectModel::Node dummy;
                dummy.kind = ObjectModel::NodeKind::Leaf;
                dummy.bit_offset = uint64_t{0};
                dummy.bit_size = 0;
                dummy.is_complete_obj = true;
                dummy.subtree_end = 1;
                model.nodes.push_back(std::move(dummy));
                return model;
            }
        }
        if (can->isDependentType() || can->isVoidType() || can->isIncompleteType() ||
            can->isFunctionType() || !can->isConstantSizeType()) {
            ObjectModel::Node root;
            root.kind = ObjectModel::NodeKind::Leaf;
            root.bit_offset = uint64_t{0};
            root.bit_size = 0;
            root.subtree_end = 1;
            root.is_complete_obj = true;
            model.nodes.push_back(std::move(root));
            return model;
        }

        auto add_bits = [](std::optional<uint64_t> base,
                           uint64_t delta) -> std::optional<uint64_t> {
            if (!base) return std::nullopt;
            if (delta > std::numeric_limits<uint64_t>::max() - *base) return std::nullopt;
            return *base + delta;
        };

        std::function<uint32_t(QualType, std::optional<uint64_t>, bool, bool, uint32_t, uint32_t,
                               unsigned)>
            build_node = [&](QualType qt,
                             std::optional<uint64_t> base_bit,
                             bool is_complete_obj,
                             bool is_no_unique_address,
                             uint32_t parent,
                             uint32_t nearest_union,
                             unsigned depth) -> uint32_t {
            if (model.nodes.size() >= ObjectModel::kMaxNodes) {
                return ObjectModel::kInvalidNode;
            }
            if (qt.isNull()) return ObjectModel::kInvalidNode;
            qt = qt.getCanonicalType().getUnqualifiedType();
            if (qt->isDependentType() || qt->isIncompleteType() || !qt->isConstantSizeType()) {
                const uint32_t u = static_cast<uint32_t>(model.nodes.size());
                ObjectModel::Node nd;
                nd.kind = ObjectModel::NodeKind::Leaf;
                nd.parent = parent;
                nd.nearest_union = nearest_union;
                nd.bit_offset = base_bit;
                nd.bit_size = 0;
                nd.is_complete_obj = is_complete_obj;
                nd.subtree_end = u + 1;
                model.nodes.push_back(std::move(nd));
                return u;
            }

            const uint64_t total_bits = context.getTypeSize(qt);

            // 1. Constant-size array or std::array<T, N>
            QualType arr_elem_ty;
            uint64_t arr_count = 0;
            bool is_std_arr = false;
            bool is_arr = false;
            if (const auto* cat = context.getAsConstantArrayType(qt)) {
                arr_elem_ty = cat->getElementType();
                arr_count = cat->getZExtSize();
                is_arr = true;
            } else if (decompose_std_array_for_out_param(qt, arr_elem_ty, arr_count)) {
                is_std_arr = true;
                is_arr = true;
            }
            if (is_arr) {
                if (arr_count == 0) {
                    return ObjectModel::kEmptyNode;
                }
                const auto elem_bytes_opt = get_pointee_byte_size(arr_elem_ty);
                const uint64_t elem_bytes = elem_bytes_opt ? *elem_bytes_opt : 0;
                const uint64_t elem_bits = context.getTypeSize(arr_elem_ty);
                const uint32_t u = static_cast<uint32_t>(model.nodes.size());
                ObjectModel::Node nd;
                nd.kind = ObjectModel::NodeKind::Product;
                nd.parent = parent;
                nd.nearest_union = nearest_union;
                nd.bit_offset = base_bit;
                nd.bit_size = total_bits;
                nd.is_complete_obj = is_complete_obj;
                nd.is_array = true;
                nd.is_std_array = is_std_arr;
                nd.array_len = arr_count;
                nd.elem_byte_size = elem_bytes;
                if (is_std_arr) {
                    if (const RecordDecl* rd = qt->getAsRecordDecl()) {
                        nd.record_decl = cast<RecordDecl>(rd->getCanonicalDecl());
                    }
                }
                model.nodes.push_back(std::move(nd));

                if (depth > 16 || arr_count > ObjectModel::kMaxExpandedArrayLen) {
                    // Check if element type is vacuously empty via a quick probe.
                    const size_t probe_saved = model.nodes.size();
                    const uint32_t probe =
                        build_node(arr_elem_ty, base_bit, /*is_complete_obj=*/true,
                                   /*is_no_unique_address=*/false, u, nearest_union, depth + 1);
                    model.nodes.resize(probe_saved);
                    if (probe == ObjectModel::kEmptyNode) {
                        model.nodes.resize(u);
                        return ObjectModel::kEmptyNode;
                    }
                    model.nodes[u].kind = ObjectModel::NodeKind::Leaf;
                    model.nodes[u].children.clear();
                    model.nodes[u].subtree_end = u + 1;
                    return u;
                }

                bool overflow = false;
                for (uint64_t k = 0; k < arr_count; ++k) {
                    std::optional<uint64_t> elem_off;
                    if (base_bit && elem_bits > 0 &&
                        k <= std::numeric_limits<uint64_t>::max() / elem_bits) {
                        elem_off = add_bits(base_bit, k * elem_bits);
                    }
                    const uint32_t c =
                        build_node(arr_elem_ty, elem_off, /*is_complete_obj=*/true,
                                   /*is_no_unique_address=*/false, u, nearest_union, depth + 1);
                    if (k == 0 && c == ObjectModel::kEmptyNode) {
                        model.nodes.resize(u);
                        return ObjectModel::kEmptyNode;
                    }
                    if (c == ObjectModel::kInvalidNode) {
                        overflow = true;
                        break;
                    }
                    model.nodes[c].array_index = k;
                    model.nodes[u].children.push_back(c);
                }
                if (overflow) {
                    model.nodes.resize(u + 1);
                    model.nodes[u].kind = ObjectModel::NodeKind::Leaf;
                    model.nodes[u].children.clear();
                    model.nodes[u].subtree_end = u + 1;
                    return u;
                }
                model.nodes[u].subtree_end = static_cast<uint32_t>(model.nodes.size());
                return u;
            }

            // 2. Record (struct / class / union)
            if (const RecordDecl* rd = qt->getAsRecordDecl()) {
                rd = rd->getDefinition();
                if (!rd || !rd->isCompleteDefinition() || rd->isInvalidDecl() ||
                    rd->isDependentContext() || depth > 16 || is_encapsulated_system_record(rd)) {
                    const uint32_t u = static_cast<uint32_t>(model.nodes.size());
                    ObjectModel::Node nd;
                    nd.kind = ObjectModel::NodeKind::Leaf;
                    nd.parent = parent;
                    nd.nearest_union = nearest_union;
                    nd.bit_offset = base_bit;
                    uint64_t obj_bits = total_bits;
                    if (rd && rd->isCompleteDefinition() && !rd->isInvalidDecl() &&
                        !rd->isDependentContext()) {
                        const ASTRecordLayout& layout = context.getASTRecordLayout(rd);
                        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
                            if (!is_complete_obj) {
                                obj_bits =
                                    static_cast<uint64_t>(context.toBits(layout.getNonVirtualSize()));
                            } else if (is_no_unique_address) {
                                obj_bits =
                                    static_cast<uint64_t>(context.toBits(layout.getDataSize()));
                            }
                        }
                        nd.record_decl = cast<RecordDecl>(rd->getCanonicalDecl());
                    }
                    nd.bit_size = obj_bits;
                    nd.is_complete_obj = is_complete_obj;
                    nd.subtree_end = u + 1;
                    model.nodes.push_back(std::move(nd));
                    return u;
                }

                const ASTRecordLayout& layout = context.getASTRecordLayout(rd);
                const auto* cxx = dyn_cast<CXXRecordDecl>(rd);
                uint64_t obj_bits = total_bits;
                if (cxx) {
                    if (!is_complete_obj) {
                        obj_bits =
                            static_cast<uint64_t>(context.toBits(layout.getNonVirtualSize()));
                    } else if (is_no_unique_address) {
                        obj_bits = static_cast<uint64_t>(context.toBits(layout.getDataSize()));
                    }
                }

                const uint32_t u = static_cast<uint32_t>(model.nodes.size());
                ObjectModel::Node nd;
                nd.kind = rd->isUnion() ? ObjectModel::NodeKind::Union
                                        : ObjectModel::NodeKind::Product;
                nd.parent = parent;
                nd.nearest_union = nearest_union;
                nd.bit_offset = base_bit;
                nd.bit_size = obj_bits;
                nd.record_decl = cast<RecordDecl>(rd->getCanonicalDecl());
                nd.is_complete_obj = is_complete_obj;
                model.nodes.push_back(std::move(nd));

                bool overflow = false;
                if (rd->isUnion()) {
                    for (const FieldDecl* fd : rd->fields()) {
                        if (fd->isUnnamedBitField()) continue;
                        const uint64_t foff_rel = layout.getFieldOffset(fd->getFieldIndex());
                        const std::optional<uint64_t> foff = add_bits(base_bit, foff_rel);
                        if (fd->isBitField()) {
                            const uint64_t bw = fd->getBitWidthValue();
                            if (bw == 0) continue;
                            if (model.nodes.size() >= ObjectModel::kMaxNodes) {
                                overflow = true;
                                break;
                            }
                            const uint32_t c = static_cast<uint32_t>(model.nodes.size());
                            ObjectModel::Node bf;
                            bf.kind = ObjectModel::NodeKind::Leaf;
                            bf.parent = u;
                            bf.nearest_union = u;
                            bf.bit_offset = foff;
                            bf.bit_size = bw;
                            bf.field_decl = fd->getCanonicalDecl();
                            bf.is_complete_obj = true;
                            bf.subtree_end = c + 1;
                            model.nodes.push_back(std::move(bf));
                            model.nodes[u].children.push_back(c);
                            continue;
                        }
                        if (fd->getType()->isReferenceType()) continue;
                        const uint32_t c = build_node(
                            fd->getType(), foff, /*is_complete_obj=*/true,
                            fd->hasAttr<NoUniqueAddressAttr>(), u, /*nearest_union=*/u, depth + 1);
                        if (c == ObjectModel::kInvalidNode) {
                            overflow = true;
                            break;
                        }
                        if (c == ObjectModel::kEmptyNode) {
                            // Inside a union, an empty member is still selectable/activatable
                            // (writing `u.empty = {}` activates it, while writing nothing warns).
                            if (model.nodes.size() >= ObjectModel::kMaxNodes) {
                                overflow = true;
                                break;
                            }
                            const uint32_t ec = static_cast<uint32_t>(model.nodes.size());
                            ObjectModel::Node ef;
                            ef.kind = ObjectModel::NodeKind::Leaf;
                            ef.parent = u;
                            ef.nearest_union = u;
                            ef.bit_offset = foff;
                            ef.bit_size =
                                fd->getType()->isConstantSizeType()
                                    ? context.getTypeSize(fd->getType())
                                    : 0;
                            ef.field_decl = fd->getCanonicalDecl();
                            ef.is_complete_obj = true;
                            ef.subtree_end = ec + 1;
                            model.nodes.push_back(std::move(ef));
                            model.nodes[u].children.push_back(ec);
                            continue;
                        }
                        model.nodes[c].field_decl = fd->getCanonicalDecl();
                        model.nodes[u].children.push_back(c);
                    }
                } else {
                    // Non-union struct/class: non-virtual bases, virtual bases (if complete), fields.
                    if (cxx) {
                        for (const CXXBaseSpecifier& bs : cxx->bases()) {
                            if (bs.isVirtual()) continue;
                            const CXXRecordDecl* base_rd = bs.getType()->getAsCXXRecordDecl();
                            if (!base_rd) continue;
                            base_rd = base_rd->getDefinition();
                            if (!base_rd || !base_rd->isCompleteDefinition() ||
                                base_rd->isInvalidDecl() || base_rd->isDependentContext()) {
                                continue;
                            }
                            const CharUnits boff = layout.getBaseClassOffset(base_rd);
                            std::optional<uint64_t> boff_bits;
                            if (!boff.isNegative()) {
                                boff_bits = add_bits(base_bit,
                                                     static_cast<uint64_t>(context.toBits(boff)));
                            }
                            const uint32_t c = build_node(
                                bs.getType(), boff_bits, /*is_complete_obj=*/false,
                                /*is_no_unique_address=*/false, u, nearest_union, depth + 1);
                            if (c == ObjectModel::kEmptyNode) continue;
                            if (c == ObjectModel::kInvalidNode) {
                                overflow = true;
                                break;
                            }
                            model.nodes[c].base_decl = base_rd->getCanonicalDecl();
                            model.nodes[c].is_virtual_base = false;
                            model.nodes[u].children.push_back(c);
                        }
                        if (!overflow && is_complete_obj) {
                            for (const CXXBaseSpecifier& vb : cxx->vbases()) {
                                const CXXRecordDecl* vbase_rd = vb.getType()->getAsCXXRecordDecl();
                                if (!vbase_rd) continue;
                                vbase_rd = vbase_rd->getDefinition();
                                if (!vbase_rd || !vbase_rd->isCompleteDefinition() ||
                                    vbase_rd->isInvalidDecl() || vbase_rd->isDependentContext()) {
                                    continue;
                                }
                                // Virtual base offsets are fixed for member subobjects (depth > 0)
                                // or effectively-final classes; leave unknown for non-final top-level
                                // pointer/ref params so partial memset cannot guess runtime offsets.
                                std::optional<uint64_t> vboff_bits;
                                if (depth > 0 || cxx->isEffectivelyFinal()) {
                                    const CharUnits vboff = layout.getVBaseClassOffset(vbase_rd);
                                    if (!vboff.isNegative()) {
                                        vboff_bits = add_bits(
                                            base_bit,
                                            static_cast<uint64_t>(context.toBits(vboff)));
                                    }
                                }
                                const uint32_t c = build_node(
                                    vb.getType(), vboff_bits, /*is_complete_obj=*/false,
                                    /*is_no_unique_address=*/false, u, nearest_union, depth + 1);
                                if (c == ObjectModel::kEmptyNode) continue;
                                if (c == ObjectModel::kInvalidNode) {
                                    overflow = true;
                                    break;
                                }
                                model.nodes[c].base_decl = vbase_rd->getCanonicalDecl();
                                model.nodes[c].is_virtual_base = true;
                                model.nodes[u].children.push_back(c);
                            }
                        }
                    }
                    if (!overflow) {
                        for (const FieldDecl* fd : rd->fields()) {
                            if (fd->isUnnamedBitField()) continue;
                            const uint64_t foff_rel = layout.getFieldOffset(fd->getFieldIndex());
                            const std::optional<uint64_t> foff = add_bits(base_bit, foff_rel);
                            if (fd->isBitField()) {
                                const uint64_t bw = fd->getBitWidthValue();
                                if (bw == 0) continue;
                                if (model.nodes.size() >= ObjectModel::kMaxNodes) {
                                    overflow = true;
                                    break;
                                }
                                const uint32_t c = static_cast<uint32_t>(model.nodes.size());
                                ObjectModel::Node bf;
                                bf.kind = ObjectModel::NodeKind::Leaf;
                                bf.parent = u;
                                bf.nearest_union = nearest_union;
                                bf.bit_offset = foff;
                                bf.bit_size = bw;
                                bf.field_decl = fd->getCanonicalDecl();
                                bf.is_complete_obj = true;
                                bf.subtree_end = c + 1;
                                model.nodes.push_back(std::move(bf));
                                model.nodes[u].children.push_back(c);
                                continue;
                            }
                            if (fd->getType()->isReferenceType()) {
                                if (model.nodes.size() >= ObjectModel::kMaxNodes) {
                                    overflow = true;
                                    break;
                                }
                                const uint32_t c = static_cast<uint32_t>(model.nodes.size());
                                ObjectModel::Node rf;
                                rf.kind = ObjectModel::NodeKind::Leaf;
                                rf.parent = u;
                                rf.nearest_union = nearest_union;
                                rf.bit_offset = foff;
                                rf.bit_size = context.getTypeSize(context.VoidPtrTy);
                                rf.field_decl = fd->getCanonicalDecl();
                                rf.is_complete_obj = true;
                                rf.subtree_end = c + 1;
                                model.nodes.push_back(std::move(rf));
                                model.nodes[u].children.push_back(c);
                                continue;
                            }
                            const uint32_t c =
                                build_node(fd->getType(), foff, /*is_complete_obj=*/true,
                                           fd->hasAttr<NoUniqueAddressAttr>(), u, nearest_union,
                                           depth + 1);
                            if (c == ObjectModel::kEmptyNode) continue;
                            if (c == ObjectModel::kInvalidNode) {
                                overflow = true;
                                break;
                            }
                            model.nodes[c].field_decl = fd->getCanonicalDecl();
                            model.nodes[u].children.push_back(c);
                        }
                    }
                }

                if (overflow) {
                    model.nodes.resize(u + 1);
                    model.nodes[u].kind = ObjectModel::NodeKind::Leaf;
                    model.nodes[u].children.clear();
                    model.nodes[u].subtree_end = u + 1;
                    return u;
                }
                if (model.nodes[u].children.empty()) {
                    if (u == 0 && cxx && cxx->isDynamicClass()) {
                        model.nodes[u].kind = ObjectModel::NodeKind::Leaf;
                        model.nodes[u].subtree_end = u + 1;
                        return u;
                    }
                    model.nodes.resize(u);
                    return ObjectModel::kEmptyNode;
                }
                model.nodes[u].subtree_end = static_cast<uint32_t>(model.nodes.size());
                return u;
            }

            // 3. Scalar / primitive / pointer / enum / vector / complex leaf
            const uint32_t u = static_cast<uint32_t>(model.nodes.size());
            ObjectModel::Node nd;
            nd.kind = ObjectModel::NodeKind::Leaf;
            nd.parent = parent;
            nd.nearest_union = nearest_union;
            nd.bit_offset = base_bit;
            nd.bit_size = total_bits;
            nd.is_complete_obj = is_complete_obj;
            nd.subtree_end = u + 1;
            model.nodes.push_back(std::move(nd));
            return u;
        };

        const uint32_t root = build_node(can, uint64_t{0}, /*is_complete_obj=*/true,
                                         /*is_no_unique_address=*/false,
                                         ObjectModel::kInvalidNode, ObjectModel::kInvalidNode,
                                         /*depth=*/0);
        if (root == ObjectModel::kEmptyNode) {
            model.is_vacuously_init = true;
            ObjectModel::Node dummy;
            dummy.kind = ObjectModel::NodeKind::Leaf;
            dummy.bit_offset = uint64_t{0};
            dummy.bit_size = 0;
            dummy.is_complete_obj = true;
            dummy.subtree_end = 1;
            model.nodes.push_back(std::move(dummy));
        } else if (root == ObjectModel::kInvalidNode || model.nodes.empty()) {
            ObjectModel::Node fallback;
            fallback.kind = ObjectModel::NodeKind::Leaf;
            fallback.bit_offset = uint64_t{0};
            fallback.bit_size = context.getTypeSize(can);
            fallback.is_complete_obj = true;
            fallback.subtree_end = 1;
            model.nodes.push_back(std::move(fallback));
        }
        return model;
    }

    std::optional<int64_t> eval_const_int64(const Expr* e) const {
        if (!e || e->isValueDependent() || e->isTypeDependent()) return std::nullopt;
        Expr::EvalResult res;
        if (!e->EvaluateAsInt(res, context)) return std::nullopt;
        const llvm::APSInt& v = res.Val.getInt();
        if (v.isSigned()) {
            if (v.getSignificantBits() > 64) return std::nullopt;
            return v.getSExtValue();
        }
        if (v.getActiveBits() > 63) return std::nullopt;
        return static_cast<int64_t>(v.getZExtValue());
    }

    std::optional<uint64_t> eval_const_count(const Expr* e) const {
        if (!e || e->isValueDependent() || e->isTypeDependent()) return std::nullopt;
        Expr::EvalResult res;
        if (!e->EvaluateAsInt(res, context)) return std::nullopt;
        const llvm::APSInt& v = res.Val.getInt();
        if (v.isNonPositive()) return uint64_t{0};
        return v.getLimitedValue();
    }

    static std::optional<uint64_t> add_scaled_offset(uint64_t base_off,
                                                     int64_t sign,
                                                     int64_t index,
                                                     uint64_t elem_size) {
        if (elem_size == 0 || index == 0) return base_off;
        const __int128 delta = static_cast<__int128>(sign) * static_cast<__int128>(index) *
                               static_cast<__int128>(elem_size);
        const __int128 res = static_cast<__int128>(base_off) + delta;
        if (res < 0 || res > static_cast<__int128>(std::numeric_limits<uint64_t>::max())) {
            return std::nullopt;
        }
        return static_cast<uint64_t>(res);
    }

    std::optional<uint64_t> get_derived_to_base_offset(const CastExpr* cast) const {
        if (!cast) return std::nullopt;
        const Expr* sub = cast->getSubExpr();
        if (!sub) return std::nullopt;
        QualType sub_ty = sub->getType();
        if (sub_ty.isNull()) return std::nullopt;
        sub_ty = sub_ty.getNonReferenceType();
        if (sub_ty->isPointerType()) {
            sub_ty = sub_ty->getPointeeType();
        }
        const CXXRecordDecl* cur_rd = sub_ty->getAsCXXRecordDecl();
        uint64_t total_off = 0;
        for (const CXXBaseSpecifier* bs : cast->path()) {
            if (!bs || bs->isVirtual()) return std::nullopt;
            const CXXRecordDecl* base_rd = bs->getType()->getAsCXXRecordDecl();
            if (!cur_rd || !base_rd || cur_rd->isDependentType() || cur_rd->isInvalidDecl() ||
                !cur_rd->isCompleteDefinition()) {
                return std::nullopt;
            }
            const ASTRecordLayout& layout = context.getASTRecordLayout(cur_rd);
            const CharUnits off = layout.getBaseClassOffset(base_rd);
            if (off.isNegative()) return std::nullopt;
            const uint64_t q = static_cast<uint64_t>(off.getQuantity());
            if (q > std::numeric_limits<uint64_t>::max() - total_off) return std::nullopt;
            total_off += q;
            cur_rd = base_rd;
        }
        return total_off;
    }

    std::optional<AliasTarget> step_pointer_offset(const AliasTarget& base_loc,
                                                   int64_t sign,
                                                   std::optional<int64_t> idx_val,
                                                   QualType elem_ty) const {
        if (base_loc.idx >= out_param_models.size()) return std::nullopt;
        const ObjectModel& model = out_param_models[base_loc.idx];
        const auto elem_sz = get_pointee_byte_size(elem_ty);

        std::optional<uint64_t> new_off;
        if (base_loc.byte_offset && idx_val && elem_sz) {
            new_off = add_scaled_offset(*base_loc.byte_offset, sign, *idx_val, *elem_sz);
        }

        uint32_t new_node = ObjectModel::kInvalidNode;
        if (idx_val && base_loc.has_subobject() && base_loc.node < model.nodes.size()) {
            const __int128 signed_delta =
                static_cast<__int128>(sign) * static_cast<__int128>(*idx_val);
            if (signed_delta >= std::numeric_limits<int64_t>::min() &&
                signed_delta <= std::numeric_limits<int64_t>::max()) {
                const int64_t delta = static_cast<int64_t>(signed_delta);
                const ObjectModel::Node& nd = model.nodes[base_loc.node];
                if (base_loc.is_decayed_array_ptr) {
                    new_node = model.find_array_element_child(base_loc.node, delta);
                } else if (delta == 0) {
                    new_node = base_loc.node;
                } else if (nd.parent != ObjectModel::kInvalidNode) {
                    const ObjectModel::Node& pnd = model.nodes[nd.parent];
                    if (pnd.kind == ObjectModel::NodeKind::Product && pnd.is_array) {
                        const __int128 target_idx =
                            static_cast<__int128>(nd.array_index) + static_cast<__int128>(delta);
                        if (target_idx >= 0 &&
                            target_idx < static_cast<__int128>(pnd.children.size())) {
                            new_node = pnd.children[static_cast<size_t>(target_idx)];
                        }
                    }
                }
            }
        }

        if (new_node == ObjectModel::kInvalidNode && !new_off) return std::nullopt;
        return AliasTarget{base_loc.idx, new_node, new_off, /*is_decayed_array_ptr=*/false};
    }

    std::optional<AliasTarget> step_std_array_element(const AliasTarget& arr_loc,
                                                      std::optional<int64_t> idx_val) const {
        if (arr_loc.idx >= out_param_models.size() || !arr_loc.has_subobject()) {
            return std::nullopt;
        }
        const ObjectModel& model = out_param_models[arr_loc.idx];
        if (arr_loc.node >= model.nodes.size()) return std::nullopt;
        const ObjectModel::Node& nd = model.nodes[arr_loc.node];
        if (!nd.is_std_array) return std::nullopt;

        std::optional<uint64_t> new_off;
        if (arr_loc.byte_offset && idx_val && nd.elem_byte_size > 0) {
            new_off = add_scaled_offset(*arr_loc.byte_offset, /*sign=*/1, *idx_val,
                                        nd.elem_byte_size);
        }
        uint32_t new_node = ObjectModel::kInvalidNode;
        if (idx_val) {
            new_node = model.find_array_element_child(arr_loc.node, *idx_val);
        }
        if (new_node == ObjectModel::kInvalidNode && !new_off) return std::nullopt;
        return AliasTarget{arr_loc.idx, new_node, new_off, /*is_decayed_array_ptr=*/false};
    }

    std::optional<AliasTarget> resolve_out_param_lvalue(const CfgState& state,
                                                        const Expr* expr,
                                                        unsigned depth = 0) const {
        if (!expr || depth > 16) return std::nullopt;
        const Expr* cur = strip_parens_and_cleanups(expr);
        if (!cur) return std::nullopt;

        if (const auto* cast = dyn_cast<CastExpr>(cur)) {
            const CastKind ck = cast->getCastKind();
            const Expr* sub = cast->getSubExpr();
            if (ck == CK_NoOp || ck == CK_ArrayToPointerDecay) {
                return resolve_out_param_lvalue(state, sub, depth + 1);
            }
            if (ck == CK_BitCast || ck == CK_LValueBitCast || ck == CK_AddressSpaceConversion) {
                auto loc = resolve_out_param_lvalue(state, sub, depth + 1);
                if (!loc) return std::nullopt;
                loc->node = ObjectModel::kInvalidNode;
                loc->is_decayed_array_ptr = false;
                if (!loc->byte_offset) return std::nullopt;
                return loc;
            }
            if (ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase) {
                auto loc = resolve_out_param_lvalue(state, sub, depth + 1);
                if (!loc) return std::nullopt;
                if (loc->byte_offset) {
                    if (const auto base_off = get_derived_to_base_offset(cast)) {
                        if (*base_off <=
                            std::numeric_limits<uint64_t>::max() - *loc->byte_offset) {
                            loc->byte_offset = *loc->byte_offset + *base_off;
                        } else {
                            loc->byte_offset = std::nullopt;
                        }
                    } else {
                        loc->byte_offset = std::nullopt;
                    }
                }
                if (loc->has_subobject()) {
                    loc->node = out_param_models[loc->idx].step_derived_to_base(loc->node, cast);
                }
                loc->is_decayed_array_ptr = false;
                if (!loc->has_subobject() && !loc->byte_offset) return std::nullopt;
                return loc;
            }
            return std::nullopt;
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
            if (const auto* v = dyn_cast<VarDecl>(dre->getDecl())) {
                if (v->getType()->isReferenceType()) {
                    const auto it = state.aliases.find(v->getCanonicalDecl());
                    if (it != state.aliases.end()) return it->second;
                }
            }
            return std::nullopt;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(cur); uo && uo->getOpcode() == UO_Deref) {
            auto loc = resolve_out_param_ptr(state, uo->getSubExpr(), depth + 1);
            if (!loc) return std::nullopt;
            if (loc->is_decayed_array_ptr) {
                return step_pointer_offset(*loc, /*sign=*/1, int64_t{0}, cur->getType());
            }
            return loc;
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(cur)) {
            const Expr* stripped_base = strip_lvalue_wrappers(ase->getBase());
            const bool base_is_ptr =
                stripped_base && stripped_base->getType().getCanonicalType()->isPointerType();
            auto base_loc = base_is_ptr
                                ? resolve_out_param_ptr(state, ase->getBase(), depth + 1)
                                : resolve_out_param_lvalue(state, ase->getBase(), depth + 1);
            if (!base_loc) return std::nullopt;
            if (!base_is_ptr && base_loc->has_subobject() &&
                out_param_models[base_loc->idx].nodes[base_loc->node].is_array) {
                base_loc->is_decayed_array_ptr = true;
            }
            const auto idx_val = eval_const_int64(ase->getIdx());
            return step_pointer_offset(*base_loc, /*sign=*/1, idx_val, ase->getType());
        }
        if (const auto* me = dyn_cast<MemberExpr>(cur)) {
            const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
            if (!fd) return std::nullopt;
            if (fd->getType()->isReferenceType()) return std::nullopt;

            auto base_loc = me->isArrow()
                                ? resolve_out_param_ptr(state, me->getBase(), depth + 1)
                                : resolve_out_param_lvalue(state, me->getBase(), depth + 1);
            if (!base_loc) return std::nullopt;
            if (me->isArrow() && base_loc->is_decayed_array_ptr) {
                const QualType pty = me->getBase()->getType().getCanonicalType();
                const QualType elem_ty = pty->isPointerType() ? pty->getPointeeType() : QualType();
                base_loc = step_pointer_offset(*base_loc, /*sign=*/1, int64_t{0}, elem_ty);
                if (!base_loc) return std::nullopt;
            }

            std::optional<uint64_t> new_off;
            if (base_loc->byte_offset && !fd->isBitField()) {
                const RecordDecl* rd = fd->getParent();
                if (rd && !rd->isDependentType() && !rd->isInvalidDecl() &&
                    rd->isCompleteDefinition()) {
                    const ASTRecordLayout& layout = context.getASTRecordLayout(rd);
                    const uint64_t bit_off = layout.getFieldOffset(fd->getFieldIndex());
                    if (bit_off % 8 == 0) {
                        const uint64_t byte_off = bit_off / 8;
                        if (byte_off <=
                            std::numeric_limits<uint64_t>::max() - *base_loc->byte_offset) {
                            new_off = *base_loc->byte_offset + byte_off;
                        }
                    }
                }
            }
            uint32_t new_node = ObjectModel::kInvalidNode;
            if (base_loc->has_subobject()) {
                new_node = out_param_models[base_loc->idx].find_field_child(
                    base_loc->node, fd->getCanonicalDecl());
            }
            if (new_node == ObjectModel::kInvalidNode && !new_off) return std::nullopt;
            return AliasTarget{base_loc->idx, new_node, new_off, /*is_decayed_array_ptr=*/false};
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(cur)) {
            if (op->getOperator() == OO_Subscript && op->getNumArgs() == 2 &&
                classify_std_array_accessor(op->getDirectCallee()) ==
                    StdArrayAccessorKind::Subscript) {
                auto base_loc = resolve_out_param_lvalue(state, op->getArg(0), depth + 1);
                if (!base_loc) return std::nullopt;
                return step_std_array_element(*base_loc, eval_const_int64(op->getArg(1)));
            }
            return std::nullopt;
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(cur)) {
            const StdArrayAccessorKind ak = classify_std_array_accessor(mcall->getMethodDecl());
            if (ak == StdArrayAccessorKind::At || ak == StdArrayAccessorKind::Front ||
                ak == StdArrayAccessorKind::Back) {
                const Expr* obj = mcall->getImplicitObjectArgument();
                if (!obj) return std::nullopt;
                const bool obj_is_ptr = obj->getType()->isPointerType();
                auto base_loc = obj_is_ptr ? resolve_out_param_ptr(state, obj, depth + 1)
                                           : resolve_out_param_lvalue(state, obj, depth + 1);
                if (!base_loc) return std::nullopt;
                if (obj_is_ptr && base_loc->is_decayed_array_ptr) {
                    base_loc = step_pointer_offset(*base_loc, /*sign=*/1, int64_t{0},
                                                   obj->getType()->getPointeeType());
                    if (!base_loc) return std::nullopt;
                }
                if (!base_loc->has_subobject()) return std::nullopt;
                const ObjectModel::Node& nd = out_param_models[base_loc->idx].nodes[base_loc->node];
                if (!nd.is_std_array) return std::nullopt;
                if (ak == StdArrayAccessorKind::At) {
                    if (mcall->getNumArgs() != 1) return std::nullopt;
                    return step_std_array_element(*base_loc, eval_const_int64(mcall->getArg(0)));
                }
                if (ak == StdArrayAccessorKind::Front) {
                    return step_std_array_element(*base_loc, int64_t{0});
                }
                if (nd.array_len == 0) return std::nullopt;
                return step_std_array_element(*base_loc, static_cast<int64_t>(nd.array_len - 1));
            }
            return std::nullopt;
        }
        if (const auto* call = dyn_cast<CallExpr>(cur)) {
            uint64_t get_idx = 0;
            bool is_arr = false;
            if (call->getNumArgs() == 1 &&
                is_std_get_on_pair_or_array(call->getDirectCallee(), call->getArg(0), get_idx,
                                            is_arr)) {
                auto base_loc = resolve_out_param_lvalue(state, call->getArg(0), depth + 1);
                if (!base_loc || !base_loc->has_subobject()) return std::nullopt;
                if (is_arr) {
                    if (get_idx > static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
                        return std::nullopt;
                    }
                    return step_std_array_element(*base_loc, static_cast<int64_t>(get_idx));
                }
                const llvm::StringRef fname = (get_idx == 0) ? "first" : "second";
                if (get_idx > 1) return std::nullopt;
                const ObjectModel& model = out_param_models[base_loc->idx];
                const uint32_t child = model.find_field_child_by_name(base_loc->node, fname);
                if (child == ObjectModel::kInvalidNode) return std::nullopt;
                std::optional<uint64_t> child_off;
                if (const auto bo = model.nodes[child].bit_offset; bo && *bo % 8 == 0) {
                    child_off = *bo / 8;
                }
                return AliasTarget{base_loc->idx, child, child_off,
                                   /*is_decayed_array_ptr=*/false};
            }
            return std::nullopt;
        }
        return std::nullopt;
    }

    std::optional<AliasTarget> resolve_out_param_ptr(const CfgState& state,
                                                     const Expr* expr,
                                                     unsigned depth = 0) const {
        if (!expr || depth > 16) return std::nullopt;
        const Expr* cur = strip_parens_and_cleanups(expr);
        if (!cur) return std::nullopt;

        if (const auto* cast = dyn_cast<CastExpr>(cur)) {
            const CastKind ck = cast->getCastKind();
            const Expr* sub = cast->getSubExpr();
            if (ck == CK_ArrayToPointerDecay) {
                auto loc = resolve_out_param_lvalue(state, sub, depth + 1);
                if (!loc) return std::nullopt;
                if (loc->has_subobject() &&
                    out_param_models[loc->idx].nodes[loc->node].is_array) {
                    loc->is_decayed_array_ptr = true;
                }
                return loc;
            }
            auto loc = resolve_out_param_ptr(state, sub, depth + 1);
            if (!loc) return std::nullopt;
            if (ck == CK_NoOp || ck == CK_LValueToRValue || ck == CK_AddressSpaceConversion) {
                return loc;
            }
            if (ck == CK_BitCast) {
                const QualType dst_ty = cast->getType().getCanonicalType();
                const QualType src_ty = sub ? sub->getType().getCanonicalType() : QualType();
                const bool dst_is_void_ptr =
                    dst_ty->isPointerType() && dst_ty->getPointeeType()->isVoidType();
                const bool src_is_void_ptr =
                    src_ty->isPointerType() && src_ty->getPointeeType()->isVoidType();
                const bool same_pointee =
                    dst_ty->isPointerType() && src_ty->isPointerType() &&
                    dst_ty->getPointeeType().getUnqualifiedType() ==
                        src_ty->getPointeeType().getUnqualifiedType();
                if (!dst_is_void_ptr && !same_pointee &&
                    !(src_is_void_ptr && out_param_models[loc->idx].is_void_pointee)) {
                    loc->node = ObjectModel::kInvalidNode;
                    loc->is_decayed_array_ptr = false;
                }
                if (!loc->has_subobject() && !loc->byte_offset) return std::nullopt;
                return loc;
            }
            if (ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase) {
                if (loc->byte_offset) {
                    if (const auto base_off = get_derived_to_base_offset(cast)) {
                        if (*base_off <=
                            std::numeric_limits<uint64_t>::max() - *loc->byte_offset) {
                            loc->byte_offset = *loc->byte_offset + *base_off;
                        } else {
                            loc->byte_offset = std::nullopt;
                        }
                    } else {
                        loc->byte_offset = std::nullopt;
                    }
                }
                if (loc->has_subobject()) {
                    if (loc->is_decayed_array_ptr) {
                        loc->node = out_param_models[loc->idx].find_array_element_child(
                            loc->node, 0);
                        loc->is_decayed_array_ptr = false;
                    }
                    if (loc->has_subobject()) {
                        loc->node = out_param_models[loc->idx].step_derived_to_base(loc->node,
                                                                                    cast);
                    }
                }
                if (!loc->has_subobject() && !loc->byte_offset) return std::nullopt;
                return loc;
            }
            return std::nullopt;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(cur)) {
            const BinaryOperatorKind op = bo->getOpcode();
            if ((op == BO_Add || op == BO_Sub) && cur->getType()->isPointerType()) {
                const Expr* lhs = bo->getLHS();
                const Expr* rhs = bo->getRHS();
                const Expr* ptr_expr = nullptr;
                const Expr* idx_expr = nullptr;
                int64_t sign = 1;
                if (lhs && lhs->getType()->isPointerType()) {
                    ptr_expr = lhs;
                    idx_expr = rhs;
                    sign = (op == BO_Sub) ? -1 : 1;
                } else if (op == BO_Add && rhs && rhs->getType()->isPointerType()) {
                    ptr_expr = rhs;
                    idx_expr = lhs;
                    sign = 1;
                }
                if (ptr_expr && idx_expr) {
                    if (const auto base_loc = resolve_out_param_ptr(state, ptr_expr, depth + 1)) {
                        const QualType pty = ptr_expr->getType().getCanonicalType();
                        const auto idx_val = eval_const_int64(idx_expr);
                        return step_pointer_offset(*base_loc, sign, idx_val,
                                                   pty->getPointeeType());
                    }
                }
            }
            return std::nullopt;
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(cur)) {
            const StdArrayAccessorKind ak = classify_std_array_accessor(mcall->getMethodDecl());
            const bool is_begin_ptr =
                ak == StdArrayAccessorKind::BeginEnd && mcall->getMethodDecl() &&
                mcall->getMethodDecl()->getIdentifier() &&
                mcall->getMethodDecl()->getName() == "begin" &&
                mcall->getType().getCanonicalType()->isPointerType();
            if (ak == StdArrayAccessorKind::Data || is_begin_ptr) {
                const Expr* obj = mcall->getImplicitObjectArgument();
                if (!obj) return std::nullopt;
                const bool obj_is_ptr = obj->getType()->isPointerType();
                auto base_loc = obj_is_ptr ? resolve_out_param_ptr(state, obj, depth + 1)
                                           : resolve_out_param_lvalue(state, obj, depth + 1);
                if (!base_loc) return std::nullopt;
                if (obj_is_ptr && base_loc->is_decayed_array_ptr) {
                    base_loc = step_pointer_offset(*base_loc, /*sign=*/1, int64_t{0},
                                                   obj->getType()->getPointeeType());
                    if (!base_loc) return std::nullopt;
                }
                if (base_loc->has_subobject() &&
                    out_param_models[base_loc->idx].nodes[base_loc->node].is_std_array) {
                    base_loc->is_decayed_array_ptr = true;
                    return base_loc;
                }
            }
            return std::nullopt;
        }
        if (const auto* call = dyn_cast<CallExpr>(cur)) {
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->isInStdNamespace() && callee->getIdentifier() &&
                    callee->getName() == "addressof" && call->getNumArgs() == 1) {
                    return resolve_out_param_lvalue(state, call->getArg(0), depth + 1);
                }
            }
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(cur)) {
            if (uo->getOpcode() == UO_AddrOf) {
                return resolve_out_param_lvalue(state, uo->getSubExpr(), depth + 1);
            }
            if (uo->isPostfix()) {
                const auto it = state.postfix_expr_aliases.find(uo);
                if (it != state.postfix_expr_aliases.end()) return it->second;
            }
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
            if (const auto* v = dyn_cast<VarDecl>(dre->getDecl())) {
                const QualType vt = v->getType();
                if (vt->isPointerType() ||
                    (vt->isReferenceType() && vt.getNonReferenceType()->isArrayType())) {
                    const auto it = state.aliases.find(v->getCanonicalDecl());
                    if (it != state.aliases.end()) {
                        AliasTarget res = it->second;
                        if (vt->isReferenceType() && vt.getNonReferenceType()->isArrayType() &&
                            res.has_subobject() &&
                            out_param_models[res.idx].nodes[res.node].is_array) {
                            res.is_decayed_array_ptr = true;
                        }
                        return res;
                    }
                }
            }
        }
        return std::nullopt;
    }

    static void mark_out_param_init(CfgState& state, unsigned idx) {
        if (idx >= state.out_params.size()) return;
        state.out_params[idx] = OutInitState::Init;
        if (idx < state.byte_coverage.size()) {
            state.byte_coverage[idx].clear();
        }
        if (idx < state.node_init.size()) {
            state.node_init[idx].reset();
        }
    }

    void mark_node_init(CfgState& state, unsigned idx, uint32_t node) const {
        if (idx >= state.out_params.size() || idx >= out_param_models.size()) return;
        if (state.out_params[idx] == OutInitState::Init) return;
        const ObjectModel& model = out_param_models[idx];
        if (node == ObjectModel::kInvalidNode || node >= model.nodes.size()) return;

        auto& cov = state.node_init[idx];
        if (cov.size() != model.nodes.size()) {
            cov.resize(model.nodes.size(), false);
        }

        const std::optional<uint64_t> obj_sz = out_param_byte_sizes[idx];
        auto mark_subtree = [&](uint32_t root_sub) {
            for (uint32_t u = root_sub; u < model.nodes[root_sub].subtree_end; ++u) {
                if (cov.test(u)) continue;
                cov.set(u);
                const ObjectModel::Node& nd = model.nodes[u];
                if (nd.kind == ObjectModel::NodeKind::Leaf && obj_sz && *obj_sz > 0 &&
                    nd.bit_offset && nd.bit_size > 0 && (*nd.bit_offset % 8 == 0) &&
                    (nd.bit_size % 8 == 0)) {
                    const uint64_t lo = *nd.bit_offset / 8;
                    const uint64_t len = nd.bit_size / 8;
                    if (lo < *obj_sz) {
                        const uint64_t hi = (len >= *obj_sz - lo) ? *obj_sz : (lo + len);
                        state.byte_coverage[idx].add_range(lo, hi, *obj_sz);
                    }
                }
            }
        };

        mark_subtree(node);

        // Writing an entire non-complete base class subobject whose class has virtual bases
        // also initializes its virtual base subobject(s) in the enclosing complete object.
        const ObjectModel::Node& target_nd = model.nodes[node];
        if (!target_nd.is_complete_obj && target_nd.record_decl) {
            if (const auto* cxx = dyn_cast<CXXRecordDecl>(target_nd.record_decl);
                cxx && cxx->getNumVBases() > 0) {
                uint32_t comp = target_nd.parent;
                while (comp != ObjectModel::kInvalidNode && !model.nodes[comp].is_complete_obj) {
                    comp = model.nodes[comp].parent;
                }
                if (comp != ObjectModel::kInvalidNode) {
                    for (const CXXBaseSpecifier& vb : cxx->vbases()) {
                        if (const CXXRecordDecl* vrd = vb.getType()->getAsCXXRecordDecl()) {
                            const uint32_t vnode = model.find_base_child(
                                comp, vrd->getCanonicalDecl(), /*is_virtual=*/true);
                            if (vnode != ObjectModel::kInvalidNode) {
                                mark_subtree(vnode);
                            }
                        }
                    }
                }
            }
        }

        propagate_node_init_upward(model, cov);
        if (cov.test(0)) {
            mark_out_param_init(state, idx);
        }
    }

    void apply_byte_coverage_to_nodes(CfgState& state, unsigned idx, uint32_t target_node) const {
        if (idx >= state.out_params.size() || idx >= out_param_models.size()) return;
        if (state.out_params[idx] == OutInitState::Init) return;
        const ObjectModel& model = out_param_models[idx];
        const ByteCoverage& bc = state.byte_coverage[idx];

        if (const auto obj_sz = out_param_byte_sizes[idx]; obj_sz && bc.is_full(*obj_sz)) {
            mark_out_param_init(state, idx);
            return;
        }

        auto& cov = state.node_init[idx];
        if (cov.size() != model.nodes.size()) {
            cov.resize(model.nodes.size(), false);
        }

        auto covers_bits = [&](uint64_t bit_off, uint64_t bit_size) -> bool {
            if (bit_size == 0) return false;
            if (bit_size > std::numeric_limits<uint64_t>::max() - bit_off) return false;
            const uint64_t end_bit = bit_off + bit_size;
            const uint64_t byte_lo = bit_off / 8;
            const uint64_t byte_hi = (end_bit + 7) / 8;
            return bc.covers_range(byte_lo, byte_hi);
        };

        bool any_new = false;
        for (uint32_t u = 0; u < model.nodes.size(); ++u) {
            if (cov.test(u)) continue;
            const ObjectModel::Node& nd = model.nodes[u];
            if (!nd.bit_offset || nd.bit_size == 0) continue;
            if (nd.kind == ObjectModel::NodeKind::Leaf) {
                bool allowed = (nd.nearest_union == ObjectModel::kInvalidNode);
                if (!allowed && target_node != ObjectModel::kInvalidNode) {
                    allowed = model.is_strict_descendant(nd.nearest_union, target_node) &&
                              (model.is_descendant(target_node, u) ||
                               model.is_descendant(u, target_node));
                }
                if (allowed && covers_bits(*nd.bit_offset, nd.bit_size)) {
                    cov.set(u);
                    any_new = true;
                }
            } else if (nd.kind == ObjectModel::NodeKind::Union) {
                bool allowed = (nd.nearest_union == ObjectModel::kInvalidNode);
                if (!allowed && target_node != ObjectModel::kInvalidNode) {
                    allowed = model.is_strict_descendant(nd.nearest_union, target_node) &&
                              (model.is_descendant(target_node, u) ||
                               model.is_descendant(u, target_node));
                }
                if (allowed && covers_bits(*nd.bit_offset, nd.bit_size)) {
                    cov.set(u);
                    any_new = true;
                }
            }
        }
        if (any_new) {
            propagate_node_init_upward(model, cov);
            if (cov.test(0)) {
                mark_out_param_init(state, idx);
            }
        }
    }

    void mark_lvalue_written(CfgState& state, const Expr* lhs) const {
        const auto loc = resolve_out_param_lvalue(state, lhs);
        if (!loc) return;
        if (loc->has_subobject()) {
            mark_node_init(state, loc->idx, loc->node);
            return;
        }
        // Fallback for unexpanded array elements / overflowed giant structs / raw byte stores:
        // record exact byte coverage without falsely promoting the whole enclosing object.
        if (loc->byte_offset && lhs) {
            const unsigned idx = loc->idx;
            if (idx >= state.out_params.size() || state.out_params[idx] == OutInitState::Init) {
                return;
            }
            const auto obj_sz = out_param_byte_sizes[idx];
            const auto lhs_sz = get_pointee_byte_size(lhs->getType());
            if (obj_sz && *obj_sz > 0 && lhs_sz && *lhs_sz > 0 && *loc->byte_offset < *obj_sz) {
                const uint64_t lo = *loc->byte_offset;
                const uint64_t hi =
                    (*lhs_sz >= *obj_sz - lo) ? *obj_sz : (lo + *lhs_sz);
                if (state.byte_coverage[idx].add_range(lo, hi, *obj_sz)) {
                    mark_out_param_init(state, idx);
                } else {
                    apply_byte_coverage_to_nodes(state, idx, ObjectModel::kInvalidNode);
                }
            }
        }
    }

    void mark_ptr_written(CfgState& state, const Expr* ptr) const {
        const auto loc = resolve_out_param_ptr(state, ptr);
        if (loc && loc->has_subobject()) {
            mark_node_init(state, loc->idx, loc->node);
        }
    }

    void mark_memop_written(CfgState& state,
                            const Expr* dst_arg,
                            std::optional<uint64_t> const_bytes,
                            std::optional<uint64_t> max_bytes_bound = std::nullopt) const {
        if (!dst_arg) return;
        const auto loc = resolve_out_param_ptr(state, dst_arg);
        if (!loc || !loc->byte_offset) return;
        const unsigned idx = loc->idx;
        const uint64_t offset = *loc->byte_offset;
        if (idx >= state.out_params.size()) return;
        if (state.out_params[idx] == OutInitState::Init) return;

        if ((const_bytes && *const_bytes == 0) ||
            (max_bytes_bound && *max_bytes_bound == 0)) {
            return;
        }

        const std::optional<uint64_t> obj_size = out_param_byte_sizes[idx];
        if (!obj_size) {
            // Unknown pointee extent (e.g., void* or incomplete type): preserve
            // positive/dynamic length semantics at offset 0 only.
            if (offset == 0) {
                mark_out_param_init(state, idx);
            }
            return;
        }

        const uint64_t limit = *obj_size;
        if (limit == 0) {
            if (offset == 0) {
                mark_out_param_init(state, idx);
            }
            return;
        }
        if (offset >= limit) return;

        if (!const_bytes) {
            // Runtime/non-constant length: when targeting a strict subobject (e.g.,
            // `std::memset(out->buf, 0, n)` or `std::memset(&out->a, 0, n)`), credit only
            // that subobject rather than the whole enclosing out-parameter.
            if (loc->has_subobject() && loc->node != 0) {
                const ObjectModel::Node& nd = out_param_models[idx].nodes[loc->node];
                const uint64_t sub_bytes = (nd.bit_size + 7) / 8;
                if (!max_bytes_bound || *max_bytes_bound >= sub_bytes) {
                    mark_node_init(state, idx, loc->node);
                }
                return;
            }
            // Writing to the whole object from offset 0 without a known smaller upper bound.
            if (offset == 0 && (!max_bytes_bound || *max_bytes_bound >= limit)) {
                mark_out_param_init(state, idx);
            }
            return;
        }

        const uint64_t write_len = *const_bytes;
        const uint64_t hi = (write_len >= limit - offset) ? limit : (offset + write_len);
        if (state.byte_coverage[idx].add_range(offset, hi, limit)) {
            mark_out_param_init(state, idx);
            return;
        }
        apply_byte_coverage_to_nodes(state, idx, loc->node);
    }

    void invalidate_ptr_alias(CfgState& state,
                              const Expr* expr,
                              bool mark_escaped,
                              unsigned depth = 0) const {
        if (!expr || depth > 16) return;
        const Expr* stripped = strip_lvalue_wrappers(expr);
        if (!stripped) return;
        if (const auto* dre = dyn_cast<DeclRefExpr>(stripped)) {
            if (const auto* var = dyn_cast<VarDecl>(dre->getDecl())) {
                const QualType vt = var->getType().getCanonicalType();
                if (vt->isPointerType() && !vt.isConstQualified()) {
                    const VarDecl* cv = var->getCanonicalDecl();
                    state.aliases.erase(cv);
                    if (mark_escaped) {
                        state.escaped_ptr_vars.insert(cv);
                    }
                }
            }
            return;
        }
        if (const auto* bop = dyn_cast<BinaryOperator>(stripped)) {
            if (bop->getOpcode() == BO_Comma) {
                invalidate_ptr_alias(state, bop->getRHS(), mark_escaped, depth + 1);
            } else if (bop->isAssignmentOp()) {
                invalidate_ptr_alias(state, bop->getLHS(), mark_escaped, depth + 1);
            }
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(stripped)) {
            invalidate_ptr_alias(state, cond->getTrueExpr(), mark_escaped, depth + 1);
            invalidate_ptr_alias(state, cond->getFalseExpr(), mark_escaped, depth + 1);
            return;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(stripped);
            uo && (uo->getOpcode() == UO_PreInc || uo->getOpcode() == UO_PreDec)) {
            invalidate_ptr_alias(state, uo->getSubExpr(), mark_escaped, depth + 1);
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(stripped)) {
            if (const FunctionDecl* callee = call->getDirectCallee();
                callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                call->getNumArgs() == 1 &&
                (callee->getName() == "move" || callee->getName() == "forward")) {
                invalidate_ptr_alias(state, call->getArg(0), mark_escaped, depth + 1);
            }
        }
    }

    void erase_ptr_alias(CfgState& state, const Expr* expr) const {
        invalidate_ptr_alias(state, expr, /*mark_escaped=*/false);
    }

    void escape_ptr_alias(CfgState& state, const Expr* expr) const {
        invalidate_ptr_alias(state, expr, /*mark_escaped=*/true);
    }

    void invalidate_bool_guard(CfgState& state,
                               const Expr* expr,
                               bool mark_escaped,
                               unsigned depth = 0) const {
        if (!expr || depth > 16) return;
        const Expr* stripped = strip_lvalue_wrappers(expr);
        if (!stripped) return;
        if (const auto* dre = dyn_cast<DeclRefExpr>(stripped)) {
            if (const auto* var = dyn_cast<VarDecl>(dre->getDecl())) {
                const QualType vt = var->getType().getCanonicalType();
                if (vt->isBooleanType() && !vt.isConstQualified()) {
                    const VarDecl* cv = var->getCanonicalDecl();
                    state.bool_guards.erase(cv);
                    if (mark_escaped) {
                        state.escaped_bool_vars.insert(cv);
                    }
                }
            }
            return;
        }
        if (const auto* bop = dyn_cast<BinaryOperator>(stripped)) {
            if (bop->getOpcode() == BO_Comma) {
                invalidate_bool_guard(state, bop->getRHS(), mark_escaped, depth + 1);
            } else if (bop->isAssignmentOp()) {
                invalidate_bool_guard(state, bop->getLHS(), mark_escaped, depth + 1);
            }
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(stripped)) {
            invalidate_bool_guard(state, cond->getTrueExpr(), mark_escaped, depth + 1);
            invalidate_bool_guard(state, cond->getFalseExpr(), mark_escaped, depth + 1);
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(stripped)) {
            if (const FunctionDecl* callee = call->getDirectCallee();
                callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                call->getNumArgs() == 1 &&
                (callee->getName() == "move" || callee->getName() == "forward")) {
                invalidate_bool_guard(state, call->getArg(0), mark_escaped, depth + 1);
            }
        }
    }

    void erase_bool_guard(CfgState& state, const Expr* expr) const {
        invalidate_bool_guard(state, expr, /*mark_escaped=*/false);
    }

    void escape_bool_var(CfgState& state, const Expr* expr) const {
        invalidate_bool_guard(state, expr, /*mark_escaped=*/true);
    }

    static const Expr* strip_bool_wrappers(const Expr* e) {
        while (e) {
            e = strip_transparent(e);
            if (!e) return nullptr;
            if (const auto* cast = dyn_cast<CastExpr>(e)) {
                const CastKind ck = cast->getCastKind();
                const Expr* sub = cast->getSubExpr();
                if (ck == CK_LValueToRValue || ck == CK_NoOp) {
                    e = sub;
                    continue;
                }
                if ((ck == CK_IntegralCast || ck == CK_IntegralToBoolean) && sub &&
                    sub->getType()->isBooleanType()) {
                    e = sub;
                    continue;
                }
            }
            break;
        }
        return e;
    }

    bool is_trackable_bool_guard_var(const VarDecl* var) const {
        if (!var) return false;
        if (!var->hasLocalStorage()) return false;
        if (var->getTSCSpec() != TSCS_unspecified) return false;
        if (var->isInitCapture()) return false;
        const auto* owner_fn = dyn_cast_or_null<FunctionDecl>(var->getDeclContext());
        if (!owner_fn || owner_fn->getCanonicalDecl() != fn->getCanonicalDecl()) {
            return false;
        }
        const QualType vt = var->getType().getCanonicalType();
        if (!vt->isBooleanType() || vt.isVolatileQualified()) return false;
        return true;
    }

    CondOutFact eval_cond_out_fact(const Expr* expr,
                                   const CfgState& state,
                                   const llvm::DenseSet<const Stmt*>* cfg_stmts = nullptr,
                                   bool at_cfg_terminator = false,
                                   unsigned depth = 0) const {
        const unsigned n = total_nodes;
        if (!expr || depth > 24) return CondOutFact::top(n);

        const Expr* cur = strip_bool_wrappers(expr);
        if (!cur) return CondOutFact::top(n);

        if (const auto it = state.expr_guards.find(cur); it != state.expr_guards.end()) {
            return it->second;
        }

        if (const auto known = eval_known_bool_condition(cur)) {
            return *known ? CondOutFact::always_true(n) : CondOutFact::always_false(n);
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
            if (const auto* var = dyn_cast<VarDecl>(dre->getDecl())) {
                if (is_trackable_bool_guard_var(var)) {
                    const auto it = state.bool_guards.find(var->getCanonicalDecl());
                    if (it != state.bool_guards.end()) {
                        return it->second;
                    }
                }
            }
            return CondOutFact::top(n);
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(cur)) {
            if (uo->getOpcode() == UO_LNot) {
                return eval_cond_out_fact(uo->getSubExpr(), state, cfg_stmts, at_cfg_terminator,
                                          depth + 1)
                    .negated();
            }
            return CondOutFact::top(n);
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(cur)) {
            const BinaryOperatorKind op = bo->getOpcode();
            if (op == BO_LAnd || op == BO_LOr) {
                if (at_cfg_terminator && cfg_stmts && !cfg_stmts->count(bo)) {
                    // Clang splits short-circuiting `&&`/`||` without materializing `bo` as a
                    // CFGStmt: reaching a terminator referencing `bo` means LHS already took its
                    // non-short-circuit edge and RHS just ran.
                    return eval_cond_out_fact(bo->getRHS(), state, cfg_stmts, at_cfg_terminator,
                                              depth + 1);
                }
                return CondOutFact::top(n);
            }
            if (op == BO_Comma) {
                return eval_cond_out_fact(bo->getRHS(), state, cfg_stmts, at_cfg_terminator,
                                          depth + 1);
            }
            if (op == BO_Assign) {
                if (bo->getLHS() && bo->getLHS()->getType().isVolatileQualified()) {
                    return CondOutFact::top(n);
                }
                return eval_cond_out_fact(bo->getRHS(), state, cfg_stmts, at_cfg_terminator,
                                          depth + 1);
            }
            if (op == BO_EQ || op == BO_NE) {
                const Expr* lhs = strip_bool_wrappers(bo->getLHS());
                const Expr* rhs = strip_bool_wrappers(bo->getRHS());
                auto combine_cmp = [&](const Expr* other, bool lit) -> CondOutFact {
                    if (!other || !other->getType()->isBooleanType()) {
                        return CondOutFact::top(n);
                    }
                    CondOutFact f =
                        eval_cond_out_fact(other, state, cfg_stmts, at_cfg_terminator, depth + 1);
                    const bool same_polarity = (op == BO_EQ) ? lit : !lit;
                    return same_polarity ? f : f.negated();
                };
                if (const auto rlit = eval_known_bool_condition(rhs)) {
                    return combine_cmp(lhs, *rlit);
                }
                if (const auto llit = eval_known_bool_condition(lhs)) {
                    return combine_cmp(rhs, *llit);
                }
                return CondOutFact::top(n);
            }
        }

        return CondOutFact::top(n);
    }

    void apply_flat_node_mask(CfgState& state, const llvm::BitVector& flat) const {
        for (unsigned i = 0; i < out_params.size(); ++i) {
            if (state.out_params[i] == OutInitState::Init) continue;
            const unsigned base = out_param_node_bases[i];
            const unsigned count = static_cast<unsigned>(out_param_models[i].nodes.size());
            for (unsigned u = 0; u < count; ++u) {
                if (flat.test(base + u) && !state.node_init[i].test(u)) {
                    mark_node_init(state, i, u);
                    if (state.out_params[i] == OutInitState::Init) break;
                }
            }
        }
    }

    bool refine_cond_branch(const Expr* cond,
                            bool branch_truth,
                            CfgState& state,
                            const llvm::DenseSet<const Stmt*>& cfg_stmts) const {
        const CondOutFact fact =
            eval_cond_out_fact(cond, state, &cfg_stmts, /*at_cfg_terminator=*/true);
        if (branch_truth) {
            if (!fact.can_be_true) return false;
            apply_flat_node_mask(state, fact.on_true);
        } else {
            if (!fact.can_be_false) return false;
            apply_flat_node_mask(state, fact.on_false);
        }
        return true;
    }

    void handle_call_args(const CallExpr* call_expr,
                          const FunctionDecl* callee,
                          const FunctionProtoType* proto,
                          llvm::ArrayRef<const Expr*> args,
                          CfgState& state) const {
        if (call_expr) {
            state.expr_guards.erase(call_expr);
        }

        if (callee && callee->isInStdNamespace() && callee->getIdentifier()) {
            const llvm::StringRef n = callee->getName();
            if (n == "addressof") {
                if (args.size() == 1) {
                    escape_ptr_alias(state, args[0]);
                    escape_bool_var(state, args[0]);
                }
                return;
            }
            if (n == "move" || n == "forward" || n == "destroy_at" || n == "destroy" ||
                n == "destroy_n") {
                return;
            }
            uint64_t get_idx = 0;
            bool is_arr = false;
            if (args.size() == 1 && is_std_get_on_pair_or_array(callee, args[0], get_idx, is_arr)) {
                return;
            }
        }

        if (classify_std_array_accessor(callee) != StdArrayAccessorKind::None) {
            return;
        }

        if (callee && callee->getIdentifier() && is_global_or_std_free_function(callee)) {
            const llvm::StringRef name = callee->getName();
            if (name == "memcmp" || name == "__builtin_memcmp" || name == "wmemcmp" ||
                name == "__builtin_wmemcmp") {
                return;
            }

            auto handle_scaled_memop = [&](const Expr* dst_arg, const Expr* count_arg,
                                           uint64_t unit_bytes,
                                           const Expr* destsz_arg = nullptr) {
                if (!dst_arg || !count_arg || unit_bytes == 0) return;
                const std::optional<uint64_t> c_count = eval_const_count(count_arg);
                std::optional<uint64_t> c_destsz;
                if (destsz_arg) {
                    c_destsz = eval_const_count(destsz_arg);
                }
                auto scale_bytes = [&](uint64_t cnt) -> uint64_t {
                    if (cnt == 0) return 0;
                    if (cnt > std::numeric_limits<uint64_t>::max() / unit_bytes) {
                        return std::numeric_limits<uint64_t>::max();
                    }
                    return cnt * unit_bytes;
                };
                std::optional<uint64_t> const_bytes;
                std::optional<uint64_t> max_bound;
                if (destsz_arg) {
                    if ((c_destsz && *c_destsz == 0) || (c_count && *c_count == 0)) {
                        const_bytes = 0;
                    } else if (c_destsz && c_count) {
                        if (*c_count > *c_destsz) {
                            // Annex K runtime constraint violation: do not credit initialization.
                            const_bytes = 0;
                        } else {
                            const_bytes = scale_bytes(*c_count);
                        }
                    } else if (c_count) {
                        const_bytes = scale_bytes(*c_count);
                    } else if (c_destsz) {
                        max_bound = scale_bytes(*c_destsz);
                    }
                } else if (c_count) {
                    const_bytes = scale_bytes(*c_count);
                }
                mark_memop_written(state, dst_arg, const_bytes, max_bound);
            };

            if (name == "bzero" || name == "explicit_bzero" || name == "__builtin_bzero") {
                if (args.size() >= 2) {
                    handle_scaled_memop(args[0], args[1], /*unit_bytes=*/1);
                }
                return;
            }
            if (name == "memset" || name == "__builtin_memset" ||
                name == "__builtin___memset_chk" || name == "memcpy" ||
                name == "__builtin_memcpy" || name == "__builtin___memcpy_chk" ||
                name == "memmove" || name == "__builtin_memmove" ||
                name == "__builtin___memmove_chk") {
                if (args.size() >= 3) {
                    handle_scaled_memop(args[0], args[2], /*unit_bytes=*/1);
                }
                return;
            }
            if (name == "memset_s" || name == "memcpy_s" || name == "memmove_s") {
                if (args.size() >= 4) {
                    handle_scaled_memop(args[0], args[3], /*unit_bytes=*/1, args[1]);
                }
                return;
            }
            if (name == "wmemset" || name == "__builtin_wmemset" || name == "wmemcpy" ||
                name == "__builtin_wmemcpy" || name == "wmemmove" ||
                name == "__builtin_wmemmove") {
                if (args.size() >= 3) {
                    const CharUnits wchar_sz = context.getTypeSizeInChars(context.WCharTy);
                    if (wchar_sz.isPositive()) {
                        handle_scaled_memop(args[0], args[2],
                                            static_cast<uint64_t>(wchar_sz.getQuantity()));
                    }
                }
                return;
            }
            if (name == "wmemcpy_s" || name == "wmemmove_s") {
                if (args.size() >= 4) {
                    const CharUnits wchar_sz = context.getTypeSizeInChars(context.WCharTy);
                    if (wchar_sz.isPositive()) {
                        handle_scaled_memop(args[0], args[3],
                                            static_cast<uint64_t>(wchar_sz.getQuantity()),
                                            args[1]);
                    }
                }
                return;
            }
            if (callee->isInStdNamespace() && args.size() == 3 &&
                (name == "fill_n" || name == "copy_n")) {
                const unsigned dst_idx = (name == "fill_n") ? 0 : 2;
                const Expr* dst_arg = args[dst_idx];
                if (dst_arg) {
                    const QualType dt = dst_arg->getType().getCanonicalType();
                    if (dt->isPointerType()) {
                        if (const auto elem_sz = get_pointee_byte_size(dt->getPointeeType())) {
                            handle_scaled_memop(dst_arg, args[1], *elem_sz);
                            return;
                        }
                    }
                }
            }
        }

        // For CXXOperatorCallExpr invoking an instance method (e.g. functor/lambda `operator()`),
        // args[0] is the implicit object argument and args[1..] correspond to callee params 0..N-1.
        unsigned arg_start = 0;
        if (call_expr && isa<CXXOperatorCallExpr>(call_expr)) {
            if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                md && md->isInstance() && !args.empty()) {
                arg_start = 1;
                if (!md->isConst() && args[0]) {
                    mark_lvalue_written(state, args[0]);
                }
            }
        }

        const bool callee_returns_bool = callee && callee->getReturnType()->isBooleanType();
        llvm::BitVector cond_on_true(total_nodes, false);

        auto get_param_type = [&](unsigned param_idx) -> QualType {
            if (callee && param_idx < callee->getNumParams()) {
                return callee->getParamDecl(param_idx)->getType();
            }
            if (proto && param_idx < proto->getNumParams()) {
                return proto->getParamType(param_idx);
            }
            return QualType();
        };

        for (unsigned i = arg_start; i < args.size(); ++i) {
            const Expr* arg = args[i];
            if (!arg) continue;
            const unsigned param_idx = i - arg_start;
            const bool is_cond_out_param =
                callee_returns_bool && has_out_param_annotation(callee, param_idx);
            const QualType pt = get_param_type(param_idx);
            if (!pt.isNull()) {
                const QualType can_pt = pt.getCanonicalType();
                if (can_pt->isLValueReferenceType() &&
                    !can_pt.getNonReferenceType().isConstQualified()) {
                    if (is_cond_out_param) {
                        if (const auto loc = resolve_out_param_lvalue(state, arg);
                            loc && loc->has_subobject()) {
                            set_subtree_in_flat_mask(cond_on_true, loc->idx, loc->node);
                        }
                    } else {
                        mark_lvalue_written(state, arg);
                    }
                    escape_ptr_alias(state, arg);
                    escape_bool_var(state, arg);
                } else if (can_pt->isRValueReferenceType() &&
                           !can_pt.getNonReferenceType().isConstQualified()) {
                    escape_ptr_alias(state, arg);
                    escape_bool_var(state, arg);
                } else if (can_pt->isPointerType() &&
                           !can_pt->getPointeeType().isConstQualified()) {
                    if (is_cond_out_param) {
                        if (const auto loc = resolve_out_param_ptr(state, arg);
                            loc && loc->has_subobject()) {
                            set_subtree_in_flat_mask(cond_on_true, loc->idx, loc->node);
                        }
                    } else {
                        mark_ptr_written(state, arg);
                    }
                    const Expr* stripped = strip_ptr_casts(arg);
                    if (const auto* uo = dyn_cast_or_null<UnaryOperator>(stripped);
                        uo && uo->getOpcode() == UO_AddrOf) {
                        escape_ptr_alias(state, uo->getSubExpr());
                        escape_bool_var(state, uo->getSubExpr());
                    }
                }
            } else {
                const QualType at = arg->getType().getCanonicalType();
                if (at->isPointerType() && !at->getPointeeType().isConstQualified()) {
                    mark_ptr_written(state, arg);
                }
            }
        }

        if (call_expr && cond_on_true.any()) {
            propagate_flat_upward(cond_on_true);
            CondOutFact fact = CondOutFact::top(total_nodes);
            fact.on_true = std::move(cond_on_true);
            state.expr_guards[call_expr] = std::move(fact);
        }
    }

    template <typename InitRange>
    void record_aggregate_ptr_ref_escapes(QualType ty,
                                          const InitRange& inits,
                                          CfgState& state,
                                          unsigned depth = 0) const {
        if (ty.isNull() || depth > 16) return;

        auto recurse_sub_init = [&](const Expr* sub) {
            if (!sub) return;
            const Expr* clean = strip_transparent(sub);
            if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(clean)) {
                clean = strip_transparent(die->getExpr());
            }
            if (const auto* sub_ile = dyn_cast_or_null<InitListExpr>(clean)) {
                const InitListExpr* sub_sem =
                    sub_ile->isSemanticForm() ? sub_ile : sub_ile->getSemanticForm();
                if (!sub_sem) sub_sem = sub_ile;
                record_aggregate_ptr_ref_escapes(sub_sem->getType(), sub_sem->inits(), state,
                                                 depth + 1);
            } else if (const auto* sub_plie = dyn_cast_or_null<CXXParenListInitExpr>(clean)) {
                record_aggregate_ptr_ref_escapes(sub_plie->getType(), sub_plie->getInitExprs(),
                                                 state, depth + 1);
            }
        };

        if (const RecordDecl* rd = ty->getAsRecordDecl()) {
            if (!rd->isCompleteDefinition() || rd->isUnion()) return;
            unsigned idx = 0;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                const unsigned num_bases = cxx_rd->getNumBases();
                for (unsigned bi = 0; bi < num_bases && idx < inits.size(); ++bi) {
                    recurse_sub_init(inits[idx++]);
                }
            }
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isUnnamedBitField()) continue;
                if (idx >= inits.size()) break;
                const Expr* init = inits[idx++];
                const QualType ft = fd->getType().getCanonicalType();
                if (ft->isReferenceType() &&
                    !ft.getNonReferenceType().isConstQualified() &&
                    ft.getNonReferenceType()->isPointerType()) {
                    escape_ptr_alias(state, init);
                } else if (ft->isReferenceType() &&
                           !ft.getNonReferenceType().isConstQualified() &&
                           ft.getNonReferenceType()->isBooleanType()) {
                    escape_bool_var(state, init);
                } else {
                    recurse_sub_init(init);
                }
            }
        } else if (context.getAsArrayType(ty)) {
            for (const Expr* init : inits) {
                recurse_sub_init(init);
            }
        }
    }

    std::optional<bool> eval_known_bool_condition(const Expr* cond) const {
        if (!cond || cond->isValueDependent() || cond->isTypeDependent()) {
            return std::nullopt;
        }
        const QualType ty = cond->getType();
        if (ty.isNull() || !ty->isScalarType()) {
            return std::nullopt;
        }
        bool result = false;
        if (cond->EvaluateAsBooleanCondition(result, context)) {
            return result;
        }
        return std::nullopt;
    }

    void merge_branch_states(CfgState& dst, const CfgState& a, const CfgState& b) const {
        const bool a_live = !a.terminated;
        const bool b_live = !b.terminated;
        if (a_live && b_live) {
            dst = a;
            join_cfg_state(dst, b);
            dst.terminated = false;
            dst.terminated_by_throw = false;
        } else if (a_live) {
            dst = a;
        } else if (b_live) {
            dst = b;
        } else if (a.terminated_by_throw && b.terminated_by_throw) {
            dst = a;
            join_cfg_state(dst, b);
            dst.terminated = true;
            dst.terminated_by_throw = true;
        } else if (a.terminated_by_throw) {
            dst = a;
            dst.terminated = true;
            dst.terminated_by_throw = true;
        } else if (b.terminated_by_throw) {
            dst = b;
            dst.terminated = true;
            dst.terminated_by_throw = true;
        } else {
            dst = a;
            dst.terminated = true;
            dst.terminated_by_throw = false;
        }
    }

    void eval_stmt(const Stmt* stmt,
                   CfgState& state,
                   bool emit_diag,
                   const llvm::DenseSet<const Stmt*>& cfg_stmts,
                   const llvm::DenseSet<const Stmt*>& unevaluated,
                   bool is_top_cfg_stmt) const {
        if (!stmt || state.terminated || unevaluated.count(stmt)) return;
        if (!is_top_cfg_stmt && cfg_stmts.count(stmt)) return;

        if (const auto* thr = dyn_cast<CXXThrowExpr>(stmt)) {
            if (const Expr* sub = thr->getSubExpr()) {
                eval_stmt(sub, state, emit_diag, cfg_stmts, unevaluated, false);
            }
            state.terminated = true;
            state.terminated_by_throw = true;
            return;
        }

        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(stmt)) {
            if (default_expr_depth < 16) {
                if (const Expr* sub = dae->getExpr()) {
                    const unsigned prev_depth = default_expr_depth;
                    ++default_expr_depth;
                    llvm::DenseSet<const Stmt*> sub_uneval;
                    UnevaluatedStmtCollector(context, sub_uneval)
                        .TraverseStmt(const_cast<Expr*>(sub));
                    eval_stmt(sub, state, /*emit_diag=*/false, cfg_stmts, sub_uneval, false);
                    default_expr_depth = prev_depth;
                }
            }
            return;
        }

        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(stmt)) {
            if (default_expr_depth < 16) {
                if (const Expr* sub = die->getExpr()) {
                    const unsigned prev_depth = default_expr_depth;
                    ++default_expr_depth;
                    llvm::DenseSet<const Stmt*> sub_uneval;
                    UnevaluatedStmtCollector(context, sub_uneval)
                        .TraverseStmt(const_cast<Expr*>(sub));
                    eval_stmt(sub, state, /*emit_diag=*/false, cfg_stmts, sub_uneval, false);
                    default_expr_depth = prev_depth;
                }
            }
            return;
        }

        if (const auto* ds = dyn_cast<DeclStmt>(stmt)) {
            for (const Decl* d : ds->decls()) {
                const auto* var = dyn_cast<VarDecl>(d);
                if (!var) continue;
                const VarDecl* cv = var->getCanonicalDecl();
                state.escaped_ptr_vars.erase(cv);
                state.escaped_bool_vars.erase(cv);
                const Expr* init = var->getInit();
                if (init) {
                    eval_stmt(init, state, emit_diag, cfg_stmts, unevaluated, false);
                    if (state.terminated) return;
                }
                const QualType vt = var->getType().getCanonicalType();
                if (init && vt->isReferenceType() &&
                    !vt.getNonReferenceType().isConstQualified()) {
                    if (vt.getNonReferenceType()->isPointerType()) {
                        escape_ptr_alias(state, init);
                    } else if (vt.getNonReferenceType()->isBooleanType()) {
                        escape_bool_var(state, init);
                    }
                    std::optional<AliasTarget> out_loc;
                    if (vt->isLValueReferenceType()) {
                        out_loc = resolve_out_param_lvalue(state, init);
                    } else if (vt->isRValueReferenceType()) {
                        if (const Expr* moved = unwrap_xvalue_move_or_forward(init)) {
                            out_loc = resolve_out_param_lvalue(state, moved);
                        }
                    }
                    if (out_loc && (out_loc->has_subobject() || out_loc->byte_offset)) {
                        state.aliases[cv] = *out_loc;
                    } else {
                        state.aliases.erase(cv);
                    }
                    state.bool_guards.erase(cv);
                } else if (init && vt->isPointerType() &&
                           !vt->getPointeeType().isConstQualified()) {
                    if (!state.escaped_ptr_vars.count(cv)) {
                        if (const auto out_loc = resolve_out_param_ptr(state, init);
                            out_loc && (out_loc->has_subobject() || out_loc->byte_offset)) {
                            state.aliases[cv] = *out_loc;
                        } else {
                            state.aliases.erase(cv);
                        }
                    } else {
                        state.aliases.erase(cv);
                    }
                    state.bool_guards.erase(cv);
                } else if (init && is_trackable_bool_guard_var(var)) {
                    state.aliases.erase(cv);
                    if (!state.escaped_bool_vars.count(cv)) {
                        CondOutFact fact =
                            eval_cond_out_fact(init, state, &cfg_stmts, /*at_cfg_terminator=*/false);
                        if (!fact.is_top()) {
                            state.bool_guards[cv] = std::move(fact);
                        } else {
                            state.bool_guards.erase(cv);
                        }
                    } else {
                        state.bool_guards.erase(cv);
                    }
                } else {
                    state.aliases.erase(cv);
                    state.bool_guards.erase(cv);
                }
            }
            return;
        }

        if (const auto* bop = dyn_cast<BinaryOperator>(stmt)) {
            if (bop->getOpcode() == BO_Assign) {
                eval_stmt(bop->getRHS(), state, emit_diag, cfg_stmts, unevaluated, false);
                eval_stmt(bop->getLHS(), state, emit_diag, cfg_stmts, unevaluated, false);
                if (state.terminated) return;
                mark_lvalue_written(state, bop->getLHS());
                const Expr* lhs_stripped = strip_lvalue_wrappers(bop->getLHS());
                bool handled_direct_bool = false;
                if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(lhs_stripped)) {
                    if (const auto* var = dyn_cast<VarDecl>(dre->getDecl())) {
                        const QualType vt = var->getType().getCanonicalType();
                        const VarDecl* cv = var->getCanonicalDecl();
                        if (vt->isPointerType()) {
                            if (!vt->getPointeeType().isConstQualified() &&
                                !state.escaped_ptr_vars.count(cv)) {
                                if (const auto out_loc =
                                        resolve_out_param_ptr(state, bop->getRHS());
                                    out_loc && (out_loc->has_subobject() || out_loc->byte_offset)) {
                                    state.aliases[cv] = *out_loc;
                                } else {
                                    state.aliases.erase(cv);
                                }
                            } else {
                                state.aliases.erase(cv);
                            }
                        } else if (vt->isBooleanType()) {
                            handled_direct_bool = true;
                            if (is_trackable_bool_guard_var(var) &&
                                !state.escaped_bool_vars.count(cv)) {
                                CondOutFact fact = eval_cond_out_fact(bop->getRHS(), state,
                                                                      &cfg_stmts,
                                                                      /*at_cfg_terminator=*/false);
                                if (!fact.is_top()) {
                                    state.bool_guards[cv] = std::move(fact);
                                } else {
                                    state.bool_guards.erase(cv);
                                }
                            } else {
                                state.bool_guards.erase(cv);
                            }
                        }
                    }
                }
                if (!handled_direct_bool) {
                    erase_bool_guard(state, bop->getLHS());
                }
                return;
            }
            if (bop->isCompoundAssignmentOp()) {
                eval_stmt(bop->getRHS(), state, emit_diag, cfg_stmts, unevaluated, false);
                eval_stmt(bop->getLHS(), state, emit_diag, cfg_stmts, unevaluated, false);
                if (state.terminated) return;
                mark_lvalue_written(state, bop->getLHS());
                const VarDecl* shifted_var = nullptr;
                std::optional<AliasTarget> shifted_alias;
                const BinaryOperatorKind op = bop->getOpcode();
                if (op == BO_AddAssign || op == BO_SubAssign) {
                    const Expr* lhs_stripped = strip_lvalue_wrappers(bop->getLHS());
                    if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(lhs_stripped)) {
                        if (const auto* var = dyn_cast<VarDecl>(dre->getDecl())) {
                            const QualType vt = var->getType().getCanonicalType();
                            const VarDecl* cv = var->getCanonicalDecl();
                            if (vt->isPointerType() && !vt.isConstQualified() &&
                                !state.escaped_ptr_vars.count(cv)) {
                                if (const auto it = state.aliases.find(cv);
                                    it != state.aliases.end()) {
                                    const int64_t sign = (op == BO_SubAssign) ? -1 : 1;
                                    const auto delta = eval_const_int64(bop->getRHS());
                                    if (const auto next_loc = step_pointer_offset(
                                            it->second, sign, delta, vt->getPointeeType())) {
                                        shifted_var = cv;
                                        shifted_alias = *next_loc;
                                    }
                                }
                            }
                        }
                    }
                }
                erase_ptr_alias(state, bop->getLHS());
                if (shifted_var && shifted_alias) {
                    state.aliases[shifted_var] = *shifted_alias;
                }
                erase_bool_guard(state, bop->getLHS());
                return;
            }
            if (bop->getOpcode() == BO_Comma) {
                eval_stmt(bop->getLHS(), state, emit_diag, cfg_stmts, unevaluated, false);
                if (state.terminated) return;
                eval_stmt(bop->getRHS(), state, emit_diag, cfg_stmts, unevaluated, false);
                return;
            }
            if (bop->getOpcode() == BO_LAnd || bop->getOpcode() == BO_LOr) {
                if (cfg_split_ops.count(bop)) return;
                eval_stmt(bop->getLHS(), state, emit_diag, cfg_stmts, unevaluated, false);
                if (state.terminated) return;
                const bool is_and = (bop->getOpcode() == BO_LAnd);
                if (const auto known = eval_known_bool_condition(bop->getLHS())) {
                    if (*known == is_and) {
                        eval_stmt(bop->getRHS(), state, emit_diag, cfg_stmts, unevaluated, false);
                    }
                    return;
                }
                CfgState st_short = state;
                CfgState st_rhs = state;
                eval_stmt(bop->getRHS(), st_rhs, emit_diag, cfg_stmts, unevaluated, false);
                merge_branch_states(state, st_short, st_rhs);
                return;
            }
            eval_stmt(bop->getLHS(), state, emit_diag, cfg_stmts, unevaluated, false);
            eval_stmt(bop->getRHS(), state, emit_diag, cfg_stmts, unevaluated, false);
            return;
        }

        if (const auto* cond_op = dyn_cast<ConditionalOperator>(stmt)) {
            if (cfg_split_ops.count(cond_op)) return;
            eval_stmt(cond_op->getCond(), state, emit_diag, cfg_stmts, unevaluated, false);
            if (state.terminated) return;
            if (const auto known = eval_known_bool_condition(cond_op->getCond())) {
                eval_stmt(*known ? cond_op->getTrueExpr() : cond_op->getFalseExpr(),
                          state, emit_diag, cfg_stmts, unevaluated, false);
                return;
            }
            CfgState st_t = state;
            CfgState st_f = state;
            eval_stmt(cond_op->getTrueExpr(), st_t, emit_diag, cfg_stmts, unevaluated, false);
            eval_stmt(cond_op->getFalseExpr(), st_f, emit_diag, cfg_stmts, unevaluated, false);
            merge_branch_states(state, st_t, st_f);
            return;
        }

        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(stmt)) {
            if (cfg_split_ops.count(bco)) return;
            eval_stmt(bco->getCommon(), state, emit_diag, cfg_stmts, unevaluated, false);
            if (state.terminated) return;
            eval_stmt(bco->getCond(), state, emit_diag, cfg_stmts, unevaluated, false);
            if (state.terminated) return;
            if (const auto known = eval_known_bool_condition(bco->getCommon())) {
                eval_stmt(*known ? bco->getTrueExpr() : bco->getFalseExpr(),
                          state, emit_diag, cfg_stmts, unevaluated, false);
                return;
            }
            CfgState st_t = state;
            CfgState st_f = state;
            eval_stmt(bco->getTrueExpr(), st_t, emit_diag, cfg_stmts, unevaluated, false);
            eval_stmt(bco->getFalseExpr(), st_f, emit_diag, cfg_stmts, unevaluated, false);
            merge_branch_states(state, st_t, st_f);
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(stmt)) {
            eval_stmt(uo->getSubExpr(), state, emit_diag, cfg_stmts, unevaluated, false);
            if (state.terminated) return;
            if (uo->isIncrementDecrementOp()) {
                const bool is_postfix_ptr =
                    uo->isPostfix() && uo->getType().getCanonicalType()->isPointerType();
                std::optional<AliasTarget> pre_alias;
                if (is_postfix_ptr) {
                    pre_alias = resolve_out_param_ptr(state, uo->getSubExpr());
                }
                const VarDecl* shifted_var = nullptr;
                std::optional<AliasTarget> shifted_alias;
                const Expr* sub_stripped = strip_lvalue_wrappers(uo->getSubExpr());
                if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(sub_stripped)) {
                    if (const auto* var = dyn_cast<VarDecl>(dre->getDecl())) {
                        const QualType vt = var->getType().getCanonicalType();
                        const VarDecl* cv = var->getCanonicalDecl();
                        if (vt->isPointerType() && !vt.isConstQualified() &&
                            !state.escaped_ptr_vars.count(cv)) {
                            if (const auto it = state.aliases.find(cv);
                                it != state.aliases.end()) {
                                const int64_t sign = uo->isIncrementOp() ? 1 : -1;
                                if (const auto next_loc = step_pointer_offset(
                                        it->second, sign, int64_t{1}, vt->getPointeeType())) {
                                    shifted_var = cv;
                                    shifted_alias = *next_loc;
                                }
                            }
                        }
                    }
                }
                mark_lvalue_written(state, uo->getSubExpr());
                erase_ptr_alias(state, uo->getSubExpr());
                if (shifted_var && shifted_alias) {
                    state.aliases[shifted_var] = *shifted_alias;
                }
                erase_bool_guard(state, uo->getSubExpr());
                if (is_postfix_ptr) {
                    if (pre_alias && (pre_alias->has_subobject() || pre_alias->byte_offset)) {
                        state.postfix_expr_aliases[uo] = *pre_alias;
                    } else {
                        state.postfix_expr_aliases.erase(uo);
                    }
                }
            } else if (uo->getOpcode() == UO_AddrOf) {
                escape_ptr_alias(state, uo->getSubExpr());
                escape_bool_var(state, uo->getSubExpr());
            }
            return;
        }

        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(stmt)) {
            if (op->getOperator() == OO_Equal && op->getNumArgs() == 2) {
                eval_stmt(op->getArg(1), state, emit_diag, cfg_stmts, unevaluated, false);
                eval_stmt(op->getArg(0), state, emit_diag, cfg_stmts, unevaluated, false);
                if (state.terminated) return;
                mark_lvalue_written(state, op->getArg(0));
                if (is_noreturn_call(op)) {
                    state.terminated = true;
                    if (call_may_throw(op)) state.terminated_by_throw = true;
                }
                return;
            }
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(stmt)) {
            const Expr* obj = mcall->getImplicitObjectArgument();
            eval_stmt(obj, state, emit_diag, cfg_stmts, unevaluated, false);
            llvm::SmallVector<const Expr*, 8> args;
            for (const Expr* arg : mcall->arguments()) {
                eval_stmt(arg, state, emit_diag, cfg_stmts, unevaluated, false);
                args.push_back(arg);
            }
            if (state.terminated) return;
            const CXXMethodDecl* method = mcall->getMethodDecl();
            handle_call_args(mcall, method, nullptr, args, state);
            if (obj && method && !method->isConst() &&
                classify_std_array_accessor(method) == StdArrayAccessorKind::None) {
                if (obj->getType()->isPointerType()) {
                    if (auto loc = resolve_out_param_ptr(state, obj)) {
                        if (loc->is_decayed_array_ptr) {
                            loc = step_pointer_offset(*loc, /*sign=*/1, int64_t{0},
                                                      obj->getType()->getPointeeType());
                        }
                        if (loc && loc->has_subobject()) {
                            mark_node_init(state, loc->idx, loc->node);
                        }
                    }
                } else {
                    mark_lvalue_written(state, obj);
                }
            }
            if (is_noreturn_call(mcall)) {
                state.terminated = true;
                if (call_may_throw(mcall)) state.terminated_by_throw = true;
            }
            return;
        }

        if (const auto* ne = dyn_cast<CXXNewExpr>(stmt)) {
            for (const Expr* parg : ne->placement_arguments()) {
                eval_stmt(parg, state, emit_diag, cfg_stmts, unevaluated, false);
                if (state.terminated) return;
            }
            if (const Expr* init = ne->getInitializer()) {
                eval_stmt(init, state, emit_diag, cfg_stmts, unevaluated, false);
                if (state.terminated) return;
            }
            if (ne->getNumPlacementArgs() == 1 && !ne->isArray() && ne->getOperatorNew() &&
                ne->getOperatorNew()->isReservedGlobalPlacementOperator()) {
                const Expr* dst = ne->getPlacementArg(0);
                const QualType alloc_ty = ne->getAllocatedType();
                bool initializes_value =
                    ne->getInitializationStyle() != CXXNewInitializationStyle::None;
                if (!initializes_value && !alloc_ty.isNull()) {
                    if (const CXXRecordDecl* rd = alloc_ty->getAsCXXRecordDecl();
                        rd && rd->isCompleteDefinition() && !rd->hasTrivialDefaultConstructor()) {
                        initializes_value = true;
                    }
                }
                if (initializes_value && dst) {
                    if (const auto loc = resolve_out_param_ptr(state, dst)) {
                        const auto alloc_sz = get_pointee_byte_size(alloc_ty);
                        if (loc->has_subobject()) {
                            const ObjectModel::Node& nd =
                                out_param_models[loc->idx].nodes[loc->node];
                            const uint64_t node_bytes = (nd.bit_size + 7) / 8;
                            if (node_bytes == 0 || (alloc_sz && *alloc_sz >= node_bytes)) {
                                mark_node_init(state, loc->idx, loc->node);
                            } else if (alloc_sz) {
                                mark_memop_written(state, dst, *alloc_sz);
                            }
                        } else if (alloc_sz) {
                            mark_memop_written(state, dst, *alloc_sz);
                        }
                    }
                }
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(stmt)) {
            eval_stmt(call->getCallee(), state, emit_diag, cfg_stmts, unevaluated, false);
            llvm::SmallVector<const Expr*, 8> args;
            for (const Expr* arg : call->arguments()) {
                eval_stmt(arg, state, emit_diag, cfg_stmts, unevaluated, false);
                args.push_back(arg);
            }
            if (state.terminated) return;
            const FunctionDecl* callee = call->getDirectCallee();
            const FunctionProtoType* proto = nullptr;
            if (!callee && call->getCallee()) {
                QualType ct = call->getCallee()->getType().getCanonicalType();
                if (ct->isPointerType()) ct = ct->getPointeeType().getCanonicalType();
                proto = dyn_cast<FunctionProtoType>(ct.getTypePtr());
            }
            handle_call_args(call, callee, proto, args, state);
            if (is_noreturn_call(call)) {
                state.terminated = true;
                if (call_may_throw(call)) state.terminated_by_throw = true;
            }
            return;
        }

        if (const auto* ce = dyn_cast<CXXConstructExpr>(stmt)) {
            llvm::SmallVector<const Expr*, 8> args;
            for (const Expr* arg : ce->arguments()) {
                eval_stmt(arg, state, emit_diag, cfg_stmts, unevaluated, false);
                args.push_back(arg);
            }
            if (state.terminated) return;
            handle_call_args(nullptr, ce->getConstructor(), nullptr, args, state);
            return;
        }

        if (const auto* ile = dyn_cast<InitListExpr>(stmt)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) sem = ile;
            for (const Expr* init : sem->inits()) {
                eval_stmt(init, state, emit_diag, cfg_stmts, unevaluated, false);
                if (state.terminated) return;
            }
            record_aggregate_ptr_ref_escapes(sem->getType(), sem->inits(), state);
            return;
        }

        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(stmt)) {
            for (const Expr* init : plie->getInitExprs()) {
                eval_stmt(init, state, emit_diag, cfg_stmts, unevaluated, false);
                if (state.terminated) return;
            }
            record_aggregate_ptr_ref_escapes(plie->getType(), plie->getInitExprs(), state);
            return;
        }

        if (const auto* lam = dyn_cast<LambdaExpr>(stmt)) {
            for (const Expr* ci : lam->capture_inits()) {
                eval_stmt(ci, state, emit_diag, cfg_stmts, unevaluated, false);
            }
            if (state.terminated) return;
            for (const LambdaCapture& cap : lam->captures()) {
                if (cap.capturesVariable() && cap.getCaptureKind() == LCK_ByRef) {
                    if (const auto* var = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                        const QualType vt = var->getType().getCanonicalType();
                        const VarDecl* cv = var->getCanonicalDecl();
                        if (vt->isPointerType() && !vt.isConstQualified()) {
                            state.aliases.erase(cv);
                            state.escaped_ptr_vars.insert(cv);
                        } else if (vt->isBooleanType() && !vt.isConstQualified()) {
                            state.bool_guards.erase(cv);
                            state.escaped_bool_vars.insert(cv);
                        }
                    }
                }
            }
            return;
        }

        if (const auto* ret = dyn_cast<ReturnStmt>(stmt)) {
            if (const Expr* rv = ret->getRetValue()) {
                eval_stmt(rv, state, emit_diag, cfg_stmts, unevaluated, false);
                if (state.terminated) return;
            }
            if (emit_diag) {
                if (fn_returns_void) {
                    for (unsigned i = 0; i < out_params.size(); ++i) {
                        if (state.out_params[i] != OutInitState::Init) {
                            report_fn(ret->getReturnLoc(),
                                      ret->getSourceRange(),
                                      kOutParamUninit,
                                      kWarnOutParamUninit);
                        }
                    }
                } else if (fn_returns_bool) {
                    const CondOutFact ret_fact =
                        eval_cond_out_fact(ret->getRetValue(), state, &cfg_stmts,
                                           /*at_cfg_terminator=*/false);
                    if (ret_fact.can_be_true) {
                        llvm::BitVector combined = build_init_mask(state);
                        combined |= ret_fact.on_true;
                        propagate_flat_upward(combined);
                        for (unsigned i = 0; i < out_params.size(); ++i) {
                            if (state.out_params[i] != OutInitState::Init &&
                                !combined.test(out_param_node_bases[i])) {
                                report_fn(ret->getReturnLoc(),
                                          ret->getSourceRange(),
                                          kOutParamUninit,
                                          kWarnOutParamUninit);
                            }
                        }
                    }
                }
            }
            return;
        }

        if (const auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(stmt)) {
            if (!is_evaluated_vla_sizeof(uett)) return;
            if (!uett->isArgumentType()) {
                eval_stmt(uett->getArgumentExpr(), state, emit_diag, cfg_stmts, unevaluated, false);
            } else {
                llvm::SmallVector<const Expr*, 4> vla_sizes;
                collect_syntactic_vla_size_exprs(uett->getArgumentTypeInfo(), vla_sizes);
                for (const Expr* sz : vla_sizes) {
                    eval_stmt(sz, state, emit_diag, cfg_stmts, unevaluated, false);
                    if (state.terminated) return;
                }
            }
            return;
        }

        for (const Stmt* child : stmt->children()) {
            if (child) {
                eval_stmt(child, state, emit_diag, cfg_stmts, unevaluated, false);
            }
        }
    }

public:
    OutParamAnalyzer(
        ASTContext& context,
        const FunctionDecl* fn,
        std::function<void(SourceLocation, SourceRange, DiagKind, llvm::StringRef)> report_fn)
        : context(context), fn(fn), report_fn(std::move(report_fn)) {}

    void run(const llvm::DenseSet<const Stmt*>& unevaluated) {
        const QualType ret_ty = fn->getReturnType();
        fn_returns_void = ret_ty->isVoidType();
        fn_returns_bool = ret_ty->isBooleanType();
        if (!fn_returns_void && !fn_returns_bool) return;

        total_nodes = 0;
        for (unsigned i = 0; i < fn->getNumParams(); ++i) {
            if (!has_out_param_annotation(fn, i)) continue;
            const ParmVarDecl* p = fn->getParamDecl(i);
            const QualType target_ty = get_out_param_target_type(p);
            out_params.push_back(p);
            out_param_byte_sizes.push_back(get_pointee_byte_size(target_ty));
            out_param_node_bases.push_back(total_nodes);
            ObjectModel model = build_object_model(target_ty);
            total_nodes += static_cast<unsigned>(model.nodes.size());
            out_param_models.push_back(std::move(model));
        }
        if (out_params.empty()) return;

        Stmt* body = fn->getBody();
        if (!body) return;

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.AddEHEdges = true;
        opts.AddStaticInitBranches = true;
        const std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, body, &context, opts);
        if (!cfg) return;

        const unsigned num_blocks = cfg->getNumBlockIDs();
        if (num_blocks == 0 || num_blocks > 4096) return;

        const bool cxx_exceptions = context.getLangOpts().CXXExceptions;
        llvm::DenseMap<const CXXTryStmt*, const CFGBlock*> try_dispatch_blocks;
        if (cxx_exceptions) {
            for (const CFGBlock* b : *cfg) {
                if (!b) continue;
                if (const auto* ts = dyn_cast_or_null<CXXTryStmt>(b->getTerminatorStmt())) {
                    try_dispatch_blocks[ts] = b;
                } else if (const auto* ts = dyn_cast_or_null<CXXTryStmt>(b->getLabel())) {
                    try_dispatch_blocks[ts] = b;
                }
            }
        }

        llvm::DenseMap<const VarDecl*, const CXXTryStmt*> var_to_try;
        llvm::DenseMap<const Stmt*, const CXXTryStmt*> stmt_to_try;
        if (cxx_exceptions && !try_dispatch_blocks.empty()) {
            struct TryScopeCollector : RecursiveASTVisitor<TryScopeCollector> {
                llvm::DenseMap<const VarDecl*, const CXXTryStmt*>& var_to_try;
                llvm::DenseMap<const Stmt*, const CXXTryStmt*>& stmt_to_try;
                llvm::SmallVector<const CXXTryStmt*, 8> try_stack;

                TryScopeCollector(llvm::DenseMap<const VarDecl*, const CXXTryStmt*>& v,
                                  llvm::DenseMap<const Stmt*, const CXXTryStmt*>& s)
                    : var_to_try(v), stmt_to_try(s) {}

                bool shouldVisitImplicitCode() const { return true; }

                bool TraverseCXXTryStmt(CXXTryStmt* s) {
                    if (!s) return true;
                    if (!try_stack.empty()) stmt_to_try[s] = try_stack.back();
                    try_stack.push_back(s);
                    TraverseStmt(s->getTryBlock());
                    try_stack.pop_back();
                    for (unsigned i = 0; i < s->getNumHandlers(); ++i) {
                        TraverseStmt(s->getHandler(i));
                    }
                    return true;
                }

                bool TraverseLambdaExpr(LambdaExpr* e) {
                    if (!e) return true;
                    if (!try_stack.empty()) stmt_to_try[e] = try_stack.back();
                    for (Expr* init : e->capture_inits()) {
                        TraverseStmt(init);
                    }
                    return true;
                }

                bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* e) {
                    if (e && !try_stack.empty()) stmt_to_try[e] = try_stack.back();
                    return true;
                }

                bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* e) {
                    if (e && !try_stack.empty()) stmt_to_try[e] = try_stack.back();
                    return true;
                }

                bool TraverseRecordDecl(RecordDecl*) { return true; }
                bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
                bool TraverseFunctionDecl(FunctionDecl*) { return true; }
                bool TraverseBlockExpr(BlockExpr*) { return true; }

                bool VisitStmt(Stmt* s) {
                    if (s && !try_stack.empty()) stmt_to_try[s] = try_stack.back();
                    return true;
                }

                bool VisitVarDecl(VarDecl* vd) {
                    if (vd && !try_stack.empty()) {
                        var_to_try[vd->getCanonicalDecl()] = try_stack.back();
                    }
                    return true;
                }
            };
            TryScopeCollector collector(var_to_try, stmt_to_try);
            collector.TraverseStmt(body);
        }

        auto find_fallback_stmt_try = [&](const CFGBlock* blk,
                                          size_t limit_idx) -> const CXXTryStmt* {
            for (size_t k = limit_idx; k > 0; --k) {
                if (const auto prev_cs = (*blk)[k - 1].getAs<CFGStmt>()) {
                    const Stmt* ps = prev_cs->getStmt();
                    if (unevaluated.count(ps)) return nullptr;
                    return stmt_to_try.lookup(ps);
                }
            }
            const CFGBlock* cur_blk = blk;
            for (unsigned hops = 0; hops < 16 && cur_blk; ++hops) {
                const CFGBlock* next_pred = nullptr;
                for (const CFGBlock::AdjacentBlock& p : cur_blk->preds()) {
                    if (const CFGBlock* pb = p.getReachableBlock();
                        pb && pb->getTerminator().isTemporaryDtorsBranch()) {
                        next_pred = pb;
                        break;
                    }
                }
                if (!next_pred) break;
                for (size_t k = next_pred->size(); k > 0; --k) {
                    if (const auto prev_cs = (*next_pred)[k - 1].getAs<CFGStmt>()) {
                        const Stmt* ps = prev_cs->getStmt();
                        if (unevaluated.count(ps)) return nullptr;
                        return stmt_to_try.lookup(ps);
                    }
                }
                if (const Stmt* pterm = next_pred->getTerminatorStmt()) {
                    if (unevaluated.count(pterm)) return nullptr;
                    if (const CXXTryStmt* ts = stmt_to_try.lookup(pterm)) return ts;
                }
                cur_blk = next_pred;
            }
            return nullptr;
        };

        auto find_elem_synthetic_eh_target = [&](const CFGBlock* b,
                                                 size_t idx) -> const CFGBlock* {
            if (!cxx_exceptions || try_dispatch_blocks.empty() || !b || idx >= b->size()) {
                return nullptr;
            }
            const CFGElement& elem = (*b)[idx];
            if (const auto dtor = elem.getAs<CFGImplicitDtor>()) {
                if (!dtor_may_throw(context, *dtor)) return nullptr;
                const CXXTryStmt* enclosing_try = nullptr;
                if (const auto auto_dtor = dtor->getAs<CFGAutomaticObjDtor>()) {
                    if (const Stmt* trig = auto_dtor->getTriggerStmt();
                        trig && unevaluated.count(trig)) {
                        return nullptr;
                    }
                    if (const VarDecl* vd = auto_dtor->getVarDecl()) {
                        enclosing_try = var_to_try.lookup(vd->getCanonicalDecl());
                    }
                } else if (const auto temp_dtor = dtor->getAs<CFGTemporaryDtor>()) {
                    if (const CXXBindTemporaryExpr* bte = temp_dtor->getBindTemporaryExpr()) {
                        if (unevaluated.count(bte)) return nullptr;
                        enclosing_try = stmt_to_try.lookup(bte);
                    }
                    if (!enclosing_try) {
                        enclosing_try = find_fallback_stmt_try(b, idx);
                    }
                } else if (const auto del_dtor = dtor->getAs<CFGDeleteDtor>()) {
                    if (const CXXDeleteExpr* de = del_dtor->getDeleteExpr()) {
                        if (unevaluated.count(de)) return nullptr;
                        enclosing_try = stmt_to_try.lookup(de);
                    }
                }
                return enclosing_try ? try_dispatch_blocks.lookup(enclosing_try) : nullptr;
            }
            if (const auto cs = elem.getAs<CFGStmt>()) {
                if (unevaluated.count(cs->getStmt())) return nullptr;
                const Expr* expr = dyn_cast<Expr>(cs->getStmt());
                if (!expr) return nullptr;
                const Expr* inner = expr->IgnoreParenImpCasts();
                if (const auto* cleanups = dyn_cast<ExprWithCleanups>(inner)) {
                    inner = cleanups->getSubExpr()->IgnoreParenImpCasts();
                }
                if (unevaluated.count(inner)) return nullptr;
                if (const auto* ctor = dyn_cast<CXXConstructExpr>(inner)) {
                    bool may_throw = ctor_may_throw(ctor);
                    if (!may_throw) {
                        for (const Expr* arg : ctor->arguments()) {
                            if (default_arg_may_throw(arg)) {
                                may_throw = true;
                                break;
                            }
                        }
                    }
                    if (!may_throw) return nullptr;
                    const CXXTryStmt* enclosing_try = stmt_to_try.lookup(ctor);
                    if (!enclosing_try) enclosing_try = stmt_to_try.lookup(cs->getStmt());
                    return enclosing_try ? try_dispatch_blocks.lookup(enclosing_try) : nullptr;
                }
                if (const auto* call = dyn_cast<CallExpr>(inner)) {
                    bool default_throws = false;
                    for (const Expr* arg : call->arguments()) {
                        if (default_arg_may_throw(arg)) {
                            default_throws = true;
                            break;
                        }
                    }
                    if (!default_throws) return nullptr;
                    const CXXTryStmt* enclosing_try = stmt_to_try.lookup(call);
                    if (!enclosing_try) enclosing_try = stmt_to_try.lookup(cs->getStmt());
                    return enclosing_try ? try_dispatch_blocks.lookup(enclosing_try) : nullptr;
                }
            }
            return nullptr;
        };

        llvm::BitVector reachable(num_blocks, false);
        llvm::SmallVector<const CFGBlock*, 64> stack;
        const unsigned entry_bid = cfg->getEntry().getBlockID();
        stack.push_back(&cfg->getEntry());
        reachable.set(entry_bid);
        while (!stack.empty()) {
            const CFGBlock* b = stack.pop_back_val();
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                const CFGBlock* s = succ.getReachableBlock();
                if (s && !reachable.test(s->getBlockID())) {
                    reachable.set(s->getBlockID());
                    stack.push_back(s);
                }
            }
            if (cxx_exceptions && !try_dispatch_blocks.empty()) {
                for (size_t i = 0; i < b->size(); ++i) {
                    if (const CFGBlock* eh_target = find_elem_synthetic_eh_target(b, i)) {
                        const unsigned tid = eh_target->getBlockID();
                        if (!reachable.test(tid)) {
                            reachable.set(tid);
                            stack.push_back(eh_target);
                        }
                    }
                }
            }
        }

        llvm::DenseSet<const Stmt*> cfg_stmts;
        cfg_split_ops.clear();
        llvm::DenseMap<const AbstractConditionalOperator*, const CFGBlock*> aco_to_merge;
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            for (const CFGElement& elem : *b) {
                if (const auto cs = elem.getAs<CFGStmt>()) {
                    cfg_stmts.insert(cs->getStmt());
                }
            }
            if (const Stmt* term = b->getTerminatorStmt()) {
                if (const auto* bo = dyn_cast<BinaryOperator>(term);
                    bo && (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr)) {
                    cfg_split_ops.insert(bo);
                } else if (const auto* aco = dyn_cast<AbstractConditionalOperator>(term)) {
                    cfg_split_ops.insert(aco);
                }
            }
            if (!b->empty()) {
                if (const auto first_stmt = (*b)[0].getAs<CFGStmt>()) {
                    if (const auto* aco =
                            dyn_cast_or_null<AbstractConditionalOperator>(first_stmt->getStmt());
                        aco && aco->getType()->isBooleanType()) {
                        aco_to_merge[aco] = b;
                    }
                }
            }
        }

        struct TernaryMergeInfo {
            const AbstractConditionalOperator* aco = nullptr;
            const CFGBlock* term_block = nullptr;
            llvm::BitVector true_arm_blocks;
            llvm::BitVector false_arm_blocks;
        };
        llvm::DenseMap<const CFGBlock*, TernaryMergeInfo> ternary_merges;
        if (!aco_to_merge.empty()) {
            auto mark_arm = [&](const CFGBlock* entry,
                                const CFGBlock* term_block,
                                const CFGBlock* merge_block,
                                llvm::BitVector& visited) {
                visited.resize(num_blocks, false);
                if (!entry || entry == merge_block || entry == term_block) return;
                llvm::SmallVector<const CFGBlock*, 16> arm_stack;
                visited.set(entry->getBlockID());
                arm_stack.push_back(entry);
                while (!arm_stack.empty()) {
                    const CFGBlock* cur_b = arm_stack.pop_back_val();
                    for (const CFGBlock::AdjacentBlock& s_adj : cur_b->succs()) {
                        const CFGBlock* s_blk = s_adj.getReachableBlock();
                        if (!s_blk || s_blk == merge_block || s_blk == term_block) continue;
                        if (is_eh_dispatch_or_catch_block(s_blk)) continue;
                        const unsigned sid = s_blk->getBlockID();
                        if (!visited.test(sid)) {
                            visited.set(sid);
                            arm_stack.push_back(s_blk);
                        }
                    }
                }
            };
            for (const CFGBlock* b : *cfg) {
                if (!b || b->succ_size() != 2) continue;
                const auto* aco =
                    dyn_cast_or_null<AbstractConditionalOperator>(b->getTerminatorStmt());
                if (!aco) continue;
                const auto mit = aco_to_merge.find(aco);
                if (mit == aco_to_merge.end()) continue;
                const CFGBlock* merge_block = mit->second;
                auto succ_it = b->succ_begin();
                const CFGBlock* t_entry = succ_it->getReachableBlock();
                if (!t_entry) t_entry = succ_it->getPossiblyUnreachableBlock();
                ++succ_it;
                const CFGBlock* f_entry = succ_it->getReachableBlock();
                if (!f_entry) f_entry = succ_it->getPossiblyUnreachableBlock();
                TernaryMergeInfo info;
                info.aco = aco;
                info.term_block = b;
                mark_arm(t_entry, b, merge_block, info.true_arm_blocks);
                mark_arm(f_entry, b, merge_block, info.false_arm_blocks);
                ternary_merges[merge_block] = std::move(info);
            }
        }

        std::vector<CfgState> in_states(num_blocks);
        std::vector<CfgState> out_states(num_blocks);
        in_states[entry_bid].visited = true;
        in_states[entry_bid].out_params.assign(out_params.size(), OutInitState::Uninit);
        in_states[entry_bid].byte_coverage.assign(out_params.size(), ByteCoverage{});
        in_states[entry_bid].node_init.reserve(out_params.size());
        for (unsigned i = 0; i < out_params.size(); ++i) {
            in_states[entry_bid].node_init.emplace_back(out_param_models[i].nodes.size(), false);
            if (out_param_models[i].is_vacuously_init) {
                in_states[entry_bid].out_params[i] = OutInitState::Init;
            }
            const QualType pt = out_params[i]->getType();
            bool decayed_arr = false;
            if (const auto* dt = pt->getAs<DecayedType>()) {
                const QualType orig = dt->getOriginalType();
                if (!orig.isNull() && orig->isConstantArrayType()) {
                    decayed_arr = true;
                }
            }
            in_states[entry_bid].aliases[out_params[i]->getCanonicalDecl()] =
                AliasTarget{i, /*node=*/0, uint64_t{0}, decayed_arr};
        }

        llvm::BitVector in_worklist(num_blocks, false);
        std::deque<const CFGBlock*> worklist;
        worklist.push_back(&cfg->getEntry());
        in_worklist.set(entry_bid);

        const unsigned num_fact_bits = total_nodes;
        const unsigned max_steps = num_blocks * 16 + 64;
        unsigned steps = 0;
        while (!worklist.empty() && steps < max_steps) {
            ++steps;
            const CFGBlock* b = worklist.front();
            worklist.pop_front();
            const unsigned bid = b->getBlockID();
            in_worklist.reset(bid);
            if (!in_states[bid].visited) continue;

            CfgState cur = in_states[bid];
            cur.terminated = false;
            cur.terminated_by_throw = false;
            const bool has_eh_succ = block_has_eh_successor(b);
            const TailEhKind tail_kind =
                has_eh_succ ? classify_cfg_tail_eh(context, b) : TailEhKind::None;
            CfgState pre_tail;
            const bool capture_pre_tail =
                has_eh_succ && tail_kind == TailEhKind::PotentiallyThrowing && !b->empty();
            const size_t n = b->size();
            for (size_t i = 0; i < n; ++i) {
                if (capture_pre_tail && i + 1 == n && !cur.terminated) {
                    pre_tail = cur;
                }
                if (cur.terminated) break;
                const CFGElement& elem = (*b)[i];
                if (const auto cfg_dtor = elem.getAs<CFGImplicitDtor>()) {
                    if (const CFGBlock* eh_target = find_elem_synthetic_eh_target(b, i)) {
                        CfgState eh_edge_state = cur;
                        eh_edge_state.terminated = false;
                        eh_edge_state.terminated_by_throw = false;
                        const unsigned tid = eh_target->getBlockID();
                        if (reachable.test(tid) && join_cfg_state(in_states[tid], eh_edge_state)) {
                            if (!in_worklist.test(tid)) {
                                in_worklist.set(tid);
                                worklist.push_back(eh_target);
                            }
                        }
                    }
                    if (const CXXDestructorDecl* dtor = cfg_dtor->getDestructorDecl(context);
                        dtor && dtor->isNoReturn()) {
                        cur.terminated = true;
                        if (dtor_may_throw(context, *cfg_dtor)) {
                            cur.terminated_by_throw = true;
                        }
                    }
                } else if (const auto cs = elem.getAs<CFGStmt>()) {
                    const CFGBlock* eh_target = find_elem_synthetic_eh_target(b, i);
                    CfgState pre_elem;
                    if (eh_target) pre_elem = cur;
                    eval_stmt(cs->getStmt(), cur, false, cfg_stmts, unevaluated, true);
                    if (eh_target) {
                        CfgState eh_edge_state = pre_elem;
                        join_cfg_state(eh_edge_state, cur);
                        eh_edge_state.terminated = false;
                        eh_edge_state.terminated_by_throw = false;
                        const unsigned tid = eh_target->getBlockID();
                        if (reachable.test(tid) && join_cfg_state(in_states[tid], eh_edge_state)) {
                            if (!in_worklist.test(tid)) {
                                in_worklist.set(tid);
                                worklist.push_back(eh_target);
                            }
                        }
                    }
                }
            }
            const Stmt* term_stmt = b->getTerminatorStmt();
            const Expr* term_cond = isa_and_nonnull<DeclStmt>(term_stmt)
                                        ? nullptr
                                        : dyn_cast_or_null<Expr>(b->getTerminatorCondition());
            if (!cur.terminated && b->getTerminator().isStmtBranch() && term_cond &&
                !cfg_stmts.count(term_cond) && !unevaluated.count(term_cond) &&
                !cfg_split_ops.count(term_cond)) {
                eval_stmt(term_cond, cur, false, cfg_stmts, unevaluated, true);
            }
            out_states[bid] = cur;

            if (cur.terminated && !cur.terminated_by_throw) continue;

            const bool cond_branch = !cur.terminated && b->getTerminator().isStmtBranch() &&
                                     is_conditional_terminator(term_stmt) && term_cond &&
                                     b->succ_size() == 2;

            CfgState eh_state;
            bool eh_state_ready = false;
            auto get_eh_state = [&]() -> const CfgState& {
                if (!eh_state_ready) {
                    eh_state_ready = true;
                    if (capture_pre_tail && pre_tail.visited) {
                        bool tail_is_throw = false;
                        if (const auto cs = b->back().getAs<CFGStmt>()) {
                            tail_is_throw = isa<CXXThrowExpr>(cs->getStmt());
                        }
                        if (tail_is_throw) {
                            eh_state = cur;
                        } else {
                            eh_state = pre_tail;
                            join_cfg_state(eh_state, cur);
                        }
                    } else {
                        eh_state = cur;
                    }
                    eh_state.terminated = false;
                    eh_state.terminated_by_throw = false;
                }
                return eh_state;
            };

            const bool is_try_dispatch = is_try_dispatch_block(b);
            unsigned succ_idx = 0;
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                const unsigned idx = succ_idx++;
                const CFGBlock* s = succ.getReachableBlock();
                if (!s || !reachable.test(s->getBlockID())) continue;

                const bool is_eh_target = is_eh_dispatch_or_catch_block(s);
                const bool is_eh_edge =
                    !is_try_dispatch &&
                    (is_eh_target ||
                     (!b->getTerminator().isValid() && b->succ_size() >= 2 && idx > 0));

                if (cur.terminated) {
                    if (!is_eh_target) continue;
                } else if (is_eh_edge) {
                    if (tail_kind == TailEhKind::NonThrowing) continue;
                    if (!is_eh_target) continue;
                }

                CfgState edge_state = is_eh_edge ? get_eh_state() : cur;
                edge_state.terminated = false;
                edge_state.terminated_by_throw = false;

                if (!is_eh_edge && cond_branch) {
                    const bool branch_truth = (idx == 0);
                    if (!refine_cond_branch(term_cond, branch_truth, edge_state, cfg_stmts)) {
                        continue;
                    }
                }

                if (!is_eh_edge && !s->empty()) {
                    if (const auto first_stmt = (*s)[0].getAs<CFGStmt>()) {
                        if (const auto* merge_bo =
                                dyn_cast_or_null<BinaryOperator>(first_stmt->getStmt());
                            merge_bo && (merge_bo->getOpcode() == BO_LAnd ||
                                         merge_bo->getOpcode() == BO_LOr)) {
                            const llvm::BitVector imask = build_init_mask(edge_state);
                            const auto* term_bo = dyn_cast_or_null<BinaryOperator>(term_stmt);
                            CondOutFact mfact = CondOutFact::top(num_fact_bits);
                            if (cond_branch && term_bo == merge_bo &&
                                term_bo->getOpcode() == BO_LAnd && idx == 1) {
                                mfact = CondOutFact::always_false(num_fact_bits)
                                            .lifted_with(imask, *this);
                            } else if (cond_branch && term_bo == merge_bo &&
                                       term_bo->getOpcode() == BO_LOr && idx == 0) {
                                mfact = CondOutFact::always_true(num_fact_bits)
                                            .lifted_with(imask, *this);
                            } else {
                                mfact = eval_cond_out_fact(merge_bo->getRHS(), edge_state,
                                                           &cfg_stmts,
                                                           /*at_cfg_terminator=*/true)
                                            .lifted_with(imask, *this);
                            }
                            if (!mfact.is_top()) {
                                edge_state.expr_guards[merge_bo] = std::move(mfact);
                            } else {
                                edge_state.expr_guards.erase(merge_bo);
                            }
                        }
                    }
                    const auto tmit = ternary_merges.find(s);
                    if (tmit != ternary_merges.end()) {
                        const TernaryMergeInfo& info = tmit->second;
                        const AbstractConditionalOperator* merge_aco = info.aco;
                        bool in_true = false;
                        bool in_false = false;
                        if (b == info.term_block && cond_branch) {
                            in_true = (idx == 0);
                            in_false = (idx == 1);
                        } else {
                            const unsigned pred_id = b->getBlockID();
                            in_true = pred_id < info.true_arm_blocks.size() &&
                                      info.true_arm_blocks.test(pred_id);
                            in_false = pred_id < info.false_arm_blocks.size() &&
                                       info.false_arm_blocks.test(pred_id);
                        }
                        const llvm::BitVector imask = build_init_mask(edge_state);
                        auto eval_true_arm = [&]() -> CondOutFact {
                            if (const auto* bco =
                                    dyn_cast<BinaryConditionalOperator>(merge_aco)) {
                                return CondOutFact::always_true(num_fact_bits)
                                    .lifted_with(imask, *this);
                            }
                            return eval_cond_out_fact(merge_aco->getTrueExpr(), edge_state,
                                                      &cfg_stmts, /*at_cfg_terminator=*/true)
                                .lifted_with(imask, *this);
                        };
                        auto eval_false_arm = [&]() -> CondOutFact {
                            return eval_cond_out_fact(merge_aco->getFalseExpr(), edge_state,
                                                      &cfg_stmts, /*at_cfg_terminator=*/true)
                                .lifted_with(imask, *this);
                        };
                        CondOutFact arm_fact = CondOutFact::top(num_fact_bits);
                        if (in_true && !in_false) {
                            arm_fact = eval_true_arm();
                        } else if (in_false && !in_true) {
                            arm_fact = eval_false_arm();
                        } else {
                            arm_fact = join_cond_facts(eval_true_arm(), imask, eval_false_arm(),
                                                       imask);
                        }
                        if (!arm_fact.is_top()) {
                            edge_state.expr_guards[merge_aco] = std::move(arm_fact);
                        } else {
                            edge_state.expr_guards.erase(merge_aco);
                        }
                    }
                }

                const unsigned sid = s->getBlockID();
                if (join_cfg_state(in_states[sid], edge_state)) {
                    if (!in_worklist.test(sid)) {
                        in_worklist.set(sid);
                        worklist.push_back(s);
                    }
                }
            }
        }

        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            const unsigned bid = b->getBlockID();
            if (!in_states[bid].visited) continue;

            CfgState cur = in_states[bid];
            cur.terminated = false;
            cur.terminated_by_throw = false;
            for (const CFGElement& elem : *b) {
                if (cur.terminated) break;
                if (const auto cs = elem.getAs<CFGStmt>()) {
                    eval_stmt(cs->getStmt(), cur, true, cfg_stmts, unevaluated, true);
                } else if (const auto cfg_dtor = elem.getAs<CFGImplicitDtor>()) {
                    if (const CXXDestructorDecl* dtor = cfg_dtor->getDestructorDecl(context);
                        dtor && dtor->isNoReturn()) {
                        cur.terminated = true;
                        if (dtor_may_throw(context, *cfg_dtor)) {
                            cur.terminated_by_throw = true;
                        }
                    }
                }
            }
        }

        // Check implicit fallthrough at end of a `void` function.
        const unsigned exit_bid = cfg->getExit().getBlockID();
        if (fn_returns_void && reachable.test(exit_bid)) {
            bool reported_fallthrough = false;
            for (const CFGBlock::AdjacentBlock& pred : cfg->getExit().preds()) {
                if (reported_fallthrough) break;
                const CFGBlock* pb = pred.getReachableBlock();
                if (!pb || !reachable.test(pb->getBlockID()) || pb->hasNoReturnElement()) continue;
                const unsigned pbid = pb->getBlockID();
                if (!out_states[pbid].visited || out_states[pbid].terminated) continue;
                if (is_try_dispatch_block(pb)) continue;

                bool ends_in_return_or_throw = false;
                for (auto it = pb->rbegin(); it != pb->rend(); ++it) {
                    if (it->getAs<CFGImplicitDtor>()) continue;
                    if (const auto cs = it->getAs<CFGStmt>()) {
                        ends_in_return_or_throw =
                            isa<ReturnStmt>(cs->getStmt()) || isa<CXXThrowExpr>(cs->getStmt());
                    }
                    break;
                }
                if (ends_in_return_or_throw) continue;

                const Stmt* pterm_stmt = pb->getTerminatorStmt();
                const Expr* pterm_cond = isa_and_nonnull<DeclStmt>(pterm_stmt)
                                             ? nullptr
                                             : dyn_cast_or_null<Expr>(pb->getTerminatorCondition());
                const bool pcond_branch = pb->getTerminator().isStmtBranch() &&
                                          is_conditional_terminator(pterm_stmt) && pterm_cond &&
                                          pb->succ_size() == 2;

                unsigned psucc_idx = 0;
                for (const CFGBlock::AdjacentBlock& psucc : pb->succs()) {
                    const unsigned idx = psucc_idx++;
                    if (psucc.getReachableBlock() != &cfg->getExit()) continue;
                    const bool is_eh_edge =
                        !pb->getTerminator().isValid() && pb->succ_size() >= 2 && idx > 0;
                    if (is_eh_edge) continue;

                    CfgState edge_state = out_states[pbid];
                    if (pcond_branch) {
                        if (!refine_cond_branch(pterm_cond, /*branch_truth=*/idx == 0, edge_state,
                                                cfg_stmts)) {
                            continue;
                        }
                    }

                    for (unsigned i = 0; i < out_params.size(); ++i) {
                        if (edge_state.out_params[i] != OutInitState::Init) {
                            report_fn(fn->getLocation(),
                                      fn->getSourceRange(),
                                      kOutParamUninit,
                                      kWarnOutParamUninit);
                            reported_fallthrough = true;
                            break;
                        }
                    }
                    if (reported_fallthrough) break;
                }
            }
        }
    }
};

// ============================================================================
// Check 9b Helpers: Struct Padding Leak Detection
// ============================================================================

bool is_raw_byte_or_void_ptr(QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getCanonicalType();
    if (!qt->isPointerType()) return false;
    const QualType p = qt->getPointeeType().getCanonicalType().getUnqualifiedType();
    if (p->isVoidType()) return true;
    if (p->isCharType()) return true;
    if (const auto* ed = p->getAsEnumDecl()) {
        if (ed->getName() == "byte" && ed->isInStdNamespace()) return true;
    }
    return false;
}

using BitInterval = std::pair<uint64_t, uint64_t>;

void normalize_bit_intervals(llvm::SmallVectorImpl<BitInterval>& intervals) {
    if (intervals.empty()) return;
    std::sort(intervals.begin(), intervals.end());
    size_t out = 0;
    for (const auto& iv : intervals) {
        if (iv.first >= iv.second) continue;
        if (out == 0 || iv.first > intervals[out - 1].second) {
            intervals[out++] = iv;
        } else if (iv.second > intervals[out - 1].second) {
            intervals[out - 1].second = iv.second;
        }
    }
    intervals.resize(out);
}

void intersect_bit_intervals(llvm::ArrayRef<BitInterval> a,
                             llvm::ArrayRef<BitInterval> b,
                             llvm::SmallVectorImpl<BitInterval>& out) {
    out.clear();
    size_t i = 0;
    size_t j = 0;
    while (i < a.size() && j < b.size()) {
        const uint64_t s = std::max(a[i].first, b[j].first);
        const uint64_t e = std::min(a[i].second, b[j].second);
        if (s < e) {
            out.push_back({s, e});
        }
        if (a[i].second < b[j].second) {
            ++i;
        } else {
            ++j;
        }
    }
}

bool intervals_cover_range(llvm::ArrayRef<BitInterval> intervals,
                           uint64_t range_start,
                           uint64_t range_end) {
    if (range_start >= range_end) return true;
    uint64_t covered = range_start;
    for (const auto& [start, end] : intervals) {
        if (end <= covered) continue;
        if (start > covered) return false;
        covered = end;
        if (covered >= range_end) return true;
    }
    return covered >= range_end;
}

bool decompose_std_array(ASTContext& context, QualType qt, QualType& elem_ty, uint64_t& count) {
    if (qt.isNull() || qt->isDependentType() || qt->isIncompleteType()) return false;
    qt = qt.getCanonicalType().getUnqualifiedType();
    const auto* rd = qt->getAsCXXRecordDecl();
    if (!rd) return false;
    const auto* ctsd = dyn_cast<ClassTemplateSpecializationDecl>(rd);
    if (!ctsd || !ctsd->isInStdNamespace() || !ctsd->getIdentifier() ||
        ctsd->getName() != "array") {
        return false;
    }
    const TemplateArgumentList& targs = ctsd->getTemplateArgs();
    if (targs.size() < 2) return false;
    if (targs[0].getKind() != TemplateArgument::Type ||
        targs[1].getKind() != TemplateArgument::Integral) {
        return false;
    }
    const llvm::APSInt n_val = targs[1].getAsIntegral();
    if (n_val.isNegative() || n_val.getActiveBits() > 64) return false;
    const uint64_t n = n_val.getZExtValue();
    if (n == 0) return false;
    const QualType et = targs[0].getAsType().getCanonicalType();
    if (et->isIncompleteType() || et->isDependentType()) return false;
    const uint64_t arr_bytes =
        static_cast<uint64_t>(context.getTypeSizeInChars(qt).getQuantity());
    const uint64_t elem_bytes =
        static_cast<uint64_t>(context.getTypeSizeInChars(et).getQuantity());
    if (elem_bytes == 0 || n > std::numeric_limits<uint64_t>::max() / elem_bytes ||
        arr_bytes != n * elem_bytes) {
        return false;
    }
    elem_ty = et;
    count = n;
    return true;
}

void collect_record_value_bits(ASTContext& context,
                               const RecordDecl* rd,
                               uint64_t base_bit,
                               uint64_t req_start_bit,
                               uint64_t req_end_bit,
                               llvm::SmallVectorImpl<BitInterval>& intervals,
                               unsigned depth = 0,
                               bool is_most_derived = true);

void collect_type_value_bits(ASTContext& context,
                             QualType qt,
                             uint64_t base_bit,
                             uint64_t req_start_bit,
                             uint64_t req_end_bit,
                             llvm::SmallVectorImpl<BitInterval>& intervals,
                             unsigned depth) {
    if (req_start_bit >= req_end_bit || qt.isNull()) return;
    qt = qt.getCanonicalType().getUnqualifiedType();
    if (qt->isIncompleteType() || qt->isDependentType()) return;

    const uint64_t total_bits = context.getTypeSize(qt);
    if (total_bits == 0) return;
    const uint64_t max_u64 = std::numeric_limits<uint64_t>::max();
    const uint64_t obj_end_bit =
        (base_bit <= max_u64 - total_bits) ? (base_bit + total_bits) : max_u64;
    const uint64_t win_start = std::max(base_bit, req_start_bit);
    const uint64_t win_end = std::min(obj_end_bit, req_end_bit);
    if (win_start >= win_end) return;

    uint64_t count = 1;
    QualType elem = qt;
    while (true) {
        if (const auto* arr = context.getAsConstantArrayType(elem)) {
            const uint64_t n = arr->getZExtSize();
            if (n == 0) return;
            if (count > max_u64 / n) return;
            count *= n;
            elem = arr->getElementType().getCanonicalType().getUnqualifiedType();
            continue;
        }
        QualType std_elem;
        uint64_t std_n = 0;
        if (decompose_std_array(context, elem, std_elem, std_n)) {
            if (count > max_u64 / std_n) return;
            count *= std_n;
            elem = std_elem.getCanonicalType().getUnqualifiedType();
            continue;
        }
        break;
    }
    if (count == 0 || elem->isIncompleteType() || elem->isDependentType()) return;

    if (const RecordDecl* sub_rd = elem->getAsRecordDecl()) {
        sub_rd = sub_rd->getDefinition();
        if (!sub_rd || !sub_rd->isCompleteDefinition() || sub_rd->isInvalidDecl() ||
            sub_rd->isDependentContext()) {
            intervals.push_back({win_start, win_end});
            return;
        }
        if (const auto* sub_cxx = dyn_cast<CXXRecordDecl>(sub_rd);
            sub_cxx && sub_cxx->isEmpty()) {
            return;
        }
        if (count == 1) {
            collect_record_value_bits(context, sub_rd, base_bit, win_start, win_end, intervals,
                                      depth + 1);
            return;
        }

        const uint64_t elem_bits = context.getTypeSize(elem);
        if (elem_bits == 0) return;
        const uint64_t first_elem = (win_start - base_bit) / elem_bits;
        const uint64_t last_elem =
            std::min<uint64_t>(count - 1, (win_end - 1 - base_bit) / elem_bits);
        if (first_elem > last_elem) return;

        if (first_elem == last_elem) {
            const uint64_t elem_base = base_bit + first_elem * elem_bits;
            collect_record_value_bits(context, sub_rd, elem_base, win_start, win_end, intervals,
                                      depth + 1);
            return;
        }
        if (last_elem == first_elem + 1) {
            const uint64_t elem0_base = base_bit + first_elem * elem_bits;
            const uint64_t elem1_base = base_bit + last_elem * elem_bits;
            collect_record_value_bits(context, sub_rd, elem0_base, win_start, win_end, intervals,
                                      depth + 1);
            collect_record_value_bits(context, sub_rd, elem1_base, win_start, win_end, intervals,
                                      depth + 1);
            return;
        }

        // At least one complete interior element [first_elem + 1, last_elem) lies strictly
        // inside [win_start, win_end). Evaluate one element in O(1): if it is padding-free,
        // the whole overlapped window is covered; otherwise an interior element's padding is
        // guaranteed to be uncovered.
        llvm::SmallVector<BitInterval, 16> elem_intervals;
        collect_record_value_bits(context, sub_rd, 0, 0, elem_bits, elem_intervals, depth + 1);
        normalize_bit_intervals(elem_intervals);
        if (intervals_cover_range(elem_intervals, 0, elem_bits)) {
            intervals.push_back({win_start, win_end});
        }
        return;
    }

    auto emit_clamped_bits = [&](uint64_t start_bit, uint64_t bit_len, uint64_t wstart,
                                 uint64_t wend, llvm::SmallVectorImpl<BitInterval>& out) {
        if (bit_len == 0 || wstart >= wend) return;
        const uint64_t end_bit =
            (start_bit <= max_u64 - bit_len) ? (start_bit + bit_len) : max_u64;
        const uint64_t s = std::max(start_bit, wstart);
        const uint64_t e = std::min(end_bit, wend);
        if (s < e) {
            out.push_back({s, e});
        }
    };

    auto emit_scalar_value_bits = [&](uint64_t ebase, uint64_t storage_bits, uint64_t value_bits,
                                      uint64_t wstart, uint64_t wend,
                                      llvm::SmallVectorImpl<BitInterval>& out) {
        if (storage_bits == 0 || value_bits == 0 || wstart >= wend) return;
        if (value_bits >= storage_bits) {
            emit_clamped_bits(ebase, storage_bits, wstart, wend, out);
            return;
        }
        const uint64_t pad_prefix =
            context.getTargetInfo().isBigEndian() ? (storage_bits - value_bits) : 0;
        if (ebase > max_u64 - pad_prefix) return;
        emit_clamped_bits(ebase + pad_prefix, value_bits, wstart, wend, out);
    };

    auto collect_elem_value_bits = [&](uint64_t ebase, uint64_t elem_bits, uint64_t wstart,
                                       uint64_t wend,
                                       llvm::SmallVectorImpl<BitInterval>& out) {
        if (wstart >= wend || elem_bits == 0) return;
        if (elem->isRealFloatingType()) {
            const uint64_t value_bits =
                llvm::APFloat::semanticsSizeInBits(context.getFloatTypeSemantics(elem));
            emit_scalar_value_bits(ebase, elem_bits, value_bits, wstart, wend, out);
            return;
        }
        if (const auto* ct = elem->getAs<ComplexType>()) {
            if (depth > 16) {
                emit_clamped_bits(ebase, elem_bits, wstart, wend, out);
                return;
            }
            const QualType part_ty = ct->getElementType().getCanonicalType().getUnqualifiedType();
            const uint64_t part_bits = context.getTypeSize(part_ty);
            if (part_bits == 0) return;
            collect_type_value_bits(context, part_ty, ebase, wstart, wend, out, depth + 1);
            if (ebase <= max_u64 - part_bits) {
                collect_type_value_bits(context, part_ty, ebase + part_bits, wstart, wend, out,
                                        depth + 1);
            }
            return;
        }
        if (const auto* bit_int = elem->getAs<BitIntType>()) {
            emit_scalar_value_bits(ebase, elem_bits, bit_int->getNumBits(), wstart, wend, out);
            return;
        }
        if (const auto* et = elem->getAs<EnumType>()) {
            if (const EnumDecl* ed = et->getDecl(); ed && !ed->getIntegerType().isNull()) {
                const QualType underlying =
                    ed->getIntegerType().getCanonicalType().getUnqualifiedType();
                if (const auto* bit_int = underlying->getAs<BitIntType>()) {
                    emit_scalar_value_bits(ebase, elem_bits, bit_int->getNumBits(), wstart, wend,
                                           out);
                    return;
                }
            }
        }
        auto packed_lane_value_bits = [&](QualType lane_ty) -> uint64_t {
            if (lane_ty.isNull()) return 0;
            lane_ty = lane_ty.getCanonicalType().getUnqualifiedType();
            if (lane_ty->isIncompleteType() || lane_ty->isDependentType()) return 0;
            if (lane_ty->isBooleanType()) return 1;
            if (lane_ty->isRealFloatingType()) {
                return llvm::APFloat::semanticsSizeInBits(context.getFloatTypeSemantics(lane_ty));
            }
            if (const auto* bit_int = lane_ty->getAs<BitIntType>()) {
                return bit_int->getNumBits();
            }
            return context.getTypeSize(lane_ty);
        };
        if (const auto* vt = elem->getAs<VectorType>()) {
            const uint64_t num_elems = vt->getNumElements();
            const uint64_t lane_bits = packed_lane_value_bits(vt->getElementType());
            if (num_elems == 0 || lane_bits == 0) return;
            const uint64_t value_bits =
                (num_elems <= max_u64 / lane_bits) ? (num_elems * lane_bits) : elem_bits;
            emit_clamped_bits(ebase, std::min(value_bits, elem_bits), wstart, wend, out);
            return;
        }
        if (const auto* mt = elem->getAs<ConstantMatrixType>()) {
            const uint64_t rows = mt->getNumRows();
            const uint64_t cols = mt->getNumColumns();
            const uint64_t lane_bits = packed_lane_value_bits(mt->getElementType());
            if (rows == 0 || cols == 0 || lane_bits == 0) return;
            uint64_t value_bits = elem_bits;
            if (rows <= max_u64 / cols) {
                const uint64_t num_elems = rows * cols;
                if (num_elems <= max_u64 / lane_bits) {
                    value_bits = num_elems * lane_bits;
                }
            }
            emit_clamped_bits(ebase, std::min(value_bits, elem_bits), wstart, wend, out);
            return;
        }
        emit_clamped_bits(ebase, elem_bits, wstart, wend, out);
    };

    const uint64_t elem_bits = context.getTypeSize(elem);
    if (elem_bits == 0) return;
    if (count == 1) {
        collect_elem_value_bits(base_bit, elem_bits, win_start, win_end, intervals);
        return;
    }

    const uint64_t first_elem = (win_start - base_bit) / elem_bits;
    const uint64_t last_elem =
        std::min<uint64_t>(count - 1, (win_end - 1 - base_bit) / elem_bits);
    if (first_elem > last_elem) return;

    if (first_elem == last_elem) {
        const uint64_t elem_base = base_bit + first_elem * elem_bits;
        collect_elem_value_bits(elem_base, elem_bits, win_start, win_end, intervals);
        return;
    }
    if (last_elem == first_elem + 1) {
        const uint64_t elem0_base = base_bit + first_elem * elem_bits;
        const uint64_t elem1_base = base_bit + last_elem * elem_bits;
        collect_elem_value_bits(elem0_base, elem_bits, win_start, win_end, intervals);
        collect_elem_value_bits(elem1_base, elem_bits, win_start, win_end, intervals);
        return;
    }

    llvm::SmallVector<BitInterval, 8> elem_intervals;
    collect_elem_value_bits(0, elem_bits, 0, elem_bits, elem_intervals);
    normalize_bit_intervals(elem_intervals);
    if (intervals_cover_range(elem_intervals, 0, elem_bits)) {
        intervals.push_back({win_start, win_end});
    }
}

void collect_field_value_bits(ASTContext& context,
                              const FieldDecl* f,
                              uint64_t foff,
                              uint64_t req_start_bit,
                              uint64_t req_end_bit,
                              llvm::SmallVectorImpl<BitInterval>& intervals,
                              unsigned depth) {
    if (req_start_bit >= req_end_bit) return;
    if (f->isBitField()) {
        const uint64_t bw = f->getBitWidthValue();
        if (bw > 0) {
            const uint64_t max_u64 = std::numeric_limits<uint64_t>::max();
            const uint64_t f_end = (foff <= max_u64 - bw) ? (foff + bw) : max_u64;
            const uint64_t s = std::max(foff, req_start_bit);
            const uint64_t e = std::min(f_end, req_end_bit);
            if (s < e) {
                intervals.push_back({s, e});
            }
        }
        return;
    }

    collect_type_value_bits(context, f->getType(), foff, req_start_bit, req_end_bit, intervals,
                            depth);
}

void collect_record_value_bits(ASTContext& context,
                               const RecordDecl* rd,
                               uint64_t base_bit,
                               uint64_t req_start_bit,
                               uint64_t req_end_bit,
                               llvm::SmallVectorImpl<BitInterval>& intervals,
                               unsigned depth,
                               bool is_most_derived) {
    if (req_start_bit >= req_end_bit || !rd) return;
    rd = rd->getDefinition();
    if (!rd || !rd->isCompleteDefinition() || rd->isInvalidDecl() || rd->isDependentContext()) {
        return;
    }

    const ASTRecordLayout& layout = context.getASTRecordLayout(rd);
    const auto* cxx = dyn_cast<CXXRecordDecl>(rd);
    const CharUnits obj_size =
        (!is_most_derived && cxx) ? layout.getNonVirtualSize() : layout.getSize();
    if (obj_size <= CharUnits::Zero()) return;
    const uint64_t total_bits = static_cast<uint64_t>(context.toBits(obj_size));
    if (total_bits == 0) return;

    const uint64_t max_u64 = std::numeric_limits<uint64_t>::max();
    const uint64_t obj_end_bit =
        (base_bit <= max_u64 - total_bits) ? (base_bit + total_bits) : max_u64;
    const uint64_t win_start = std::max(base_bit, req_start_bit);
    const uint64_t win_end = std::min(obj_end_bit, req_end_bit);
    if (win_start >= win_end) return;

    if (depth > 16) {
        intervals.push_back({win_start, win_end});
        return;
    }

    if (rd->isUnion()) {
        if (rd->field_empty()) return;
        bool has_member = false;
        llvm::SmallVector<BitInterval, 16> common;
        llvm::SmallVector<BitInterval, 16> next_common;
        for (const FieldDecl* f : rd->fields()) {
            if (f->isUnnamedBitField()) continue;
            if (!f->isBitField()) {
                const QualType ft = f->getType().getCanonicalType();
                if (ft->isIncompleteType() || ft->isDependentType()) continue;
            }
            llvm::SmallVector<BitInterval, 16> member_intervals;
            const uint64_t foff_rel = layout.getFieldOffset(f->getFieldIndex());
            if (base_bit > max_u64 - foff_rel) continue;
            const uint64_t foff = base_bit + foff_rel;
            collect_field_value_bits(context, f, foff, win_start, win_end, member_intervals, depth);
            normalize_bit_intervals(member_intervals);
            if (!has_member) {
                has_member = true;
                common = std::move(member_intervals);
            } else {
                intersect_bit_intervals(common, member_intervals, next_common);
                common.swap(next_common);
            }
            if (common.empty()) break;
        }
        if (has_member) {
            intervals.append(common.begin(), common.end());
        }
        return;
    }

    if (cxx) {
        if (cxx->isEmpty()) return;
        const uint64_t ptr_bits = context.getTypeSize(context.VoidPtrTy);
        // Under the Itanium ABI, a class with a primary virtual base still carries a vtable
        // pointer at offset 0 of its subobject even when that virtual base is placed elsewhere in
        // a more-derived object (lost-primary secondary vptr).
        if (layout.hasOwnVFPtr() || (layout.getPrimaryBase() && layout.isPrimaryBaseVirtual())) {
            const uint64_t vptr_end =
                (base_bit <= max_u64 - ptr_bits) ? (base_bit + ptr_bits) : max_u64;
            const uint64_t s = std::max(base_bit, win_start);
            const uint64_t e = std::min(vptr_end, win_end);
            if (s < e) {
                intervals.push_back({s, e});
            }
        }
        if (layout.hasOwnVBPtr()) {
            const CharUnits vbptr_off = layout.getVBPtrOffset();
            if (!vbptr_off.isNegative()) {
                const uint64_t vbptr_off_bits = static_cast<uint64_t>(context.toBits(vbptr_off));
                if (base_bit <= max_u64 - vbptr_off_bits) {
                    const uint64_t vbptr_start = base_bit + vbptr_off_bits;
                    const uint64_t vbptr_end =
                        (vbptr_start <= max_u64 - ptr_bits) ? (vbptr_start + ptr_bits) : max_u64;
                    const uint64_t s = std::max(vbptr_start, win_start);
                    const uint64_t e = std::min(vbptr_end, win_end);
                    if (s < e) {
                        intervals.push_back({s, e});
                    }
                }
            }
        }
        // Traverse non-virtual base subobjects relative to this subobject; virtual bases are
        // resolved once from the most-derived object's layout below.
        for (const CXXBaseSpecifier& base : cxx->bases()) {
            if (base.isVirtual()) continue;
            const CXXRecordDecl* base_rd = base.getType()->getAsCXXRecordDecl();
            if (!base_rd) continue;
            base_rd = base_rd->getDefinition();
            if (!base_rd || !base_rd->isCompleteDefinition() || base_rd->isInvalidDecl() ||
                base_rd->isDependentContext() || base_rd->isEmpty()) {
                continue;
            }
            const CharUnits boff = layout.getBaseClassOffset(base_rd);
            if (boff.isNegative()) continue;
            const uint64_t boff_bits = static_cast<uint64_t>(context.toBits(boff));
            if (base_bit > max_u64 - boff_bits) continue;
            const uint64_t base_bits = base_bit + boff_bits;
            collect_record_value_bits(context, base_rd, base_bits, win_start, win_end, intervals,
                                      depth + 1, /*is_most_derived=*/false);
        }
        if (is_most_derived) {
            llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_vbases;
            const auto& vbase_offsets = layout.getVBaseOffsetsMap();
            for (const CXXBaseSpecifier& vbase : cxx->vbases()) {
                const CXXRecordDecl* vbase_rd = vbase.getType()->getAsCXXRecordDecl();
                if (!vbase_rd) continue;
                vbase_rd = vbase_rd->getDefinition();
                if (!vbase_rd || !vbase_rd->isCompleteDefinition() || vbase_rd->isInvalidDecl() ||
                    vbase_rd->isDependentContext() || vbase_rd->isEmpty()) {
                    continue;
                }
                if (!visited_vbases.insert(vbase_rd).second) continue;
                const auto it = vbase_offsets.find(vbase_rd);
                if (it == vbase_offsets.end()) continue;
                const CharUnits voff = it->second.VBaseOffset;
                if (voff.isNegative()) continue;
                const uint64_t voff_bits = static_cast<uint64_t>(context.toBits(voff));
                if (base_bit > max_u64 - voff_bits) continue;
                const uint64_t vbase_bits = base_bit + voff_bits;
                collect_record_value_bits(context, vbase_rd, vbase_bits, win_start, win_end,
                                          intervals, depth + 1, /*is_most_derived=*/false);
            }
        }
    }

    for (const FieldDecl* f : rd->fields()) {
        if (f->isUnnamedBitField()) continue;
        const uint64_t foff_rel = layout.getFieldOffset(f->getFieldIndex());
        if (base_bit > max_u64 - foff_rel) continue;
        const uint64_t foff = base_bit + foff_rel;
        collect_field_value_bits(context, f, foff, win_start, win_end, intervals, depth);
    }
}

struct RawByteRecordAccess {
    QualType elem_ty;
    uint64_t byte_offset = 0;
    uint64_t elem_count = 1;
    bool out_of_bounds = false;
};

bool record_has_padding_in_range(ASTContext& context,
                                 const RawByteRecordAccess& access,
                                 std::optional<uint64_t> length_bytes) {
    if (access.elem_ty.isNull()) return false;
    const QualType elem_ty = access.elem_ty.getCanonicalType().getUnqualifiedType();
    if (elem_ty->isIncompleteType() || elem_ty->isDependentType()) return false;

    const RecordDecl* rd = elem_ty->getAsRecordDecl();
    uint64_t elem_bits = 0;
    if (rd) {
        rd = rd->getDefinition();
        if (!rd || !rd->isCompleteDefinition() || rd->isInvalidDecl() ||
            rd->isDependentContext()) {
            return false;
        }
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd); cxx && cxx->isEmpty()) {
            return false;
        }
        if (rd->isUnion() && rd->field_empty()) {
            return false;
        }
        const ASTRecordLayout& layout = context.getASTRecordLayout(rd);
        elem_bits = static_cast<uint64_t>(context.toBits(layout.getSize()));
    } else {
        elem_bits = context.getTypeSize(elem_ty);
    }
    if (elem_bits == 0) return false;

    if (length_bytes && *length_bytes == 0) {
        return false;
    }

    auto range_covered_in_record = [&](uint64_t req_start, uint64_t req_end) -> bool {
        llvm::SmallVector<BitInterval, 32> intervals;
        if (rd) {
            collect_record_value_bits(context, rd, 0, req_start, req_end, intervals);
        } else {
            collect_type_value_bits(context, elem_ty, 0, req_start, req_end, intervals, 0);
        }
        normalize_bit_intervals(intervals);
        return intervals_cover_range(intervals, req_start, req_end);
    };

    if (access.out_of_bounds || !length_bytes || access.elem_count == 0) {
        return !range_covered_in_record(0, elem_bits);
    }

    const uint64_t char_width = context.getCharWidth();
    if (char_width == 0) return !range_covered_in_record(0, elem_bits);
    const uint64_t max_u64 = std::numeric_limits<uint64_t>::max();
    if (access.byte_offset > max_u64 / char_width || *length_bytes > max_u64 / char_width) {
        return !range_covered_in_record(0, elem_bits);
    }
    const uint64_t start_bit = access.byte_offset * char_width;
    const uint64_t len_bits = (*length_bytes) * char_width;
    if (start_bit > max_u64 - len_bits) {
        return !range_covered_in_record(0, elem_bits);
    }
    const uint64_t end_bit = start_bit + len_bits;
    if (access.elem_count <= max_u64 / elem_bits) {
        const uint64_t total_bits = access.elem_count * elem_bits;
        if (end_bit > total_bits) {
            return !range_covered_in_record(0, elem_bits);
        }
    }

    const uint64_t first_elem = start_bit / elem_bits;
    const uint64_t last_elem = (end_bit - 1) / elem_bits;
    const uint64_t first_off = start_bit % elem_bits;
    const uint64_t last_end = ((end_bit - 1) % elem_bits) + 1;

    if (first_elem == last_elem) {
        return !range_covered_in_record(first_off, last_end);
    }
    if (last_elem == first_elem + 1) {
        return !range_covered_in_record(first_off, elem_bits) ||
               !range_covered_in_record(0, last_end);
    }
    // Spans at least one complete intermediate top-level element: safe iff the record is
    // completely padding-free.
    return !range_covered_in_record(0, elem_bits);
}

bool is_single_byte_type(ASTContext& context, QualType qt) {
    if (qt.isNull()) return false;
    const QualType p = qt.getCanonicalType().getUnqualifiedType();
    if (p->isVoidType() || p->isIncompleteType() || p->isDependentType()) return false;
    bool is_byte = p->isCharType();
    if (!is_byte) {
        if (const auto* ed = p->getAsEnumDecl()) {
            is_byte = (ed->getName() == "byte" && ed->isInStdNamespace());
        }
    }
    if (!is_byte) return false;
    return context.getTypeSizeInChars(p).getQuantity() == 1;
}

bool is_single_byte_ptr_type(ASTContext& context, QualType qt) {
    if (qt.isNull()) return false;
    qt = qt.getCanonicalType();
    if (!qt->isPointerType()) return false;
    return is_single_byte_type(context, qt->getPointeeType());
}

struct RecordArrayTypeInfo {
    QualType elem_ty;
    uint64_t elem_count = 0;
    bool is_array = false;
};

RecordArrayTypeInfo decompose_record_array_type(ASTContext& context, QualType qt) {
    if (qt.isNull() || qt->isDependentType()) return {};
    qt = qt.getCanonicalType().getUnqualifiedType();
    uint64_t total_count = 1;
    bool saw_array = false;
    unsigned depth = 0;
    while (depth++ < 16) {
        if (const auto* arr = context.getAsConstantArrayType(qt)) {
            const uint64_t n = arr->getZExtSize();
            if (n == 0) return {};
            if (total_count > std::numeric_limits<uint64_t>::max() / n) return {};
            total_count *= n;
            saw_array = true;
            qt = arr->getElementType().getCanonicalType().getUnqualifiedType();
            continue;
        }
        QualType std_elem;
        uint64_t std_n = 0;
        if (decompose_std_array(context, qt, std_elem, std_n)) {
            if (total_count > std::numeric_limits<uint64_t>::max() / std_n) return {};
            total_count *= std_n;
            saw_array = true;
            qt = std_elem.getUnqualifiedType();
            continue;
        }
        break;
    }
    if (qt->getAsRecordDecl() || qt->isVectorType() || qt->isConstantMatrixType()) {
        return {qt, total_count, saw_array};
    }
    return {};
}

RawByteRecordAccess make_raw_byte_record_access(QualType elem_ty,
                                                __int128 signed_offset,
                                                uint64_t elem_count,
                                                bool offset_overflow) {
    if (elem_ty.isNull()) return {};
    if (offset_overflow || signed_offset < 0 ||
        signed_offset > static_cast<__int128>(std::numeric_limits<uint64_t>::max())) {
        return {elem_ty, 0, elem_count, /*out_of_bounds=*/true};
    }
    return {elem_ty, static_cast<uint64_t>(signed_offset), elem_count, /*out_of_bounds=*/false};
}

RawByteRecordAccess unwrap_raw_byte_ptr_to_record(ASTContext& context, const Expr* arg) {
    if (!arg) return {};
    const Expr* cur = arg->IgnoreParens();
    __int128 signed_offset = 0;
    bool offset_overflow = false;
    RawByteRecordAccess fallback;
    bool fallback_is_known_extent = false;
    llvm::SmallPtrSet<const VarDecl*, 8> followed_vars;

    auto add_scaled_offset = [&](const llvm::APSInt& val, uint64_t stride, bool is_sub) -> bool {
        if (stride == 0) return false;
        const bool fits_64 =
            val.isUnsigned() ? (val.getActiveBits() <= 64) : (val.getSignificantBits() <= 64);
        if (!fits_64) {
            offset_overflow = true;
            return true;
        }
        const __int128 idx = val.isUnsigned() ? static_cast<__int128>(val.getZExtValue())
                                              : static_cast<__int128>(val.getSExtValue());
        const __int128 max128 = static_cast<__int128>((~static_cast<unsigned __int128>(0)) >> 1);
        const __int128 min128 = -max128 - 1;
        const __int128 s = static_cast<__int128>(stride);
        if (idx > max128 / s || idx < min128 / s) {
            offset_overflow = true;
            return true;
        }
        const __int128 delta = idx * s;
        if (is_sub) {
            if ((delta > 0 && signed_offset < min128 + delta) ||
                (delta < 0 && signed_offset > max128 + delta)) {
                offset_overflow = true;
                return true;
            }
            signed_offset -= delta;
        } else {
            if ((delta > 0 && signed_offset > max128 - delta) ||
                (delta < 0 && signed_offset < min128 - delta)) {
                offset_overflow = true;
                return true;
            }
            signed_offset += delta;
        }
        return true;
    };

    auto record_candidate = [&](const RecordArrayTypeInfo& info, bool is_concrete_obj) {
        if (info.elem_ty.isNull()) return;
        if (fallback.elem_ty.isNull()) {
            fallback = make_raw_byte_record_access(info.elem_ty, signed_offset, info.elem_count,
                                                   offset_overflow);
            fallback_is_known_extent = is_concrete_obj;
            return;
        }
        if (info.elem_ty != fallback.elem_ty) {
            return;
        }
        if (info.elem_count > fallback.elem_count ||
            (is_concrete_obj && !fallback_is_known_extent)) {
            fallback = make_raw_byte_record_access(info.elem_ty, signed_offset, info.elem_count,
                                                   offset_overflow);
            if (is_concrete_obj) {
                fallback_is_known_extent = true;
            }
        }
    };

    auto ptr_stride_for_arithmetic = [&](QualType ptr_ty) -> uint64_t {
        if (ptr_ty.isNull()) return 0;
        ptr_ty = ptr_ty.getCanonicalType();
        if (!ptr_ty->isPointerType()) return 0;
        if (is_single_byte_ptr_type(context, ptr_ty)) return 1;
        const QualType pointee = ptr_ty->getPointeeType().getCanonicalType().getUnqualifiedType();
        if (pointee->isVoidType() || pointee->isIncompleteType() || pointee->isDependentType()) {
            return 0;
        }
        if (!decompose_record_array_type(context, pointee).elem_ty.isNull()) {
            return static_cast<uint64_t>(context.getTypeSizeInChars(pointee).getQuantity());
        }
        return 0;
    };

    unsigned depth = 0;
    while (cur && depth++ < 32) {
        const QualType qt = cur->getType().getCanonicalType();
        if (qt->isPointerType()) {
            const QualType pointee = qt->getPointeeType().getCanonicalType();
            const RecordArrayTypeInfo info = decompose_record_array_type(context, pointee);
            if (!info.elem_ty.isNull()) {
                record_candidate(info, /*is_concrete_obj=*/false);
            }
        } else {
            const RecordArrayTypeInfo info = decompose_record_array_type(context, qt);
            if (!info.elem_ty.isNull()) {
                const bool is_concrete_obj = !isa<ArraySubscriptExpr>(cur) &&
                                             !isa<UnaryOperator>(cur) &&
                                             !isa<CXXOperatorCallExpr>(cur) &&
                                             !isa<CallExpr>(cur) &&
                                             !isa<CastExpr>(cur) &&
                                             !isa<ExprWithCleanups>(cur) &&
                                             !isa<MaterializeTemporaryExpr>(cur);
                record_candidate(info, is_concrete_obj);
            }
        }

        if (const auto* bop = dyn_cast<BinaryOperator>(cur)) {
            const BinaryOperatorKind op = bop->getOpcode();
            if (op == BO_Add || op == BO_Sub) {
                const Expr* ptr_op = nullptr;
                const Expr* int_op = nullptr;
                uint64_t stride = 0;
                if (bop->getRHS()->getType()->isIntegerType()) {
                    stride = ptr_stride_for_arithmetic(bop->getLHS()->getType());
                    if (stride > 0) {
                        ptr_op = bop->getLHS();
                        int_op = bop->getRHS();
                    }
                }
                if (!ptr_op && op == BO_Add && bop->getLHS()->getType()->isIntegerType()) {
                    stride = ptr_stride_for_arithmetic(bop->getRHS()->getType());
                    if (stride > 0) {
                        ptr_op = bop->getRHS();
                        int_op = bop->getLHS();
                    }
                }
                if (ptr_op && int_op && !int_op->isValueDependent() &&
                    !int_op->isTypeDependent()) {
                    if (const auto val = int_op->getIntegerConstantExpr(context)) {
                        if (add_scaled_offset(*val, stride, op == BO_Sub)) {
                            cur = ptr_op->IgnoreParens();
                            continue;
                        }
                    }
                }
            }
            break;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(cur)) {
            const Expr* base = ase->getBase();
            const Expr* idx_expr = ase->getIdx();
            const QualType elem_ty = ase->getType().getCanonicalType();
            if (base && idx_expr && !idx_expr->isValueDependent() && !idx_expr->isTypeDependent() &&
                !elem_ty->isIncompleteType() && !elem_ty->isDependentType() &&
                (is_single_byte_type(context, elem_ty) ||
                 !decompose_record_array_type(context, elem_ty).elem_ty.isNull())) {
                const uint64_t stride =
                    static_cast<uint64_t>(context.getTypeSizeInChars(elem_ty).getQuantity());
                if (const auto val = idx_expr->getIntegerConstantExpr(context)) {
                    if (add_scaled_offset(*val, stride, /*is_sub=*/false)) {
                        cur = base->IgnoreParens();
                        continue;
                    }
                }
            }
            break;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(cur)) {
            if (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref) {
                cur = uo->getSubExpr()->IgnoreParens();
                continue;
            }
            break;
        }

        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(cur)) {
            if (op->getOperator() == OO_Subscript && op->getNumArgs() == 2) {
                const Expr* base = op->getArg(0);
                const Expr* idx_expr = op->getArg(1);
                QualType std_elem;
                uint64_t std_n = 0;
                if (base && idx_expr && !idx_expr->isValueDependent() &&
                    !idx_expr->isTypeDependent() &&
                    decompose_std_array(context, base->getType(), std_elem, std_n)) {
                    const uint64_t stride =
                        static_cast<uint64_t>(context.getTypeSizeInChars(std_elem).getQuantity());
                    if (const auto val = idx_expr->getIntegerConstantExpr(context)) {
                        if (add_scaled_offset(*val, stride, /*is_sub=*/false)) {
                            cur = base->IgnoreParens();
                            continue;
                        }
                    }
                }
            }
            break;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(cur)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (md && md->getIdentifier() && obj) {
                QualType obj_ty = obj->getType().getCanonicalType();
                if (obj_ty->isPointerType()) {
                    obj_ty = obj_ty->getPointeeType().getCanonicalType();
                }
                QualType std_elem;
                uint64_t std_n = 0;
                if (decompose_std_array(context, obj_ty, std_elem, std_n)) {
                    const llvm::StringRef name = md->getName();
                    if ((name == "data" || name == "front") && mcall->getNumArgs() == 0) {
                        cur = obj->IgnoreParens();
                        continue;
                    }
                    if (name == "back" && mcall->getNumArgs() == 0 && std_n > 0) {
                        const uint64_t stride = static_cast<uint64_t>(
                            context.getTypeSizeInChars(std_elem).getQuantity());
                        llvm::APSInt last_idx(llvm::APInt(64, std_n - 1), /*isUnsigned=*/true);
                        if (add_scaled_offset(last_idx, stride, /*is_sub=*/false)) {
                            cur = obj->IgnoreParens();
                            continue;
                        }
                    }
                    if (name == "at" && mcall->getNumArgs() == 1) {
                        const Expr* idx_expr = mcall->getArg(0);
                        if (idx_expr && !idx_expr->isValueDependent() &&
                            !idx_expr->isTypeDependent()) {
                            const uint64_t stride = static_cast<uint64_t>(
                                context.getTypeSizeInChars(std_elem).getQuantity());
                            if (const auto val = idx_expr->getIntegerConstantExpr(context)) {
                                if (add_scaled_offset(*val, stride, /*is_sub=*/false)) {
                                    cur = obj->IgnoreParens();
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
            break;
        }

        if (const auto* call = dyn_cast<CallExpr>(cur)) {
            if (const FunctionDecl* callee = call->getDirectCallee();
                callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                call->getNumArgs() == 1) {
                const llvm::StringRef name = callee->getName();
                const Expr* sub = call->getArg(0);
                if (name == "addressof") {
                    cur = sub->IgnoreParens();
                    continue;
                }
                if (name == "data" && sub &&
                    decompose_record_array_type(context, sub->getType()).is_array) {
                    cur = sub->IgnoreParens();
                    continue;
                }
                if (name == "bit_cast" && sub && is_raw_byte_or_void_ptr(cur->getType()) &&
                    sub->getType().getCanonicalType()->isPointerType()) {
                    cur = sub->IgnoreParens();
                    continue;
                }
            }
            break;
        }

        if (const auto* bbc = dyn_cast<BuiltinBitCastExpr>(cur)) {
            const Expr* sub = bbc->getSubExpr();
            if (sub && is_raw_byte_or_void_ptr(cur->getType()) &&
                sub->getType().getCanonicalType()->isPointerType()) {
                cur = sub->IgnoreParens();
                continue;
            }
            break;
        }

        if (const auto* cast = dyn_cast<CastExpr>(cur)) {
            const CastKind ck = cast->getCastKind();
            if (is_raw_byte_or_void_ptr(cur->getType()) || ck == CK_NoOp ||
                ck == CK_LValueToRValue || ck == CK_ArrayToPointerDecay) {
                cur = cast->getSubExpr()->IgnoreParens();
                continue;
            }
            break;
        }
        if (const auto* clean = dyn_cast<ExprWithCleanups>(cur)) {
            cur = clean->getSubExpr()->IgnoreParens();
            continue;
        }
        if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(cur)) {
            cur = mte->getSubExpr()->IgnoreParens();
            continue;
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl()); vd && !isa<ParmVarDecl>(vd)) {
                const QualType vty = vd->getType().getCanonicalType();
                const bool followable_ptr =
                    vty->isPointerType() && vty.isConstQualified() && !vty.isVolatileQualified() &&
                    (is_raw_byte_or_void_ptr(vty) ||
                     !decompose_record_array_type(context, vty->getPointeeType()).elem_ty.isNull());
                if (vd->hasInit() && followable_ptr && followed_vars.insert(vd).second) {
                    cur = vd->getInit()->IgnoreParens();
                    continue;
                }
            }
        }
        break;
    }
    return fallback;
}

std::optional<uint64_t> eval_nonneg_const_u64(ASTContext& context, const Expr* expr) {
    if (!expr || expr->isValueDependent() || expr->isTypeDependent()) return std::nullopt;
    const auto val = expr->getIntegerConstantExpr(context);
    if (!val) return std::nullopt;
    if (val->isNegative()) return std::nullopt;
    if (val->getActiveBits() > 64) return std::nullopt;
    return val->getZExtValue();
}

std::optional<uint64_t> eval_raw_byte_op_length(ASTContext& context,
                                                llvm::StringRef name,
                                                const CallExpr* call) {
    if (name == "fwrite") {
        if (call->getNumArgs() < 3) return std::nullopt;
        const auto sz = eval_nonneg_const_u64(context, call->getArg(1));
        const auto cnt = eval_nonneg_const_u64(context, call->getArg(2));
        if ((sz && *sz == 0) || (cnt && *cnt == 0)) return uint64_t{0};
        if (!sz || !cnt) return std::nullopt;
        if (*sz > std::numeric_limits<uint64_t>::max() / *cnt) {
            return std::nullopt;
        }
        return (*sz) * (*cnt);
    }
    if (call->getNumArgs() < 3) return std::nullopt;
    return eval_nonneg_const_u64(context, call->getArg(2));
}

// ============================================================================
// Unified Incremental Extra-Safety Visitor
// ============================================================================

class ExtraSafetyGateVisitor : public RecursiveASTVisitor<ExtraSafetyGateVisitor> {
    ASTContext& context;
    std::string checkout;
    llvm::DenseSet<std::pair<unsigned, unsigned>> reported;
    llvm::DenseSet<const FunctionDecl*> analyzed_functions;
    llvm::DenseSet<const Decl*> visited_lambda_specs;
    llvm::DenseMap<const CXXRecordDecl*, bool> optional_cache;
    llvm::DenseMap<const CXXRecordDecl*, bool> callable_cache;
    llvm::DenseMap<const CXXRecordDecl*, bool> mutating_dtor_cache;
    llvm::DenseMap<std::pair<const FunctionDecl*, unsigned>, bool> std_delegated_op_pure_cache;
    bool tu_has_replacement_global_new = false;
    bool tu_has_replacement_global_array_new = false;
    bool tu_has_replacement_global_delete = false;
    bool tu_has_replacement_global_array_delete = false;
    struct UserComparisonOp {
        OverloadedOperatorKind op = OO_None;
        const FunctionDecl* fn = nullptr;
        const FunctionTemplateDecl* ftd = nullptr;
        const CXXRecordDecl* friend_class = nullptr;
    };
    llvm::SmallVector<UserComparisonOp, 32> tu_user_cmp_ops;
    bool scanned_tu_user_cmp_ops = false;
    struct StdCustomSwapDecl {
        const FunctionDecl* fn = nullptr;
        const FunctionTemplateDecl* ftd = nullptr;
        bool is_explicit_spec = false;
    };
    llvm::SmallVector<StdCustomSwapDecl, 8> tu_std_custom_swaps;
    bool scanned_tu_std_custom_swaps = false;
    const FunctionDecl* current_opt_fn = nullptr;
    const llvm::DenseMap<const Type*, llvm::SmallVector<uint64_t, 8>>*
        current_opt_accessed_indices = nullptr;
    unsigned opt_default_expr_depth = 0;
    SourceLocation opt_diag_loc_override;
    SourceRange opt_diag_range_override;
    unsigned unevaluated_depth = 0;

    struct UnevaluatedScope {
        unsigned& depth;
        explicit UnevaluatedScope(unsigned& depth) : depth(depth) { ++depth; }
        ~UnevaluatedScope() { --depth; }
        UnevaluatedScope(const UnevaluatedScope&) = delete;
        UnevaluatedScope& operator=(const UnevaluatedScope&) = delete;
    };

    struct EvaluatedScope {
        unsigned& depth;
        unsigned prev;
        explicit EvaluatedScope(unsigned& depth) : depth(depth), prev(depth) { depth = 0; }
        ~EvaluatedScope() { depth = prev; }
        EvaluatedScope(const EvaluatedScope&) = delete;
        EvaluatedScope& operator=(const EvaluatedScope&) = delete;
    };

    void report(SourceLocation loc, SourceRange range, DiagKind kind, llvm::StringRef message) {
        if (unevaluated_depth > 0 || loc.isInvalid()) return;
        const auto& sm = context.getSourceManager();
        const SourceLocation exp_loc = sm.getExpansionLoc(loc);
        if (!safecpp_plugin::is_in_scope(context, checkout, exp_loc)) return;
        if (!reported.insert({exp_loc.getRawEncoding(), static_cast<unsigned>(kind)}).second) {
            return;
        }
        const CharSourceRange exp_range =
            range.isValid() ? sm.getExpansionRange(range) : CharSourceRange();
        warnings.report(context, exp_loc, message, exp_range);
    }

    // --- Check 4 helper ---
    void check_scanf_format_arg(const CallExpr* call, unsigned arg_idx) {
        if (arg_idx >= call->getNumArgs()) return;
        const Expr* fmt_arg = call->getArg(arg_idx);
        if (!fmt_arg || fmt_arg->isTypeDependent() || fmt_arg->isValueDependent()) return;

        llvm::SmallVector<ResolvedFormatLiteral, 4> literals;
        llvm::SmallPtrSet<const VarDecl*, 8> active_vars;
        collect_format_literals(
            context, fmt_arg, literals, /*offset=*/0, /*depth=*/0, active_vars);

        for (const ResolvedFormatLiteral& resolved : literals) {
            const StringLiteral* lit = resolved.literal;
            if (!lit || lit->getCharByteWidth() != 1) continue;
            if (resolved.offset < 0) continue;
            const llvm::StringRef raw = lit->getString();
            const uint64_t off = static_cast<uint64_t>(resolved.offset);
            if (off > raw.size()) continue;
            llvm::StringRef suffix = raw.drop_front(static_cast<size_t>(off));
            const size_t nul_pos = suffix.find('\0');
            if (nul_pos != llvm::StringRef::npos) {
                suffix = suffix.take_front(nul_pos);
            }
            if (has_unbounded_scanf_specifier(suffix)) {
                report(call->getExprLoc(),
                       call->getSourceRange(),
                       kUnboundedScanf,
                       kWarnUnboundedScanf);
                return;
            }
        }
    }

    // --- Check 8 helpers (optional / expected CFG) ---
    bool record_has_optional_methods(const CXXRecordDecl* def,
                                     bool& has_has_value,
                                     bool& has_deref_or_value) {
        if (!def) return false;
        for (const CXXMethodDecl* m : def->methods()) {
            if (!m) continue;
            const OverloadedOperatorKind ook = m->getOverloadedOperator();
            if (ook == OO_Star || ook == OO_Arrow) {
                has_deref_or_value = true;
            } else if (m->getIdentifier()) {
                const llvm::StringRef name = m->getName();
                if (name == "has_value" && m->getMinRequiredArguments() == 0) {
                    has_has_value = true;
                } else if (name == "value" && m->getMinRequiredArguments() == 0) {
                    has_deref_or_value = true;
                }
            }
        }
        if (has_has_value && has_deref_or_value) return true;
        for (const CXXBaseSpecifier& base : def->bases()) {
            if (const CXXRecordDecl* base_rd = base.getType()->getAsCXXRecordDecl()) {
                if (record_has_optional_methods(base_rd->getDefinition(),
                                                has_has_value,
                                                has_deref_or_value)) {
                    return true;
                }
            }
        }
        return has_has_value && has_deref_or_value;
    }

    bool is_optional_like_record(const CXXRecordDecl* rd) {
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) return false;
        const auto it = optional_cache.find(def);
        if (it != optional_cache.end()) return it->second;
        bool has_has_value = false;
        bool has_deref_or_value = false;
        const bool result = record_has_optional_methods(def, has_has_value, has_deref_or_value);
        optional_cache[def] = result;
        return result;
    }

    bool is_optional_like_type(QualType qt) {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType();
        if (const CXXRecordDecl* rd = qt->getAsCXXRecordDecl()) {
            return is_optional_like_record(rd);
        }
        return false;
    }

    bool is_std_optional_or_expected_record(const CXXRecordDecl* rd) const {
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->getIdentifier()) return false;
        const llvm::StringRef name = def->getName();
        if (def->isInStdNamespace()) {
            if (name != "optional" && name != "expected") return false;
            if (!is_std_non_user_specialized(def)) return false;
            const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
            if (!spec) return false;
            if (const ClassTemplateDecl* tmpl = spec->getSpecializedTemplate()) {
                if (!is_system_header_loc(tmpl->getLocation())) return false;
            }
            return true;
        }
        if (is_in_std_subnamespace(def, "experimental") && name == "optional") {
            const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
            if (!spec) return false;
            if (spec->isExplicitSpecialization()) {
                return is_system_header_loc(spec->getLocation());
            }
            if (const auto* partial = llvm::dyn_cast<ClassTemplatePartialSpecializationDecl*>(
                    spec->getSpecializedTemplateOrPartial())) {
                return is_system_header_loc(partial->getLocation());
            }
            if (const ClassTemplateDecl* tmpl = spec->getSpecializedTemplate()) {
                return is_system_header_loc(tmpl->getLocation());
            }
            return false;
        }
        return false;
    }

    bool is_std_optional_or_expected_type(QualType qt) const {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType();
        if (const CXXRecordDecl* rd = qt->getAsCXXRecordDecl()) {
            return is_std_optional_or_expected_record(rd);
        }
        return false;
    }

    bool is_std_optional_method_on_receiver(QualType recv_ty, const CXXMethodDecl* md) const {
        if (!md || !is_std_optional_or_expected_type(recv_ty)) return false;
        const CXXRecordDecl* parent = md->getParent();
        if (!parent) return false;
        const CXXRecordDecl* pdef = parent->getDefinition();
        if (!pdef) pdef = parent;
        if (!pdef->isInStdNamespace() && !is_in_std_subnamespace(pdef, "experimental")) {
            return false;
        }
        if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(pdef)) {
            if (spec->isExplicitSpecialization()) {
                return is_system_header_loc(spec->getLocation());
            }
            if (const auto* partial = llvm::dyn_cast<ClassTemplatePartialSpecializationDecl*>(
                    spec->getSpecializedTemplateOrPartial())) {
                return is_system_header_loc(partial->getLocation());
            }
            if (const ClassTemplateDecl* tmpl = spec->getSpecializedTemplate()) {
                return is_system_header_loc(tmpl->getLocation());
            }
            return false;
        }
        return is_system_header_loc(pdef->getLocation());
    }

    EngageState default_construct_engagement(QualType qt) const {
        if (!is_std_optional_or_expected_type(qt)) return EngageState::MaybeEmpty;
        return is_std_expected_type(qt) ? EngageState::Engaged : EngageState::Empty;
    }

    bool is_std_nullopt_tag_type(QualType qt) const {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType();
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd || !rd->getIdentifier()) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (def->getName() != "nullopt_t") return false;
        if (!def->isInStdNamespace() && !is_in_std_subnamespace(def, "experimental")) {
            return false;
        }
        return is_system_header_loc(def->getLocation());
    }

    bool is_std_unexpect_or_unexpected_type(QualType qt) const {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType();
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd || !rd->getIdentifier()) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace()) return false;
        const llvm::StringRef name = def->getName();
        if (name == "unexpect_t") {
            return is_system_header_loc(def->getLocation());
        }
        if (name == "unexpected") {
            if (!is_std_non_user_specialized(def)) return false;
            const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
            if (!spec) return false;
            if (const ClassTemplateDecl* tmpl = spec->getSpecializedTemplate()) {
                return is_system_header_loc(tmpl->getLocation());
            }
            return false;
        }
        return false;
    }

    bool is_std_empty_ctor_or_assign_arg(QualType target_opt_ty, QualType arg_ty) const {
        if (is_std_expected_type(target_opt_ty)) {
            return is_std_unexpect_or_unexpected_type(arg_ty);
        }
        return is_std_nullopt_tag_type(arg_ty);
    }

    bool is_trusted_std_comparison_callee(const FunctionDecl* callee,
                                          bool allow_std_detail = false) const {
        if (!callee) return false;
        const bool in_std =
            callee->isInStdNamespace() ||
            is_in_std_subnamespace(callee, "experimental") ||
            (allow_std_detail && is_in_std_subnamespace(callee, "__detail")) ||
            (isa<CXXMethodDecl>(callee) &&
             (cast<CXXMethodDecl>(callee)->getParent()->isInStdNamespace() ||
              is_in_std_subnamespace(cast<CXXMethodDecl>(callee)->getParent(), "experimental")));
        if (!in_std) return false;
        if (!is_system_header_loc(callee->getLocation())) return false;
        for (const FunctionDecl* rd : callee->redecls()) {
            if (rd && !is_system_header_loc(rd->getLocation())) return false;
        }
        if (const FunctionTemplateDecl* ftd = callee->getPrimaryTemplate()) {
            if (!is_system_header_loc(ftd->getLocation())) return false;
        }
        const FunctionDecl* def_fn = nullptr;
        if (callee->hasBody(def_fn) && def_fn && !is_system_header_loc(def_fn->getLocation())) {
            return false;
        }
        return true;
    }

    enum class TrustedOptEmptyCmpKind {
        None,
        StdNullopt,
        StdUnexpected,
    };

    TrustedOptEmptyCmpKind classify_trusted_std_opt_empty_cmp(const CXXOperatorCallExpr* ocall,
                                                              const Expr*& opt_arg_out) const {
        opt_arg_out = nullptr;
        if (!ocall || ocall->getNumArgs() != 2) return TrustedOptEmptyCmpKind::None;
        const OverloadedOperatorKind ook = ocall->getOperator();
        if (ook != OO_EqualEqual && ook != OO_ExclaimEqual) return TrustedOptEmptyCmpKind::None;

        const FunctionDecl* callee = ocall->getDirectCallee();
        if (!is_trusted_std_comparison_callee(callee)) return TrustedOptEmptyCmpKind::None;

        const Expr* a0 = ocall->getArg(0);
        const Expr* a1 = ocall->getArg(1);
        if (!a0 || !a1) return TrustedOptEmptyCmpKind::None;

        const QualType raw_t0 = unwrap_derived_to_base_type(a0);
        const QualType raw_t1 = unwrap_derived_to_base_type(a1);
        const QualType t0 = !raw_t0.isNull() ? raw_t0 : a0->getType().getNonReferenceType();
        const QualType t1 = !raw_t1.isNull() ? raw_t1 : a1->getType().getNonReferenceType();

        auto has_user_defined_conversion = [](const Expr* arg) -> bool {
            const Expr* cur = strip_transparent(arg);
            if (!cur) return false;
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(cur)) {
                if (ice->getCastKind() == CK_UserDefinedConversion) return true;
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(cur)) {
                if (ctor->getNumArgs() == 1) {
                    const Expr* sub = strip_transparent(ctor->getArg(0));
                    if (const auto* ice = dyn_cast_or_null<ImplicitCastExpr>(sub);
                        ice && ice->getCastKind() == CK_UserDefinedConversion) {
                        return true;
                    }
                }
            }
            return false;
        };

        auto match_pair = [&](const Expr* opt_arg, QualType opt_ty, const Expr* cmp_arg,
                              QualType cmp_ty) -> TrustedOptEmptyCmpKind {
            if (!is_std_optional_or_expected_type(opt_ty)) return TrustedOptEmptyCmpKind::None;
            if (const auto* md = dyn_cast<CXXMethodDecl>(callee)) {
                if (!is_std_optional_method_on_receiver(opt_ty, md)) {
                    return TrustedOptEmptyCmpKind::None;
                }
            }
            if (has_user_defined_conversion(opt_arg) || has_user_defined_conversion(cmp_arg)) {
                return TrustedOptEmptyCmpKind::None;
            }
            if (!is_std_expected_type(opt_ty) && is_std_nullopt_tag_type(cmp_ty)) {
                opt_arg_out = opt_arg;
                return TrustedOptEmptyCmpKind::StdNullopt;
            }
            if (is_std_expected_type(opt_ty) && is_std_unexpect_or_unexpected_type(cmp_ty) &&
                !is_std_unexpect_tag_type(cmp_ty)) {
                opt_arg_out = opt_arg;
                return TrustedOptEmptyCmpKind::StdUnexpected;
            }
            return TrustedOptEmptyCmpKind::None;
        };

        if (const auto k = match_pair(a0, t0, a1, t1); k != TrustedOptEmptyCmpKind::None) {
            return k;
        }
        return match_pair(a1, t1, a0, t0);
    }

    bool record_has_call_operator(const CXXRecordDecl* def, unsigned depth = 0) {
        if (!def || depth > 4) return false;
        if (def->isLambda()) return true;
        for (const Decl* d : def->decls()) {
            if (const auto* md = dyn_cast<CXXMethodDecl>(d)) {
                if (md->getOverloadedOperator() == OO_Call) return true;
            } else if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(d)) {
                if (const FunctionDecl* pat = ftd->getTemplatedDecl();
                    pat && pat->getOverloadedOperator() == OO_Call) {
                    return true;
                }
            }
        }
        for (const CXXBaseSpecifier& base : def->bases()) {
            if (const CXXRecordDecl* base_rd = base.getType()->getAsCXXRecordDecl()) {
                if (record_has_call_operator(base_rd->getDefinition(), depth + 1)) {
                    return true;
                }
            }
        }
        return false;
    }

    bool is_callable_record(const CXXRecordDecl* rd) {
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) return false;
        const auto it = callable_cache.find(def);
        if (it != callable_cache.end()) return it->second;
        const bool result = record_has_call_operator(def);
        callable_cache[def] = result;
        return result;
    }

    static const Expr* unwrap_place_identity(const Expr* e) {
        while (e) {
            e = strip_place_casts(e);
            if (!e) return nullptr;
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (const FunctionDecl* callee = call->getDirectCallee()) {
                    if (callee->isInStdNamespace() && callee->getIdentifier()) {
                        const llvm::StringRef name = callee->getName();
                        if ((name == "move" || name == "forward" || name == "as_const") &&
                            call->getNumArgs() == 1) {
                            e = call->getArg(0);
                            continue;
                        }
                    }
                }
            }
            if (const auto* sc = dyn_cast<CXXStaticCastExpr>(e); sc && sc->isGLValue()) {
                const CastKind ck = sc->getCastKind();
                if (ck == CK_NoOp || ck == CK_DerivedToBase ||
                    ck == CK_UncheckedDerivedToBase || ck == CK_BaseToDerived) {
                    e = sc->getSubExpr();
                    continue;
                }
            }
            break;
        }
        return e;
    }

    static bool expr_uses_cxx_this(const Stmt* s, unsigned depth = 0) {
        if (!s || depth > 32) return false;
        if (isa<CXXThisExpr>(s)) return true;
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            return expr_uses_cxx_this(dae->getExpr(), depth + 1);
        }
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
            return expr_uses_cxx_this(die->getExpr(), depth + 1);
        }
        for (const Stmt* child : s->children()) {
            if (expr_uses_cxx_this(child, depth + 1)) return true;
        }
        return false;
    }

    static bool is_this_object_expr(const Expr* e) {
        e = unwrap_place_identity(e);
        if (!e) return false;
        if (isa<CXXThisExpr>(e)) return true;
        if (const auto* uo = dyn_cast<UnaryOperator>(e); uo && uo->getOpcode() == UO_Deref) {
            const Expr* sub = unwrap_place_identity(uo->getSubExpr());
            return sub && isa<CXXThisExpr>(sub);
        }
        return false;
    }

    static const Expr* strip_ptr_arith_base(const Expr* e) {
        const Expr* cur = strip_place_casts(e);
        for (unsigned depth = 0; cur && depth < 8; ++depth) {
            if (const auto* bo = dyn_cast<BinaryOperator>(cur);
                bo && (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub)) {
                const Expr* l = strip_place_casts(bo->getLHS());
                const Expr* r = strip_place_casts(bo->getRHS());
                if (l && l->getType()->isPointerType()) {
                    cur = l;
                    continue;
                }
                if (r && r->getType()->isPointerType()) {
                    cur = r;
                    continue;
                }
            }
            break;
        }
        return cur;
    }

    static const Expr* unwrap_array_decay(const Expr* e) {
        e = unwrap_place_identity(e);
        if (const auto* ice = dyn_cast_or_null<ImplicitCastExpr>(e);
            ice && ice->getCastKind() == CK_ArrayToPointerDecay) {
            return unwrap_place_identity(ice->getSubExpr());
        }
        return nullptr;
    }

    bool is_std_array_type(QualType qt) const {
        const auto* spec = get_std_array_spec(qt);
        return spec && is_std_non_user_specialized(spec);
    }

    bool is_std_array_subscript_call(const CXXOperatorCallExpr* ocall) const {
        if (!ocall || ocall->getOperator() != OO_Subscript || ocall->getNumArgs() != 2) {
            return false;
        }
        return is_std_array_type(ocall->getArg(0)->getType());
    }

    bool is_std_array_elem_member_call(const CXXMemberCallExpr* mcall) const {
        if (!mcall) return false;
        const CXXMethodDecl* md = mcall->getMethodDecl();
        if (!md || !md->getIdentifier()) return false;
        const QualType recv_ty = unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
        const QualType eff_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
        if (!is_std_array_type(eff_ty)) return false;
        const llvm::StringRef name = md->getName();
        return (name == "at" && mcall->getNumArgs() == 1) ||
               ((name == "front" || name == "back") && mcall->getNumArgs() == 0);
    }

    bool is_std_array_data_call(const CXXMemberCallExpr* mcall) const {
        if (!mcall || mcall->getNumArgs() != 0) return false;
        const CXXMethodDecl* md = mcall->getMethodDecl();
        if (!md || !md->getIdentifier() || md->getName() != "data") return false;
        const QualType recv_ty = unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
        const QualType eff_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
        return is_std_array_type(eff_ty);
    }

    bool is_std_array_iter_or_data_call(const CXXMemberCallExpr* mcall) const {
        if (!mcall || mcall->getNumArgs() != 0) return false;
        const CXXMethodDecl* md = mcall->getMethodDecl();
        if (!md || !md->getIdentifier()) return false;
        const llvm::StringRef name = md->getName();
        if (name != "data" && name != "begin" && name != "end" && name != "rbegin" &&
            name != "rend") {
            return false;
        }
        const QualType recv_ty = unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
        const QualType eff_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
        return is_std_array_type(eff_ty);
    }

    bool is_std_container_mutable_handle_call(const CXXMemberCallExpr* mcall) const {
        if (!mcall || mcall->getNumArgs() != 0) return false;
        const CXXMethodDecl* md = mcall->getMethodDecl();
        if (!md || !md->getIdentifier()) return false;
        const llvm::StringRef name = md->getName();
        if (name != "data" && name != "begin" && name != "end" && name != "rbegin" &&
            name != "rend") {
            return false;
        }
        const CXXRecordDecl* rd = mcall->getRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        const llvm::StringRef cls = def->getName();
        if (cls == "span") {
            if (!is_std_non_user_specialized(def)) return false;
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                const TemplateArgumentList& targs = spec->getTemplateArgs();
                if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                    const QualType ety = targs[0].getAsType();
                    return !ety.isConstQualified() || record_has_const_mutable_state(ety);
                }
            }
            return true;
        }
        if (md->isConst()) return false;
        return cls == "basic_string" || cls == "vector" || cls == "array" || cls == "deque" ||
               cls == "list" || cls == "forward_list";
    }

    bool is_std_array_get_call(const CallExpr* call, int64_t* idx_out = nullptr) const {
        if (!call || call->getNumArgs() != 1) return false;
        const FunctionDecl* callee = call->getDirectCallee();
        if (!callee || !callee->isInStdNamespace() || !callee->getIdentifier() ||
            callee->getName() != "get" || !is_system_header_loc(callee->getLocation())) {
            return false;
        }
        if (!is_std_array_type(call->getArg(0)->getType())) return false;
        const TemplateArgumentList* targs = callee->getTemplateSpecializationArgs();
        if (!targs || targs->size() < 1 || (*targs)[0].getKind() != TemplateArgument::Integral) {
            return false;
        }
        const llvm::APSInt& val = (*targs)[0].getAsIntegral();
        if (!val.isSignedIntN(64)) return false;
        if (idx_out) *idx_out = val.getExtValue();
        return true;
    }

    std::optional<int64_t> extract_const_array_index(const Expr* idx_expr) const {
        if (!idx_expr) return std::nullopt;
        if (idx_expr->isValueDependent() || idx_expr->isTypeDependent()) return std::nullopt;
        if (idx_expr->HasSideEffects(context)) return std::nullopt;
        Expr::EvalResult res;
        if (!idx_expr->EvaluateAsInt(res, context)) return std::nullopt;
        const llvm::APSInt& val = res.Val.getInt();
        if (!val.isSignedIntN(64)) return std::nullopt;
        return val.getExtValue();
    }

    bool invalidate_ptr_arith_base(const Expr* base, OptCfgState& st, unsigned depth) {
        if (!base) return false;
        if (const Expr* decayed = unwrap_array_decay(base)) {
            return invalidate_receiver_object(decayed, st, depth + 1);
        }
        if (const auto* dmcall = dyn_cast<CXXMemberCallExpr>(base);
            dmcall && is_std_array_iter_or_data_call(dmcall)) {
            return invalidate_receiver_object(dmcall->getImplicitObjectArgument(), st, depth + 1);
        }
        if (const Expr* addr_target = unwrap_addr_of_expr(base)) {
            addr_target = unwrap_place_identity(addr_target);
            if (!addr_target) return false;
            if (auto pk = extract_opt_place(addr_target, /*allow_deref=*/true, st)) {
                OptPlaceKey root = *pk;
                while (root.has_steps() && root.steps[root.depth() - 1].is_index()) {
                    root = root.parent();
                }
                st.invalidate_place_tree(root);
                return true;
            }
            return invalidate_receiver_object(addr_target, st, depth + 1);
        }
        return invalidate_receiver_object(base, st, depth + 1);
    }

    bool invalidate_receiver_object(const Expr* raw_obj, OptCfgState& st, unsigned depth = 0) {
        if (depth > 8) return false;
        const Expr* obj = unwrap_place_identity(raw_obj);
        if (!obj) return false;
        if (const Expr* decayed = unwrap_array_decay(obj)) {
            obj = decayed;
        }
        if (const Expr* addr_target = unwrap_addr_of_expr(obj)) {
            obj = unwrap_place_identity(addr_target);
            if (!obj) return false;
        }
        if (is_this_object_expr(obj)) {
            st.invalidate_fields_of(nullptr);
            return true;
        } else if (auto pk = extract_opt_place(obj, true, st)) {
            st.invalidate_place_tree(*pk);
            return true;
        } else if (const auto* dre = dyn_cast<DeclRefExpr>(obj)) {
            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                st.invalidate_fields_of(vd);
                return true;
            }
        } else if (const auto* ase = dyn_cast<ArraySubscriptExpr>(obj)) {
            st.invalidate_escaped_places();
            const Expr* base = strip_ptr_arith_base(ase->getBase());
            return invalidate_ptr_arith_base(base, st, depth);
        } else if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(obj);
                   ocall && is_std_array_subscript_call(ocall)) {
            st.invalidate_escaped_places();
            return invalidate_receiver_object(ocall->getArg(0), st, depth + 1);
        } else if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(obj);
                   mcall && (is_std_array_elem_member_call(mcall) ||
                             is_std_array_iter_or_data_call(mcall))) {
            st.invalidate_escaped_places();
            return invalidate_receiver_object(mcall->getImplicitObjectArgument(), st, depth + 1);
        } else if (const auto* call = dyn_cast<CallExpr>(obj);
                   call && is_std_array_get_call(call)) {
            st.invalidate_escaped_places();
            return invalidate_receiver_object(call->getArg(0), st, depth + 1);
        } else if (const auto* uo = dyn_cast<UnaryOperator>(obj);
                   uo && uo->getOpcode() == UO_Deref) {
            st.invalidate_escaped_places();
            const Expr* sub = strip_ptr_arith_base(uo->getSubExpr());
            return invalidate_ptr_arith_base(sub, st, depth);
        } else if (const auto* bo = dyn_cast<BinaryOperator>(obj);
                   bo && (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) &&
                   bo->getType()->isPointerType()) {
            st.invalidate_escaped_places();
            const Expr* base = strip_ptr_arith_base(bo);
            if (base && base != obj) {
                return invalidate_ptr_arith_base(base, st, depth);
            }
        } else if (const auto* me = dyn_cast<MemberExpr>(obj)) {
            return invalidate_receiver_object(me->getBase(), st, depth + 1);
        }
        return false;
    }

    static bool is_field_mutable_through_const(const FieldDecl* fd) {
        if (!fd) return false;
        if (fd->isMutable()) return true;
        const QualType ty = fd->getType();
        if (ty->isReferenceType() && !ty.getNonReferenceType().isConstQualified()) return true;
        if (ty->isPointerType() && !ty->getPointeeType().isConstQualified()) return true;
        return false;
    }

    enum class CustomOptObserverMutation {
        None,
        ExternalState,
        ConstMutable,
        FullReceiver,
    };

    bool record_has_const_mutable_state(
        QualType qt,
        unsigned depth = 0,
        llvm::SmallPtrSetImpl<const CXXRecordDecl*>* visited = nullptr) const {
        if (qt.isNull()) return false;
        if (depth > 8) return true;
        qt = context.getBaseElementType(qt.getNonReferenceType());
        if (qt.isNull()) return false;
        if (qt->isPointerType()) {
            const QualType pty = qt->getPointeeType();
            if (!pty.isConstQualified()) return true;
            llvm::SmallPtrSet<const CXXRecordDecl*, 8> local_visited;
            auto* vis = visited ? visited : &local_visited;
            return record_has_const_mutable_state(pty, depth + 1, vis);
        }
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return true;
        llvm::SmallPtrSet<const CXXRecordDecl*, 8> local_visited;
        auto* vis = visited ? visited : &local_visited;
        if (!vis->insert(def).second) return false;
        if (def->isInStdNamespace() && def->getIdentifier() &&
            is_std_non_user_specialized(def)) {
            const llvm::StringRef name = def->getName();
            if (name == "optional" || name == "expected" || name == "unexpected" ||
                name == "variant" || name == "pair" || name == "tuple" || name == "array" ||
                name == "basic_string" || name == "vector" || name == "deque" || name == "list" ||
                name == "forward_list" || name == "set" || name == "multiset" || name == "map" ||
                name == "multimap" || name == "unordered_set" || name == "unordered_multiset" ||
                name == "unordered_map" || name == "unordered_multimap") {
                if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                    for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                        if (targ.getKind() == TemplateArgument::Type) {
                            if (record_has_const_mutable_state(targ.getAsType(), depth + 1, vis)) {
                                return true;
                            }
                        } else if (targ.getKind() == TemplateArgument::Pack) {
                            for (const TemplateArgument& pt : targ.pack_elements()) {
                                if (pt.getKind() == TemplateArgument::Type &&
                                    record_has_const_mutable_state(pt.getAsType(), depth + 1,
                                                                   vis)) {
                                    return true;
                                }
                            }
                        }
                    }
                    return false;
                }
            }
        }
        for (const CXXBaseSpecifier& base : def->bases()) {
            if (record_has_const_mutable_state(base.getType(), depth + 1, vis)) return true;
        }
        for (const FieldDecl* fd : def->fields()) {
            if (is_field_mutable_through_const(fd)) return true;
            const QualType fty = fd->getType();
            if (fty->isReferenceType()) {
                if (record_has_const_mutable_state(fty.getNonReferenceType(), depth + 1, vis)) {
                    return true;
                }
                continue;
            }
            if (record_has_const_mutable_state(fty, depth + 1, vis)) return true;
        }
        return false;
    }

    bool std_pure_observer_reads_external(const CXXRecordDecl* rd,
                                          const CXXMethodDecl* md) {
        if (!rd || !md) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        const OverloadedOperatorKind ook = md->getOverloadedOperator();
        if (is_std_iterator_record(def)) {
            if (ook == OO_Star || ook == OO_Arrow || ook == OO_Subscript) {
                return true;
            }
        }
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        const llvm::StringRef cls = def->getName();
        if (cls == "reference_wrapper") {
            return true;
        }
        if (cls == "unique_ptr" || cls == "shared_ptr" || cls == "weak_ptr") {
            if (ook == OO_Star || ook == OO_Arrow || ook == OO_Subscript) {
                return true;
            }
            if (md->getIdentifier()) {
                const llvm::StringRef name = md->getName();
                if (name == "use_count" || name == "expired" || name == "unique") {
                    return true;
                }
            }
            return false;
        }
        if (cls == "span") {
            if (ook == OO_Subscript) return true;
            if (md->getIdentifier()) {
                const llvm::StringRef name = md->getName();
                if (name == "front" || name == "back" || name == "at") {
                    return true;
                }
            }
            return false;
        }
        if (cls == "basic_string_view") {
            if (ook == OO_Subscript) return true;
            if (md->getIdentifier()) {
                const llvm::StringRef name = md->getName();
                if (name == "front" || name == "back" || name == "at" ||
                    name == "find" || name == "rfind" ||
                    name == "find_first_of" || name == "find_last_of" ||
                    name == "find_first_not_of" || name == "find_last_not_of" ||
                    name == "contains" || name == "starts_with" ||
                    name == "ends_with" || name == "compare") {
                    return true;
                }
            }
            return false;
        }
        if (cls == "optional" && (ook == OO_Star || ook == OO_Arrow)) {
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                const TemplateArgumentList& targs = spec->getTemplateArgs();
                if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type &&
                    targs[0].getAsType()->isReferenceType()) {
                    return true;
                }
            }
        }
        return false;
    }

    bool type_reads_external_on_comparison(QualType qt, unsigned depth = 0) const {
        if (qt.isNull() || depth > 8) return false;
        qt = context.getBaseElementType(qt.getNonReferenceType());
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        const llvm::StringRef cls = def->getName();
        if (cls == "basic_string_view" || cls == "reference_wrapper") {
            return true;
        }
        if (cls == "optional" || cls == "expected" || cls == "unexpected" ||
            cls == "variant" || cls == "pair" || cls == "tuple" || cls == "array" ||
            cls == "vector" || cls == "deque" || cls == "list" || cls == "forward_list" ||
            cls == "set" || cls == "multiset" || cls == "map" || cls == "multimap" ||
            cls == "unordered_set" || cls == "unordered_multiset" ||
            cls == "unordered_map" || cls == "unordered_multimap") {
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                    if (targ.getKind() == TemplateArgument::Type) {
                        if (type_reads_external_on_comparison(targ.getAsType(), depth + 1)) {
                            return true;
                        }
                    } else if (targ.getKind() == TemplateArgument::Pack) {
                        for (const TemplateArgument& pt : targ.pack_elements()) {
                            if (pt.getKind() == TemplateArgument::Type &&
                                type_reads_external_on_comparison(pt.getAsType(), depth + 1)) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        return false;
    }

    bool is_strictly_readonly_custom_opt_observer_body(
        const Stmt* s,
        unsigned depth,
        unsigned call_depth,
        llvm::SmallPtrSetImpl<const FunctionDecl*>& visited,
        bool* reads_external = nullptr) {
        if (!s) return true;
        if (depth > 32) return false;
        if (const auto* cs = dyn_cast<CompoundStmt>(s)) {
            for (const Stmt* child : cs->body()) {
                if (!is_strictly_readonly_custom_opt_observer_body(child, depth + 1, call_depth,
                                                                   visited, reads_external)) {
                    return false;
                }
            }
            return true;
        }
        if (const auto* rs = dyn_cast<ReturnStmt>(s)) {
            return is_strictly_readonly_custom_opt_observer_body(rs->getRetValue(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (isa<NullStmt>(s)) return true;
        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
            for (const Decl* d : ds->decls()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) continue;
                if (!vd->hasLocalStorage() || vd->isStaticLocal() ||
                    vd->getTLSKind() != VarDecl::TLS_None) {
                    return false;
                }
                if (vd->getType().isVolatileQualified()) return false;
                if (vd->getType().isDestructedType() != QualType::DK_none) return false;
                if (const Expr* init = vd->getInit()) {
                    if (!is_strictly_readonly_custom_opt_observer_body(
                            init, depth + 1, call_depth, visited, reads_external)) {
                        return false;
                    }
                }
            }
            return true;
        }
        if (const auto* ifs = dyn_cast<IfStmt>(s)) {
            if (ifs->getInit() || ifs->getConditionVariable()) return false;
            return is_strictly_readonly_custom_opt_observer_body(ifs->getCond(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external) &&
                   is_strictly_readonly_custom_opt_observer_body(ifs->getThen(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external) &&
                   is_strictly_readonly_custom_opt_observer_body(ifs->getElse(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (const auto* pe = dyn_cast<ParenExpr>(s)) {
            return is_strictly_readonly_custom_opt_observer_body(pe->getSubExpr(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (const auto* ewc = dyn_cast<ExprWithCleanups>(s)) {
            return is_strictly_readonly_custom_opt_observer_body(ewc->getSubExpr(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(s)) {
            return is_strictly_readonly_custom_opt_observer_body(mte->getSubExpr(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (const auto* ce = dyn_cast<ConstantExpr>(s)) {
            return is_strictly_readonly_custom_opt_observer_body(ce->getSubExpr(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (const auto* rbo = dyn_cast<CXXRewrittenBinaryOperator>(s)) {
            return is_strictly_readonly_custom_opt_observer_body(rbo->getSemanticForm(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            return is_strictly_readonly_custom_opt_observer_body(dae->getExpr(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(s)) {
            const CXXTemporary* temp = bte->getTemporary();
            if (!temp || !temp->getDestructor() || !temp->getDestructor()->isTrivial()) {
                return false;
            }
            return is_strictly_readonly_custom_opt_observer_body(bte->getSubExpr(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (isa<ImplicitCastExpr>(s) || isa<CXXStaticCastExpr>(s) ||
            isa<CXXFunctionalCastExpr>(s)) {
            const auto* cast_e = cast<CastExpr>(s);
            if (cast_e->getCastKind() == CK_LValueToRValue && cast_e->getSubExpr() &&
                cast_e->getSubExpr()->getType().isVolatileQualified()) {
                return false;
            }
            switch (cast_e->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_DerivedToBase:
                case CK_UncheckedDerivedToBase:
                case CK_IntegralCast:
                case CK_IntegralToBoolean:
                case CK_PointerToBoolean:
                case CK_FloatingToBoolean:
                case CK_BooleanToSignedIntegral:
                case CK_FloatingCast:
                case CK_IntegralToFloating:
                case CK_FloatingToIntegral:
                case CK_ArrayToPointerDecay:
                case CK_NullToPointer:
                case CK_ToVoid:
                case CK_ConstructorConversion:
                case CK_UserDefinedConversion:
                    return is_strictly_readonly_custom_opt_observer_body(cast_e->getSubExpr(),
                                                                         depth + 1, call_depth,
                                                                         visited, reads_external);
                default:
                    return false;
            }
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(s)) {
            if (reads_external) {
                if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                    if (!vd->hasLocalStorage() &&
                        !(vd->getType().isConstQualified() &&
                          vd->isUsableInConstantExpressions(context))) {
                        *reads_external = true;
                    }
                }
            }
            return true;
        }
        if (isa<CXXThisExpr>(s) || isa<IntegerLiteral>(s) ||
            isa<CXXBoolLiteralExpr>(s) || isa<CXXNullPtrLiteralExpr>(s) ||
            isa<FloatingLiteral>(s) || isa<CharacterLiteral>(s) || isa<GNUNullExpr>(s) ||
            isa<StringLiteral>(s)) {
            return true;
        }
        if (const auto* me = dyn_cast<MemberExpr>(s)) {
            if (reads_external) {
                if (const auto* vd = dyn_cast<VarDecl>(me->getMemberDecl())) {
                    if (!(vd->getType().isConstQualified() &&
                          vd->isUsableInConstantExpressions(context))) {
                        *reads_external = true;
                    }
                } else if (const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
                           fd && fd->getType()->isReferenceType()) {
                    *reads_external = true;
                } else if (me->isArrow() &&
                           !isa_and_nonnull<CXXThisExpr>(strip_place_casts(me->getBase()))) {
                    *reads_external = true;
                }
            }
            return is_strictly_readonly_custom_opt_observer_body(me->getBase(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(s)) {
            if (reads_external && ase->getBase() &&
                !ase->getBase()->IgnoreImpCasts()->getType()->isConstantArrayType()) {
                *reads_external = true;
            }
            return is_strictly_readonly_custom_opt_observer_body(ase->getBase(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external) &&
                   is_strictly_readonly_custom_opt_observer_body(ase->getIdx(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(s)) {
            if (reads_external && uo->getOpcode() == UO_Deref &&
                !isa_and_nonnull<CXXThisExpr>(strip_place_casts(uo->getSubExpr()))) {
                *reads_external = true;
            }
            switch (uo->getOpcode()) {
                case UO_Deref:
                case UO_AddrOf:
                case UO_Plus:
                case UO_Minus:
                case UO_Not:
                case UO_LNot:
                    return is_strictly_readonly_custom_opt_observer_body(uo->getSubExpr(),
                                                                         depth + 1, call_depth,
                                                                         visited, reads_external);
                default:
                    return false;
            }
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(s)) {
            if (bo->isAssignmentOp()) return false;
            switch (bo->getOpcode()) {
                case BO_EQ:
                case BO_NE:
                case BO_LT:
                case BO_LE:
                case BO_GT:
                case BO_GE:
                case BO_LAnd:
                case BO_LOr:
                case BO_Add:
                case BO_Sub:
                case BO_Mul:
                case BO_Div:
                case BO_Rem:
                case BO_And:
                case BO_Or:
                case BO_Xor:
                case BO_Shl:
                case BO_Shr:
                case BO_Comma:
                    return is_strictly_readonly_custom_opt_observer_body(bo->getLHS(), depth + 1,
                                                                         call_depth, visited,
                                                                         reads_external) &&
                           is_strictly_readonly_custom_opt_observer_body(bo->getRHS(), depth + 1,
                                                                         call_depth, visited,
                                                                         reads_external);
                default:
                    return false;
            }
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(s)) {
            return is_strictly_readonly_custom_opt_observer_body(cond->getCond(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external) &&
                   is_strictly_readonly_custom_opt_observer_body(cond->getTrueExpr(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external) &&
                   is_strictly_readonly_custom_opt_observer_body(cond->getFalseExpr(), depth + 1,
                                                                 call_depth, visited,
                                                                 reads_external);
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            const CXXConstructorDecl* cdecl = ctor->getConstructor();
            if (!cdecl || !cdecl->isCopyOrMoveConstructor() || !cdecl->isTrivial()) {
                return false;
            }
            for (const Expr* arg : ctor->arguments()) {
                if (!is_strictly_readonly_custom_opt_observer_body(arg, depth + 1, call_depth,
                                                                   visited, reads_external)) {
                    return false;
                }
            }
            return true;
        }
        if (const auto* call = dyn_cast<CallExpr>(s)) {
            if (call_depth >= 4) return false;
            const FunctionDecl* callee = call->getDirectCallee();
            if (!callee || callee->isVariadic()) return false;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                const Expr* obj = mcall->getImplicitObjectArgument();
                if (!obj || !is_strictly_readonly_custom_opt_observer_body(
                                obj, depth + 1, call_depth, visited, reads_external)) {
                    return false;
                }
                const auto* callee_me =
                    dyn_cast_or_null<MemberExpr>(strip_transparent(mcall->getCallee()));
                if (reads_external &&
                    ((callee_me && callee_me->isArrow()) || obj->getType()->isPointerType()) &&
                    !isa_and_nonnull<CXXThisExpr>(strip_place_casts(obj))) {
                    *reads_external = true;
                }
                const CXXMethodDecl* cmd = mcall->getMethodDecl();
                if (!cmd || cmd->isVirtual()) return false;
                for (const Expr* arg : mcall->arguments()) {
                    if (!is_strictly_readonly_custom_opt_observer_body(arg, depth + 1, call_depth,
                                                                       visited, reads_external)) {
                        return false;
                    }
                }
                const QualType recv_ty = unwrap_call_receiver_type(obj);
                const QualType eff_obj_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
                if (is_std_optional_or_expected_record(cmd->getParent()) &&
                    mcall->getNumArgs() == 0) {
                    const OverloadedOperatorKind ook = cmd->getOverloadedOperator();
                    const bool is_std_opt_readonly =
                        (cmd->getIdentifier() && cmd->getName() == "has_value") ||
                        (isa<CXXConversionDecl>(cmd) && cmd->getReturnType()->isBooleanType()) ||
                        ook == OO_Star || ook == OO_Arrow;
                    if (is_std_opt_readonly) {
                        if (reads_external &&
                            std_pure_observer_reads_external(cmd->getParent(), cmd)) {
                            *reads_external = true;
                        }
                        return true;
                    }
                }
                const CXXRecordDecl* eff_rd =
                    !eff_obj_ty.isNull() ? eff_obj_ty->getAsCXXRecordDecl()
                                         : mcall->getRecordDecl();
                llvm::SmallVector<const Expr*, 4> call_args;
                for (const Expr* arg : mcall->arguments()) call_args.push_back(arg);
                if (eff_rd && is_std_pure_const_observer(eff_rd, cmd, call_args)) {
                    if (reads_external && std_pure_observer_reads_external(eff_rd, cmd)) {
                        *reads_external = true;
                    }
                    return true;
                }
            } else {
                for (const Expr* arg : call->arguments()) {
                    if (!is_strictly_readonly_custom_opt_observer_body(arg, depth + 1, call_depth,
                                                                       visited, reads_external)) {
                        return false;
                    }
                }
                if (is_pure_const_observer_op(call, callee)) {
                    if (reads_external) {
                        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(call)) {
                            const OverloadedOperatorKind ook = ocall->getOperator();
                            if (ook == OO_Star || ook == OO_Arrow || ook == OO_Subscript) {
                                if (const auto* md = dyn_cast<CXXMethodDecl>(callee)) {
                                    if (std_pure_observer_reads_external(md->getParent(), md)) {
                                        *reads_external = true;
                                    }
                                }
                            } else if (ocall->getNumArgs() == 2) {
                                const QualType t0 =
                                    ocall->getArg(0)->getType().getNonReferenceType();
                                const QualType t1 =
                                    ocall->getArg(1)->getType().getNonReferenceType();
                                const bool is_null_or_nullopt_cmp =
                                    t0->isNullPtrType() || t1->isNullPtrType() ||
                                    is_std_nullopt_tag_type(t0) || is_std_nullopt_tag_type(t1);
                                if (!is_null_or_nullopt_cmp &&
                                    (type_reads_external_on_comparison(t0) ||
                                     type_reads_external_on_comparison(t1))) {
                                    *reads_external = true;
                                }
                            }
                        }
                    }
                    return true;
                }
                if (const auto* cmd = dyn_cast<CXXMethodDecl>(callee); cmd && cmd->isVirtual()) {
                    return false;
                }
            }
            const FunctionDecl* callee_def = nullptr;
            if (!callee->hasBody(callee_def) || !callee_def || !callee_def->getBody()) {
                return false;
            }
            const FunctionDecl* canon = callee_def->getCanonicalDecl();
            if (!visited.insert(canon).second) {
                return false;
            }
            const bool ok = is_strictly_readonly_custom_opt_observer_body(
                callee_def->getBody(), 0, call_depth + 1, visited, reads_external);
            visited.erase(canon);
            return ok;
        }
        return false;
    }

    bool stmt_contains_this(const Stmt* s, unsigned depth = 0) const {
        if (!s || depth > 32) return false;
        if (isa<CXXThisExpr>(s)) return true;
        for (const Stmt* child : s->children()) {
            if (child && stmt_contains_this(child, depth + 1)) return true;
        }
        return false;
    }

    bool body_casts_away_const_or_escapes_this(const Stmt* s, unsigned depth = 0) const {
        if (!s) return false;
        if (depth > 32) return true;
        if (isa<CXXConstCastExpr>(s) || isa<CStyleCastExpr>(s) ||
            isa<CXXReinterpretCastExpr>(s) || isa<AsmStmt>(s)) {
            return true;
        }
        auto is_mutable_this_member_expr = [](const Expr* e) -> bool {
            e = strip_place_casts(e);
            if (const auto* me = dyn_cast_or_null<MemberExpr>(e)) {
                if (const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl())) {
                    if (is_field_mutable_through_const(fd)) {
                        const Expr* base = strip_place_casts(me->getBase());
                        if (isa_and_nonnull<CXXThisExpr>(base)) return true;
                    }
                }
            }
            return false;
        };
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(s)) {
            const CXXMethodDecl* cmd = mcall->getMethodDecl();
            const bool is_std_const_call =
                cmd && cmd->isConst() &&
                (is_std_optional_or_expected_record(cmd->getParent()) ||
                 (cmd->getParent() && cmd->getParent()->isInStdNamespace() &&
                  is_system_header_loc(cmd->getLocation())));
            const Expr* obj = mcall->getImplicitObjectArgument();
            if (!is_std_const_call && !is_mutable_this_member_expr(obj) &&
                stmt_contains_this(obj)) {
                return true;
            }
            for (const Expr* arg : mcall->arguments()) {
                if (!is_mutable_this_member_expr(arg) && stmt_contains_this(arg)) return true;
            }
        } else if (const auto* call = dyn_cast<CallExpr>(s)) {
            for (const Expr* arg : call->arguments()) {
                if (!is_mutable_this_member_expr(arg) && stmt_contains_this(arg)) return true;
            }
        } else if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            for (const Expr* arg : ctor->arguments()) {
                if (!is_mutable_this_member_expr(arg) && stmt_contains_this(arg)) return true;
            }
        }
        for (const Stmt* child : s->children()) {
            if (child && body_casts_away_const_or_escapes_this(child, depth + 1)) {
                return true;
            }
        }
        return false;
    }

    CustomOptObserverMutation classify_custom_opt_observer_mutation(
        const CXXMethodDecl* md,
        QualType eff_obj_ty,
        bool* reads_external = nullptr) {
        if (reads_external) *reads_external = false;
        if (!md || md->isVirtual()) {
            return CustomOptObserverMutation::FullReceiver;
        }
        if (is_std_optional_or_expected_record(md->getParent())) {
            return CustomOptObserverMutation::None;
        }
        const FunctionDecl* def_fn = nullptr;
        const bool has_body = md->hasBody(def_fn) && def_fn && def_fn->getBody();
        if (has_body) {
            llvm::SmallPtrSet<const FunctionDecl*, 8> visited;
            visited.insert(def_fn->getCanonicalDecl());
            bool ext = false;
            if (is_strictly_readonly_custom_opt_observer_body(def_fn->getBody(), 0, 0, visited,
                                                              reads_external ? &ext : nullptr)) {
                if (reads_external) *reads_external = ext;
                return CustomOptObserverMutation::None;
            }
        }
        if (!md->isConst()) {
            return CustomOptObserverMutation::FullReceiver;
        }
        if (has_body && body_casts_away_const_or_escapes_this(def_fn->getBody())) {
            return CustomOptObserverMutation::FullReceiver;
        }
        if (record_has_const_mutable_state(eff_obj_ty)) {
            return CustomOptObserverMutation::ConstMutable;
        }
        return CustomOptObserverMutation::ExternalState;
    }

    void invalidate_mutable_receiver_fields(const Expr* raw_obj, OptCfgState& st) {
        const Expr* obj = unwrap_place_identity(raw_obj);
        if (!obj) return;
        bool stripped_offset = false;
        if (obj->getType()->isPointerType()) {
            if (const Expr* ptr_base = strip_ptr_arith_base(obj); ptr_base && ptr_base != obj) {
                obj = unwrap_place_identity(ptr_base);
                stripped_offset = true;
                if (!obj) return;
            }
        } else if (!extract_opt_place(obj, true, st)) {
            // Dynamic indexing/dereferencing (`a[i]`, `(&a[0])[i]`, `*(&a[0] + i)`, `arr[i]`):
            // peel back to the underlying container/base pointer so all elements are covered.
            if (const auto* ase = dyn_cast<ArraySubscriptExpr>(obj)) {
                obj = unwrap_place_identity(strip_ptr_arith_base(ase->getBase()));
                stripped_offset = true;
            } else if (const auto* uo = dyn_cast<UnaryOperator>(obj);
                       uo && uo->getOpcode() == UO_Deref) {
                obj = unwrap_place_identity(strip_ptr_arith_base(uo->getSubExpr()));
                stripped_offset = true;
            } else if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(obj);
                       ocall && is_std_array_subscript_call(ocall)) {
                obj = unwrap_place_identity(ocall->getArg(0));
                stripped_offset = true;
            } else if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(obj);
                       mcall && (is_std_array_elem_member_call(mcall) ||
                                 is_std_array_iter_or_data_call(mcall))) {
                obj = unwrap_place_identity(mcall->getImplicitObjectArgument());
                stripped_offset = true;
            } else if (const auto* call = dyn_cast<CallExpr>(obj);
                       call && is_std_array_get_call(call)) {
                obj = unwrap_place_identity(call->getArg(0));
                stripped_offset = true;
            }
            if (!obj) return;
        }
        if (const Expr* decayed = unwrap_array_decay(obj)) {
            obj = decayed;
        }
        if (const auto* dmcall = dyn_cast<CXXMemberCallExpr>(obj);
            dmcall && is_std_array_iter_or_data_call(dmcall)) {
            obj = unwrap_place_identity(dmcall->getImplicitObjectArgument());
            if (!obj) return;
        }
        bool unwrapped_addr_after_offset = false;
        if (const Expr* addr_target = unwrap_addr_of_expr(obj)) {
            obj = unwrap_place_identity(addr_target);
            unwrapped_addr_after_offset = stripped_offset;
            if (!obj) return;
            if (unwrapped_addr_after_offset && !extract_opt_place(obj, true, st)) {
                if (const auto* ase = dyn_cast<ArraySubscriptExpr>(obj)) {
                    obj = unwrap_place_identity(strip_ptr_arith_base(ase->getBase()));
                    if (const Expr* decayed = unwrap_array_decay(obj)) obj = decayed;
                } else if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(obj);
                           ocall && is_std_array_subscript_call(ocall)) {
                    obj = unwrap_place_identity(ocall->getArg(0));
                } else if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(obj);
                           mcall && (is_std_array_elem_member_call(mcall) ||
                                     is_std_array_iter_or_data_call(mcall))) {
                    obj = unwrap_place_identity(mcall->getImplicitObjectArgument());
                } else if (const auto* call = dyn_cast<CallExpr>(obj);
                           call && is_std_array_get_call(call)) {
                    obj = unwrap_place_identity(call->getArg(0));
                }
                if (!obj) return;
            }
        }
        std::optional<OptPlaceKey> root_pk;
        if (is_this_object_expr(obj)) {
            root_pk = OptPlaceKey(nullptr);
        } else if (auto pk = extract_opt_place(obj, true, st)) {
            root_pk = *pk;
        } else if (const auto* dre = dyn_cast<DeclRefExpr>(obj)) {
            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                root_pk = st.resolve_place(OptPlaceKey(vd));
            }
        }
        if (!root_pk) return;
        if (unwrapped_addr_after_offset) {
            // Pointer arithmetic from `&elem` (e.g. `(&a[0] + 1)->touch()` or `(&a[0] + i)->touch()`)
            // can reach any sibling element in the enclosing array/container.
            while (root_pk->has_steps() && root_pk->steps[root_pk->depth() - 1].is_index()) {
                *root_pk = root_pk->parent();
            }
        }
        QualType obj_ty = unwrap_call_receiver_type(obj);
        if (obj_ty.isNull()) obj_ty = obj->getType().getNonReferenceType();
        if (obj_ty->isPointerType()) obj_ty = obj_ty->getPointeeType();
        if (is_optional_like_type(obj_ty) && !is_std_optional_or_expected_type(obj_ty) &&
            record_has_const_mutable_state(obj_ty)) {
            st.set_place(*root_pk, EngageState::MaybeEmpty);
            st.escaped_places.insert(*root_pk);
        }
        llvm::SmallVector<OptPlaceKey, 4> to_invalidate;
        const unsigned root_d = root_pk->depth();
        for (const auto& entry : st.places) {
            const OptPlaceKey& pk = entry.first;
            if (!root_pk->is_strict_prefix_of(pk)) continue;
            bool has_mutable_sub = false;
            const unsigned pd = pk.depth();
            for (unsigned i = root_d; i < pd; ++i) {
                if (pk.steps[i].is_field() && is_field_mutable_through_const(pk.steps[i].field)) {
                    has_mutable_sub = true;
                    break;
                }
            }
            if (!has_mutable_sub && st.has_pointer_step(pk, root_d)) {
                has_mutable_sub = true;
            }
            if (!has_mutable_sub) {
                const QualType pk_ty = st.place_object_type(pk);
                if (is_optional_like_type(pk_ty) && !is_std_optional_or_expected_type(pk_ty) &&
                    record_has_const_mutable_state(pk_ty)) {
                    has_mutable_sub = true;
                }
            }
            if (has_mutable_sub) {
                to_invalidate.push_back(pk);
            }
        }
        for (const OptPlaceKey& pk : to_invalidate) {
            st.set_place(pk, EngageState::MaybeEmpty);
        }
    }

    struct PtrOffsetSplit {
        const Expr* base = nullptr;
        int64_t offset = 0;
        bool valid = false;
    };

    PtrOffsetSplit peel_ptr_offset(const Expr* e, int64_t initial_offset = 0) const {
        __int128 acc = initial_offset;
        const Expr* cur = e;
        bool has_stepped = (initial_offset != 0);
        for (unsigned depth = 0; cur && depth < 16; ++depth) {
            // Strip only value/qualifier-preserving wrappers once an offset/subscript step has
            // been accumulated so pointer arithmetic strides are never mixed across casts (e.g.,
            // `(char*)p + 1` or `(Base*)derived + 1`). Before any offset is peeled (e.g., libc++
            // `DerivedToBase` from `std::optional*` to `__optional_storage_base*` on
            // `(p + 1)->has_value()`), stripping the outer base conversion is stride-safe.
            cur = strip_transparent(cur);
            if (!cur) return {};
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(cur)) {
                const CastKind ck = ice->getCastKind();
                if (ck == CK_LValueToRValue || ck == CK_NoOp ||
                    (!has_stepped &&
                     (ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase ||
                      ck == CK_BaseToDerived || ck == CK_AddressSpaceConversion))) {
                    cur = ice->getSubExpr();
                    continue;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(cur);
                bo && (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub)) {
                const Expr* lhs = strip_transparent(bo->getLHS());
                const Expr* rhs = strip_transparent(bo->getRHS());
                if (!lhs || !rhs) return {};
                const bool lhs_ptr = lhs->getType()->isPointerType();
                const bool rhs_ptr = rhs->getType()->isPointerType();
                if (bo->getOpcode() == BO_Add) {
                    if (lhs_ptr && !rhs_ptr) {
                        auto c = extract_const_array_index(rhs);
                        if (!c) return {};
                        acc += static_cast<__int128>(*c);
                        has_stepped = true;
                        cur = lhs;
                        continue;
                    }
                    if (rhs_ptr && !lhs_ptr) {
                        auto c = extract_const_array_index(lhs);
                        if (!c) return {};
                        acc += static_cast<__int128>(*c);
                        has_stepped = true;
                        cur = rhs;
                        continue;
                    }
                    return {};
                }
                if (lhs_ptr && !rhs_ptr) {
                    auto c = extract_const_array_index(rhs);
                    if (!c) return {};
                    acc -= static_cast<__int128>(*c);
                    has_stepped = true;
                    cur = lhs;
                    continue;
                }
                return {};
            }
            break;
        }
        if (!cur) return {};
        if (acc < std::numeric_limits<int64_t>::min() ||
            acc > std::numeric_limits<int64_t>::max()) {
            return {};
        }
        return PtrOffsetSplit{cur, static_cast<int64_t>(acc), true};
    }

    std::optional<OptPlaceKey> extract_deref_place(const Expr* ptr_expr,
                                                   int64_t offset,
                                                   bool allow_ptr_deref,
                                                   const OptCfgState& st,
                                                   unsigned depth) {
        if (depth > 8 || !ptr_expr) return std::nullopt;
        const PtrOffsetSplit split = peel_ptr_offset(ptr_expr, offset);
        if (!split.valid || !split.base) return std::nullopt;
        const int64_t total_offset = split.offset;
        const Expr* raw_base =
            (total_offset == 0) ? strip_place_casts(split.base) : split.base;
        if (!raw_base) return std::nullopt;

        if (const Expr* decayed = unwrap_array_decay(raw_base)) {
            if (total_offset < 0) return std::nullopt;
            std::optional<OptPlaceKey> base_pk;
            if (is_this_object_expr(decayed)) {
                base_pk = OptPlaceKey(nullptr);
            } else {
                base_pk = extract_opt_place(decayed, /*allow_deref=*/true, st, depth + 1);
            }
            if (!base_pk) return std::nullopt;
            if (auto next = base_pk->append(OptPlaceStep::make_index(total_offset))) {
                return st.resolve_place(*next);
            }
            return std::nullopt;
        }

        if (raw_base->getType().getNonReferenceType()->isArrayType()) {
            if (total_offset < 0) return std::nullopt;
            auto base_pk = extract_opt_place(raw_base, /*allow_deref=*/true, st, depth + 1);
            if (!base_pk) return std::nullopt;
            if (auto next = base_pk->append(OptPlaceStep::make_index(total_offset))) {
                return st.resolve_place(*next);
            }
            return std::nullopt;
        }

        if (const auto* dmcall = dyn_cast<CXXMemberCallExpr>(raw_base);
            dmcall && is_std_array_data_call(dmcall)) {
            if (total_offset < 0) return std::nullopt;
            auto base_pk = extract_optional_member_receiver(dmcall, st);
            if (!base_pk) return std::nullopt;
            if (auto next = base_pk->append(OptPlaceStep::make_index(total_offset))) {
                return st.resolve_place(*next);
            }
            return std::nullopt;
        }

        if (const Expr* addr_target = unwrap_addr_of_expr(raw_base)) {
            if (is_this_object_expr(addr_target)) {
                if (total_offset != 0) return std::nullopt;
                return OptPlaceKey(nullptr);
            }
            auto target_pk =
                extract_opt_place(addr_target, /*allow_deref=*/allow_ptr_deref, st, depth + 1);
            if (!target_pk) return std::nullopt;
            if (total_offset == 0) {
                return target_pk;
            }
            // Fold constant pointer offsets from an addressed array/pointer element
            // (e.g., `&a[0] + 1`, `(&a[0])[1]`, `&a[1] - 1`, `&arr.front() + 1`, `&p[1] - 1`).
            const unsigned d = target_pk->depth();
            if (d > 0 && target_pk->steps[d - 1].is_index()) {
                const OptPlaceKey parent_pk = target_pk->parent();
                const QualType parent_ty = st.place_raw_type(parent_pk);
                const QualType parent_nr =
                    parent_ty.isNull() ? QualType() : parent_ty.getNonReferenceType();
                const bool is_arr_parent =
                    !parent_nr.isNull() &&
                    (parent_nr->isArrayType() || is_std_array_type(parent_nr));
                const bool is_ptr_parent = !parent_nr.isNull() && parent_nr->isPointerType();
                if (!is_arr_parent && !is_ptr_parent) return std::nullopt;
                const __int128 sum = static_cast<__int128>(target_pk->steps[d - 1].index) +
                                     static_cast<__int128>(total_offset);
                if (sum < std::numeric_limits<int64_t>::min() ||
                    sum > std::numeric_limits<int64_t>::max()) {
                    return std::nullopt;
                }
                const int64_t new_idx = static_cast<int64_t>(sum);
                if (is_arr_parent && new_idx < 0) return std::nullopt;
                if (is_ptr_parent && new_idx == 0) {
                    const QualType pty = parent_nr->getPointeeType().getNonReferenceType();
                    const bool keep_zero =
                        pty->isPointerType() || pty->isArrayType() || is_std_array_type(pty);
                    if (!keep_zero) return st.resolve_place(parent_pk);
                }
                OptPlaceKey res = *target_pk;
                res.steps[d - 1] = OptPlaceStep::make_index(new_idx);
                return st.resolve_place(res);
            }
            // Fold `&(*p) + m` / `&p[0] + m` when `target_pk` normalized zero-index onto a
            // direct-element pointer place (guard against `&p + m`, where `addr_target` itself
            // has pointer type).
            const QualType target_expr_ty = addr_target->getType().getNonReferenceType();
            const QualType target_raw_ty = st.place_raw_type(*target_pk);
            const QualType target_nr =
                target_raw_ty.isNull() ? QualType() : target_raw_ty.getNonReferenceType();
            if (!target_expr_ty->isPointerType() && !target_nr.isNull() &&
                target_nr->isPointerType()) {
                const QualType pty = target_nr->getPointeeType().getNonReferenceType();
                if (!pty->isPointerType() && !pty->isArrayType() && !is_std_array_type(pty)) {
                    if (auto next = target_pk->append(OptPlaceStep::make_index(total_offset))) {
                        return st.resolve_place(*next);
                    }
                }
            }
            return std::nullopt;
        }

        if (is_this_object_expr(raw_base)) {
            if (total_offset != 0) return std::nullopt;
            return OptPlaceKey(nullptr);
        }

        if (!allow_ptr_deref) return std::nullopt;
        const QualType raw_ty = raw_base->getType().getNonReferenceType();
        if (!raw_ty->isPointerType()) return std::nullopt;

        auto base_pk = extract_opt_place(raw_base, /*allow_deref=*/false, st, depth + 1);
        if (!base_pk) return std::nullopt;

        // Canonicalize zero-offset pointer accesses (`p[0]`, `0[p]`, `*p`, `(p + 0)->`,
        // `*(p + 0)`, etc.) to the pointer's base place when the pointee itself does not take
        // index steps (i.e. not pointer-to-pointer, pointer-to-array, or pointer-to-std::array).
        const QualType pointee_ty = raw_ty->getPointeeType().getNonReferenceType();
        const bool keep_zero_index =
            pointee_ty->isPointerType() || pointee_ty->isArrayType() ||
            is_std_array_type(pointee_ty);
        if (total_offset == 0 && !keep_zero_index) {
            return st.resolve_place(*base_pk);
        }
        if (auto next = base_pk->append(OptPlaceStep::make_index(total_offset))) {
            return st.resolve_place(*next);
        }
        return std::nullopt;
    }

    std::optional<OptPlaceKey> extract_opt_place(const Expr* e,
                                                 bool allow_deref,
                                                 const OptCfgState& st,
                                                 unsigned depth = 0) {
        if (depth > 8) return std::nullopt;
        e = unwrap_place_identity(e);
        if (!e) return std::nullopt;

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Assign) {
                return extract_opt_place(bo->getLHS(), allow_deref, st, depth + 1);
            }
            return std::nullopt;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                return extract_deref_place(uo->getSubExpr(), 0, /*allow_ptr_deref=*/allow_deref,
                                           st, depth + 1);
            }
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl())) {
                if (const Expr* binding = bd->getBinding()) {
                    return extract_opt_place(binding, allow_deref, st, depth + 1);
                }
            }
            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                return st.resolve_place(OptPlaceKey(vd));
            }
            return std::nullopt;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            const auto idx = extract_const_array_index(ase->getIdx());
            if (!idx) return std::nullopt;
            return extract_deref_place(ase->getBase(), *idx, /*allow_ptr_deref=*/allow_deref,
                                       st, depth + 1);
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e);
            ocall && is_std_array_subscript_call(ocall)) {
            const auto idx = extract_const_array_index(ocall->getArg(1));
            if (!idx) return std::nullopt;
            const Expr* arr_expr = ocall->getArg(0);
            std::optional<OptPlaceKey> base_pk;
            if (is_this_object_expr(unwrap_place_identity(arr_expr))) {
                base_pk = OptPlaceKey(nullptr);
            } else {
                base_pk = extract_opt_place(arr_expr, /*allow_deref=*/true, st, depth + 1);
            }
            if (!base_pk) return std::nullopt;
            if (auto next = base_pk->append(OptPlaceStep::make_index(*idx))) {
                return st.resolve_place(*next);
            }
            return std::nullopt;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e);
            mcall && is_std_array_elem_member_call(mcall)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const llvm::StringRef name = md->getName();
            std::optional<int64_t> idx;
            if (name == "at") {
                idx = extract_const_array_index(mcall->getArg(0));
            } else if (name == "front") {
                idx = 0;
            } else if (name == "back") {
                const QualType recv_ty =
                    unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
                const QualType eff_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
                if (auto sz = get_std_array_size(eff_ty); sz && *sz > 0) {
                    idx = static_cast<int64_t>(*sz - 1);
                }
            }
            if (!idx) return std::nullopt;
            if (auto base_pk = extract_optional_member_receiver(mcall, st)) {
                if (auto next = base_pk->append(OptPlaceStep::make_index(*idx))) {
                    return st.resolve_place(*next);
                }
            }
            return std::nullopt;
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            int64_t get_idx = 0;
            if (is_std_array_get_call(call, &get_idx)) {
                const Expr* arr_expr = call->getArg(0);
                std::optional<OptPlaceKey> base_pk;
                if (is_this_object_expr(unwrap_place_identity(arr_expr))) {
                    base_pk = OptPlaceKey(nullptr);
                } else {
                    base_pk = extract_opt_place(arr_expr, /*allow_deref=*/true, st, depth + 1);
                }
                if (base_pk) {
                    if (auto next = base_pk->append(OptPlaceStep::make_index(get_idx))) {
                        return st.resolve_place(*next);
                    }
                }
                return std::nullopt;
            }
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
            if (!fd) return std::nullopt;
            fd = canonical_field_decl(fd);
            std::optional<OptPlaceKey> base_pk;
            if (me->isArrow()) {
                base_pk = extract_deref_place(me->getBase(), 0, /*allow_ptr_deref=*/true, st,
                                              depth + 1);
            } else {
                const Expr* base = strip_place_casts(me->getBase());
                if (!base) return std::nullopt;
                if (is_this_object_expr(base)) {
                    base_pk = OptPlaceKey(nullptr);
                } else {
                    base_pk = extract_opt_place(base, /*allow_deref=*/true, st, depth + 1);
                }
            }
            if (!base_pk) return std::nullopt;
            if (auto next = base_pk->append(OptPlaceStep::make_field(fd))) {
                return st.resolve_place(*next);
            }
            return std::nullopt;
        }
        return std::nullopt;
    }

    std::optional<OptPlaceKey> extract_optional_member_receiver(const CXXMemberCallExpr* mcall,
                                                                const OptCfgState& st) {
        if (!mcall) return std::nullopt;
        const Expr* callee = strip_transparent(mcall->getCallee());
        const auto* me = dyn_cast_or_null<MemberExpr>(callee);
        if (!me) return std::nullopt;
        const Expr* base = me->getBase();
        if (!base) return std::nullopt;
        if (me->isArrow()) {
            return extract_deref_place(base, 0, /*allow_ptr_deref=*/true, st, 0);
        }
        return extract_opt_place(base, true, st);
    }

    EngageState eval_optional_member_receiver(const CXXMemberCallExpr* mcall,
                                              const OptCfgState& st) {
        if (!mcall) return EngageState::MaybeEmpty;
        if (auto key = extract_optional_member_receiver(mcall, st)) {
            return st.lookup(*key);
        }
        const Expr* obj = mcall->getImplicitObjectArgument();
        if (!obj || obj->getType()->isPointerType()) return EngageState::MaybeEmpty;
        return eval_engagement(obj, st);
    }

    bool constrain_opt_place(const OptPlaceKey& raw_k, EngageState target, OptCfgState& st) {
        const OptPlaceKey k = st.resolve_place(raw_k);
        const EngageState cur = st.lookup(k);
        if (cur == EngageState::Empty && target == EngageState::Engaged) return false;
        if (cur == EngageState::Engaged && target == EngageState::Empty) return false;
        st.places[k] = target;
        return true;
    }

    std::optional<OptBoolPredicate> extract_opt_bool_predicate(const Expr* e,
                                                               const OptCfgState& st) {
        e = strip_bool_promotion(e);
        if (!e) return std::nullopt;

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            switch (cast->getCastKind()) {
                case CK_NoOp:
                case CK_LValueToRValue:
                case CK_UserDefinedConversion:
                    return extract_opt_bool_predicate(cast->getSubExpr(), st);
                default:
                    return std::nullopt;
            }
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_LNot) {
                if (auto inner = extract_opt_bool_predicate(uo->getSubExpr(), st)) {
                    std::swap(inner->on_true, inner->on_false);
                    return inner;
                }
            }
            return std::nullopt;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            const BinaryOperatorKind op = bo->getOpcode();
            if (op == BO_EQ || op == BO_NE) {
                const Expr* lhs = strip_bool_promotion(bo->getLHS());
                const Expr* rhs = strip_bool_promotion(bo->getRHS());
                if (auto lit = extract_bool_literal(rhs)) {
                    if (auto inner = extract_opt_bool_predicate(lhs, st)) {
                        const bool same = (op == BO_EQ) ? *lit : !*lit;
                        if (!same) std::swap(inner->on_true, inner->on_false);
                        return inner;
                    }
                }
                if (auto lit = extract_bool_literal(lhs)) {
                    if (auto inner = extract_opt_bool_predicate(rhs, st)) {
                        const bool same = (op == BO_EQ) ? *lit : !*lit;
                        if (!same) std::swap(inner->on_true, inner->on_false);
                        return inner;
                    }
                }
            }
            return std::nullopt;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXRecordDecl* rd = mcall->getRecordDecl();
            const QualType recv_ty = unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
            const QualType eff_obj_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
            if ((rd && is_optional_like_record(rd)) || is_optional_like_type(recv_ty)) {
                if (const CXXMethodDecl* md = mcall->getMethodDecl()) {
                    const bool is_has_value =
                        md->getIdentifier() && md->getName() == "has_value" &&
                        mcall->getNumArgs() == 0;
                    const bool is_bool_conv =
                        isa<CXXConversionDecl>(md) && md->getReturnType()->isBooleanType() &&
                        mcall->getNumArgs() == 0;
                    const bool is_not_op =
                        md->getOverloadedOperator() == OO_Exclaim && mcall->getNumArgs() == 0;
                    if (is_has_value || is_bool_conv || is_not_op) {
                        if (!is_std_optional_method_on_receiver(eff_obj_ty, md) &&
                            classify_custom_opt_observer_mutation(md, eff_obj_ty) !=
                                CustomOptObserverMutation::None) {
                            return std::nullopt;
                        }
                        if (auto pk = extract_optional_member_receiver(mcall, st)) {
                            if (is_not_op) {
                                return OptBoolPredicate{*pk, EngageState::Empty,
                                                        EngageState::Engaged};
                            }
                            return OptBoolPredicate{*pk, EngageState::Engaged,
                                                    EngageState::Empty};
                        }
                    }
                }
            }
            return std::nullopt;
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e)) {
            const OverloadedOperatorKind ook = ocall->getOperator();
            if (ook == OO_Exclaim && ocall->getNumArgs() == 1) {
                const QualType a0_ty = unwrap_call_receiver_type(ocall->getArg(0));
                const QualType eff_a0_ty = !a0_ty.isNull() ? a0_ty : ocall->getArg(0)->getType();
                if (is_optional_like_type(a0_ty) ||
                    is_optional_like_type(ocall->getArg(0)->getType())) {
                    const auto* md = dyn_cast_or_null<CXXMethodDecl>(ocall->getDirectCallee());
                    if (!md || is_std_optional_or_expected_type(eff_a0_ty)) {
                        return std::nullopt;
                    }
                    if (!is_std_optional_method_on_receiver(eff_a0_ty, md) &&
                        classify_custom_opt_observer_mutation(md, eff_a0_ty) !=
                            CustomOptObserverMutation::None) {
                        return std::nullopt;
                    }
                    if (auto pk = extract_opt_place(ocall->getArg(0), true, st)) {
                        return OptBoolPredicate{*pk, EngageState::Empty, EngageState::Engaged};
                    }
                }
            } else if ((ook == OO_EqualEqual || ook == OO_ExclaimEqual) &&
                       ocall->getNumArgs() == 2) {
                const Expr* opt_arg = nullptr;
                const TrustedOptEmptyCmpKind cmp_kind =
                    classify_trusted_std_opt_empty_cmp(ocall, opt_arg);
                if (cmp_kind != TrustedOptEmptyCmpKind::None && opt_arg) {
                    if (auto pk = extract_opt_place(opt_arg, true, st)) {
                        if (cmp_kind == TrustedOptEmptyCmpKind::StdNullopt) {
                            if (ook == OO_EqualEqual) {
                                return OptBoolPredicate{*pk, EngageState::Empty,
                                                        EngageState::Engaged};
                            }
                            return OptBoolPredicate{*pk, EngageState::Engaged, EngageState::Empty};
                        }
                        // Comparing with std::unexpected(...) establishes Empty only when
                        // equality holds; inequality leaves engagement unknown.
                        if (ook == OO_EqualEqual) {
                            return OptBoolPredicate{*pk, EngageState::Empty,
                                                    EngageState::MaybeEmpty};
                        }
                        return OptBoolPredicate{*pk, EngageState::MaybeEmpty, EngageState::Empty};
                    }
                }
            }
            return std::nullopt;
        }

        return std::nullopt;
    }

    bool refine_opt_condition(const Expr* cond,
                              bool truth,
                              OptCfgState& st,
                              const llvm::DenseSet<const Stmt*>* cfg_stmts = nullptr,
                              bool at_cfg_terminator = false) {
        cond = strip_bool_promotion(cond);
        if (!cond) return true;

        if (const auto* cast = dyn_cast<CastExpr>(cond)) {
            switch (cast->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_IntegralToBoolean:
                case CK_UserDefinedConversion:
                    return refine_opt_condition(cast->getSubExpr(), truth, st, cfg_stmts,
                                                at_cfg_terminator);
                default:
                    break;
            }
        }

        if (const auto* lit = dyn_cast<CXXBoolLiteralExpr>(cond)) {
            return lit->getValue() == truth;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(cond)) {
            if (uo->getOpcode() == UO_LNot) {
                return refine_opt_condition(uo->getSubExpr(), !truth, st, cfg_stmts,
                                            at_cfg_terminator);
            }
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(cond)) {
            const BinaryOperatorKind op = bo->getOpcode();
            if (op == BO_LAnd || op == BO_LOr) {
                const auto fit = st.expr_facts.find(bo);
                if (fit != st.expr_facts.end()) {
                    const LogicalExprFact& fact = fit->second;
                    const bool possible = truth ? fact.can_be_true : fact.can_be_false;
                    if (!possible) return false;
                    const auto& fact_places = truth ? fact.true_places : fact.false_places;
                    for (const auto& entry : fact_places) {
                        if (!constrain_opt_place(entry.first, entry.second, st)) {
                            return false;
                        }
                    }
                    return true;
                }
                if (at_cfg_terminator && cfg_stmts && !cfg_stmts->count(bo)) {
                    // Clang splits short-circuiting `&&`/`||` without materializing `bo` as a
                    // CFGStmt: reaching a terminator referencing `bo` means LHS already took its
                    // non-short-circuit edge and RHS just ran. Refine only RHS against the
                    // post-RHS state so stale LHS facts are never reapplied after RHS mutations.
                    return refine_opt_condition(bo->getRHS(), truth, st, cfg_stmts,
                                                at_cfg_terminator);
                }
                return true;
            }
            if (op == BO_Comma) {
                return refine_opt_condition(bo->getRHS(), truth, st, cfg_stmts, at_cfg_terminator);
            }
            if (op == BO_EQ || op == BO_NE) {
                const bool eq_holds = (op == BO_EQ) ? truth : !truth;
                const Expr* lhs = strip_bool_promotion(bo->getLHS());
                const Expr* rhs = strip_bool_promotion(bo->getRHS());
                if (auto lit = extract_bool_literal(rhs)) {
                    return refine_opt_condition(lhs, eq_holds ? *lit : !*lit, st, cfg_stmts,
                                                at_cfg_terminator);
                }
                if (auto lit = extract_bool_literal(lhs)) {
                    return refine_opt_condition(rhs, eq_holds ? *lit : !*lit, st, cfg_stmts,
                                                at_cfg_terminator);
                }
                return true;
            }
            if (op == BO_Assign) {
                return refine_opt_condition(bo->getLHS(), truth, st, cfg_stmts, at_cfg_terminator);
            }
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(cond)) {
            const OverloadedOperatorKind ook = ocall->getOperator();
            if (ook == OO_Exclaim && ocall->getNumArgs() == 1) {
                const QualType a0_ty = unwrap_call_receiver_type(ocall->getArg(0));
                const QualType eff_a0_ty = !a0_ty.isNull() ? a0_ty : ocall->getArg(0)->getType();
                if (is_optional_like_type(eff_a0_ty) ||
                    is_optional_like_type(ocall->getArg(0)->getType())) {
                    const auto* md = dyn_cast_or_null<CXXMethodDecl>(ocall->getDirectCallee());
                    if (!md || is_std_optional_or_expected_type(eff_a0_ty)) {
                        return true;
                    }
                    if (!is_std_optional_method_on_receiver(eff_a0_ty, md) &&
                        classify_custom_opt_observer_mutation(md, eff_a0_ty) !=
                            CustomOptObserverMutation::None) {
                        return true;
                    }
                    return refine_opt_condition(ocall->getArg(0), !truth, st, cfg_stmts,
                                                at_cfg_terminator);
                }
                return true;
            }
            if ((ook == OO_EqualEqual || ook == OO_ExclaimEqual) && ocall->getNumArgs() == 2) {
                const bool eq_holds = (ook == OO_EqualEqual) ? truth : !truth;
                const Expr* opt_arg = nullptr;
                const TrustedOptEmptyCmpKind cmp_kind =
                    classify_trusted_std_opt_empty_cmp(ocall, opt_arg);
                if (cmp_kind != TrustedOptEmptyCmpKind::None && opt_arg) {
                    if (auto pk = extract_opt_place(opt_arg, true, st)) {
                        if (cmp_kind == TrustedOptEmptyCmpKind::StdNullopt) {
                            return constrain_opt_place(
                                *pk, eq_holds ? EngageState::Empty : EngageState::Engaged, st);
                        }
                        // Comparing with std::unexpected(...) establishes Empty only when
                        // equality holds; inequality leaves engagement unknown.
                        if (eq_holds) {
                            return constrain_opt_place(*pk, EngageState::Empty, st);
                        }
                    }
                }
                return true;
            }
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(cond)) {
            const CXXRecordDecl* rd = mcall->getRecordDecl();
            const QualType recv_ty = unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
            const QualType eff_obj_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
            if ((rd && is_optional_like_record(rd)) || is_optional_like_type(recv_ty)) {
                if (const CXXMethodDecl* md = mcall->getMethodDecl()) {
                    const bool is_has_value =
                        md->getIdentifier() && md->getName() == "has_value" &&
                        mcall->getNumArgs() == 0;
                    const bool is_bool_conv =
                        isa<CXXConversionDecl>(md) && md->getReturnType()->isBooleanType() &&
                        mcall->getNumArgs() == 0;
                    const bool is_not_op =
                        md->getOverloadedOperator() == OO_Exclaim && mcall->getNumArgs() == 0;
                    if (is_has_value || is_bool_conv || is_not_op) {
                        if (!is_std_optional_method_on_receiver(eff_obj_ty, md) &&
                            classify_custom_opt_observer_mutation(md, eff_obj_ty) !=
                                CustomOptObserverMutation::None) {
                            return true;
                        }
                        const bool eff_truth = is_not_op ? !truth : truth;
                        if (auto pk = extract_optional_member_receiver(mcall, st)) {
                            return constrain_opt_place(
                                *pk, eff_truth ? EngageState::Engaged : EngageState::Empty, st);
                        }
                        const EngageState es = eval_optional_member_receiver(mcall, st);
                        if (es == EngageState::Empty && eff_truth) return false;
                        if (es == EngageState::Engaged && !eff_truth) return false;
                    }
                }
            }
            return true;
        }

        if (is_optional_like_type(cond->getType())) {
            if (auto pk = extract_opt_place(cond, true, st)) {
                return constrain_opt_place(
                    *pk, truth ? EngageState::Engaged : EngageState::Empty, st);
            }
            const EngageState es = eval_engagement(cond, st);
            if (es == EngageState::Empty && truth) return false;
            if (es == EngageState::Engaged && !truth) return false;
            return true;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(cond)) {
            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                const auto it = st.bool_facts.find(vd);
                if (it != st.bool_facts.end()) {
                    const OptBoolPredicate pred = it->second;
                    const EngageState implied = truth ? pred.on_true : pred.on_false;
                    if (implied != EngageState::MaybeEmpty) {
                        return constrain_opt_place(pred.target, implied, st);
                    }
                    return true;
                }
            }
        }

        return true;
    }

    static bool is_engagement_preserving_optional_op(QualType target_ty,
                                                     QualType arg_ty,
                                                     const CXXMethodDecl* md) {
        if (!md) {
            return target_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType() ==
                   arg_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        }
        if (const auto* ctor = dyn_cast<CXXConstructorDecl>(md)) {
            if (ctor->isCopyOrMoveConstructor()) return true;
        } else if (md->isCopyAssignmentOperator() || md->isMoveAssignmentOperator()) {
            return true;
        }

        const auto* target_spec = dyn_cast_or_null<ClassTemplateSpecializationDecl>(
            target_ty.getNonReferenceType()->getAsCXXRecordDecl());
        const auto* arg_spec = dyn_cast_or_null<ClassTemplateSpecializationDecl>(
            arg_ty.getNonReferenceType()->getAsCXXRecordDecl());
        if (!target_spec || !arg_spec) return false;

        const Decl* target_tmpl = target_spec->getSpecializedTemplate()->getCanonicalDecl();
        const Decl* arg_tmpl = arg_spec->getSpecializedTemplate()->getCanonicalDecl();
        if (target_tmpl != arg_tmpl) return false;

        // A converting optional/expected constructor or assignment operator must be a
        // member function template whose uninstantiated first parameter is itself a
        // specialization of the same optional/expected class template (e.g.,
        // `optional(const optional<U>&)`), rather than a value-forwarding template
        // parameter (`optional(U&&)`) or a non-template value constructor (`optional(T)`).
        const FunctionTemplateDecl* ftd = md->getPrimaryTemplate();
        if (!ftd) return false;
        const FunctionDecl* pat = ftd->getTemplatedDecl();
        if (!pat || pat->getNumParams() < 1) return false;
        const QualType pat_p0 =
            pat->getParamDecl(0)->getType().getNonReferenceType().getUnqualifiedType();
        if (const auto* tst = pat_p0->getAs<TemplateSpecializationType>()) {
            if (const TemplateDecl* td = tst->getTemplateName().getAsTemplateDecl()) {
                return td->getCanonicalDecl() == target_tmpl;
            }
        }
        return false;
    }

    EngageState eval_optional_construct(const CXXConstructExpr* ctor, const OptCfgState& st) {
        if (!is_std_optional_or_expected_type(ctor->getType())) {
            return EngageState::MaybeEmpty;
        }
        unsigned explicit_args = 0;
        const Expr* first_arg = nullptr;
        for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
            const Expr* arg = ctor->getArg(i);
            if (isa<CXXDefaultArgExpr>(arg)) continue;
            if (!first_arg) first_arg = arg;
            ++explicit_args;
        }
        if (explicit_args == 0) return default_construct_engagement(ctor->getType());
        if (first_arg && is_std_empty_ctor_or_assign_arg(ctor->getType(), first_arg->getType())) {
            return EngageState::Empty;
        }
        if (explicit_args == 1 && first_arg && is_optional_like_type(first_arg->getType())) {
            if (is_engagement_preserving_optional_op(ctor->getType(), first_arg->getType(),
                                                     ctor->getConstructor())) {
                return eval_engagement(first_arg, st);
            }
            return EngageState::Engaged;
        }
        return EngageState::Engaged;
    }

    bool is_non_mutating_opt_bool_cond(const Expr* cond) {
        cond = strip_bool_promotion(cond);
        while (const auto* cast = dyn_cast_or_null<CastExpr>(cond)) {
            switch (cast->getCastKind()) {
                case CK_LValueToRValue:
                case CK_NoOp:
                case CK_IntegralToBoolean:
                case CK_PointerToBoolean:
                case CK_FloatingToBoolean:
                case CK_UserDefinedConversion:
                    cond = strip_bool_promotion(cast->getSubExpr());
                    continue;
                default:
                    break;
            }
            break;
        }
        if (const auto* mcall = dyn_cast_or_null<CXXMemberCallExpr>(cond)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const QualType recv_ty = unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
            const QualType eff_obj_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
            if (md && !is_std_optional_method_on_receiver(eff_obj_ty, md) &&
                classify_custom_opt_observer_mutation(md, eff_obj_ty) !=
                    CustomOptObserverMutation::None) {
                return false;
            }
        }
        return true;
    }

    EngageState eval_bco_true_engagement(const BinaryConditionalOperator* bco,
                                         const OptCfgState& st) {
        const EngageState true_es = eval_engagement(bco->getTrueExpr(), st);
        if (true_es != EngageState::MaybeEmpty) return true_es;
        if (bco->getCommon() && is_optional_like_type(bco->getCommon()->getType()) &&
            is_non_mutating_opt_bool_cond(bco->getCond())) {
            return EngageState::Engaged;
        }
        return true_es;
    }

    EngageState eval_engagement(const Expr* e, const OptCfgState& st, unsigned depth = 0) {
        if (depth > 16) return EngageState::MaybeEmpty;
        e = strip_transparent(e);
        if (!e) return EngageState::MaybeEmpty;

        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
            const Expr* sub = die->getExpr();
            if (!sub) return EngageState::MaybeEmpty;
            const auto* cur_ctor = dyn_cast_or_null<CXXConstructorDecl>(current_opt_fn);
            const FieldDecl* fd = die->getField();
            const bool in_owning_ctor =
                cur_ctor && fd && cur_ctor->getParent() &&
                cur_ctor->getParent()->getCanonicalDecl() ==
                    fd->getParent()->getCanonicalDecl();
            if (!in_owning_ctor && expr_uses_cxx_this(sub)) {
                return EngageState::MaybeEmpty;
            }
            return eval_engagement(sub, st, depth + 1);
        }

        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            return eval_engagement(cast->getSubExpr(), st, depth + 1);
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref && is_optional_like_type(uo->getType())) {
                if (auto pk = extract_opt_place(uo, true, st)) {
                    return st.lookup(*pk);
                }
            }
            return EngageState::MaybeEmpty;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Assign || bo->getOpcode() == BO_Comma) {
                return eval_engagement(bo->getRHS(), st);
            }
            return EngageState::MaybeEmpty;
        }

        if (const auto* cond_op = dyn_cast<ConditionalOperator>(e)) {
            const auto fit = st.ternary_facts.find(cond_op);
            if (fit != st.ternary_facts.end()) {
                return fit->second.state;
            }
            if (auto lit = extract_bool_literal(cond_op->getCond())) {
                return eval_engagement(*lit ? cond_op->getTrueExpr() : cond_op->getFalseExpr(), st);
            }
            return join_engage(eval_engagement(cond_op->getTrueExpr(), st),
                               eval_engagement(cond_op->getFalseExpr(), st));
        }

        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
            const auto fit = st.ternary_facts.find(bco);
            if (fit != st.ternary_facts.end()) {
                return fit->second.state;
            }
            if (auto lit = extract_bool_literal(bco->getCommon())) {
                return *lit ? eval_bco_true_engagement(bco, st)
                            : eval_engagement(bco->getFalseExpr(), st);
            }
            return join_engage(eval_bco_true_engagement(bco, st),
                               eval_engagement(bco->getFalseExpr(), st));
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            if (is_std_optional_or_expected_type(ctor->getType())) {
                return eval_optional_construct(ctor, st);
            }
            return EngageState::MaybeEmpty;
        }

        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) sem = ile;
            if (is_std_optional_or_expected_type(sem->getType())) {
                if (sem->getNumInits() == 0) return default_construct_engagement(sem->getType());
                if (sem->getNumInits() == 1) {
                    const Expr* init0 = sem->getInit(0);
                    if (is_std_empty_ctor_or_assign_arg(sem->getType(), init0->getType())) {
                        return EngageState::Empty;
                    }
                    if (is_optional_like_type(init0->getType())) {
                        if (is_engagement_preserving_optional_op(sem->getType(), init0->getType(),
                                                                 nullptr)) {
                            return eval_engagement(init0, st, depth + 1);
                        }
                        return EngageState::Engaged;
                    }
                    return EngageState::Engaged;
                }
                return EngageState::Engaged;
            }
            return EngageState::MaybeEmpty;
        }

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const QualType recv_ty = unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
            const QualType eff_obj_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
            if (md && is_std_optional_method_on_receiver(eff_obj_ty, md) &&
                md->getOverloadedOperator() == OO_Equal && mcall->getNumArgs() == 1) {
                if (auto pk = extract_optional_member_receiver(mcall, st)) {
                    return st.lookup(*pk);
                }
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(e)) {
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->getIdentifier()) {
                    const llvm::StringRef name = callee->getName();
                    if (callee->isInStdNamespace() && (name == "move" || name == "forward") &&
                        call->getNumArgs() == 1) {
                        return eval_engagement(call->getArg(0), st);
                    }
                    if (name == "make_optional" &&
                        (callee->isInStdNamespace() ||
                         is_in_std_subnamespace(callee, "experimental")) &&
                        is_system_header_loc(callee->getLocation()) &&
                        is_std_optional_or_expected_type(call->getType())) {
                        return EngageState::Engaged;
                    }
                }
            }
            if (is_optional_like_type(call->getType())) {
                if (auto pk = extract_opt_place(call, true, st)) {
                    return st.lookup(*pk);
                }
            }
            return EngageState::MaybeEmpty;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (is_optional_like_type(ase->getType())) {
                if (auto pk = extract_opt_place(ase, true, st)) {
                    return st.lookup(*pk);
                }
            }
            return EngageState::MaybeEmpty;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (is_optional_like_type(dre->getType())) {
                if (auto pk = extract_opt_place(dre, true, st)) {
                    return st.lookup(*pk);
                }
            }
            return EngageState::MaybeEmpty;
        }

        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (is_optional_like_type(me->getType())) {
                if (auto pk = extract_opt_place(me, true, st)) {
                    return st.lookup(*pk);
                }
            }
            return EngageState::MaybeEmpty;
        }

        if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
            return eval_engagement(fce->getSubExpr(), st);
        }

        return EngageState::MaybeEmpty;
    }

    void check_optional_unwrap(EngageState es, SourceLocation loc, SourceRange range) {
        if (es == EngageState::Engaged) return;
        if (opt_diag_loc_override.isValid()) {
            loc = opt_diag_loc_override;
            range = opt_diag_range_override.isValid() ? opt_diag_range_override : SourceRange(loc);
        }
        report(loc, range, kOptionalUnwrap, kWarnOptionalUnwrap);
    }

    void record_escaped_opt_places(const Expr* e, OptCfgState& st, unsigned depth = 0) {
        if (!e || depth > 16) return;
        e = strip_place_casts(e);
        if (!e) return;
        if (const Expr* decayed = unwrap_array_decay(e)) {
            e = decayed;
        }

        const QualType ety = e->getType().getNonReferenceType();
        if (is_optional_like_type(ety)) {
            if (auto pk = extract_opt_place(e, true, st)) {
                st.escaped_places.insert(*pk);
                return;
            }
        } else if (ety->isArrayType() || is_std_array_type(ety)) {
            const QualType elem_ty =
                ety->isArrayType() ? context.getBaseElementType(ety) : get_std_array_elem_type(ety);
            const bool is_const_elem = !elem_ty.isNull() && elem_ty.isConstQualified() &&
                                       !record_has_const_mutable_state(elem_ty);
            if (!is_const_elem) {
                if (auto pk = extract_opt_place(e, true, st)) {
                    st.escaped_places.insert(*pk);
                    return;
                }
            }
        } else if (const RecordDecl* rd = ety->getAsRecordDecl()) {
            const bool is_const_rec = ety.isConstQualified();
            if (is_this_object_expr(e)) {
                const auto* cur_md = dyn_cast_or_null<CXXMethodDecl>(current_opt_fn);
                const RecordDecl* self_rd =
                    (cur_md && cur_md->getParent()) ? cur_md->getParent() : rd;
                record_escaped_opt_fields_of_record(
                    OptPlaceKey(nullptr), self_rd, st, 0,
                    /*mutable_only=*/is_const_rec || (cur_md && cur_md->isConst()));
                return;
            }
            if (auto pk = extract_opt_place(e, true, st)) {
                record_escaped_opt_fields_of_record(*pk, rd, st, 0,
                                                    /*mutable_only=*/is_const_rec);
                return;
            }
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            record_escaped_opt_places(strip_ptr_arith_base(ase->getBase()), st, depth + 1);
            return;
        }
        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(e);
            ocall && is_std_array_subscript_call(ocall)) {
            record_escaped_opt_places(ocall->getArg(0), st, depth + 1);
            return;
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(e);
            mcall && (is_std_array_elem_member_call(mcall) ||
                      is_std_array_iter_or_data_call(mcall))) {
            record_escaped_opt_places(mcall->getImplicitObjectArgument(), st, depth + 1);
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(e); call && is_std_array_get_call(call)) {
            record_escaped_opt_places(call->getArg(0), st, depth + 1);
            return;
        }
        if (const auto* cond_op = dyn_cast<ConditionalOperator>(e)) {
            record_escaped_opt_places(cond_op->getTrueExpr(), st, depth + 1);
            record_escaped_opt_places(cond_op->getFalseExpr(), st, depth + 1);
            return;
        }
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
            record_escaped_opt_places(bco->getCommon(), st, depth + 1);
            record_escaped_opt_places(bco->getFalseExpr(), st, depth + 1);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                record_escaped_opt_places(bo->getRHS(), st, depth + 1);
            } else if (bo->getOpcode() == BO_Assign) {
                record_escaped_opt_places(bo->getLHS(), st, depth + 1);
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            for (const Expr* arg : call->arguments()) {
                record_escaped_opt_places(arg, st, depth + 1);
            }
            return;
        }
        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            record_escaped_opt_places(cast->getSubExpr(), st, depth + 1);
            return;
        }
    }

    void invalidate_escaped_bools_in_expr(const Expr* e,
                                          OptCfgState& st,
                                          bool mark_escaped = false,
                                          unsigned depth = 0) {
        if (!e || depth > 16) return;
        e = strip_place_casts(e);
        if (!e) return;

        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                const OptPlaceKey resolved = st.resolve_place(OptPlaceKey(vd));
                const ValueDecl* target_vd =
                    (!resolved.has_steps() && resolved.base) ? resolved.base : vd;
                st.bool_facts.erase(vd);
                st.bool_facts.erase(target_vd);
                if (mark_escaped) {
                    st.escaped_bools.insert(target_vd);
                } else {
                    if (st.is_untracked_ref_or_ptr_base(target_vd) ||
                        st.is_by_ref_capture_base(target_vd)) {
                        st.invalidate_aliasing_bools_for_indirect_write(target_vd);
                    } else if (OptCfgState::is_global_var(target_vd) ||
                               st.escaped_bools.count(target_vd)) {
                        st.invalidate_untracked_bool_refs(target_vd);
                    }
                }
            }
            return;
        }
        if (const auto* cond_op = dyn_cast<ConditionalOperator>(e)) {
            invalidate_escaped_bools_in_expr(cond_op->getTrueExpr(), st, mark_escaped, depth + 1);
            invalidate_escaped_bools_in_expr(cond_op->getFalseExpr(), st, mark_escaped, depth + 1);
            return;
        }
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
            invalidate_escaped_bools_in_expr(bco->getCommon(), st, mark_escaped, depth + 1);
            invalidate_escaped_bools_in_expr(bco->getFalseExpr(), st, mark_escaped, depth + 1);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                invalidate_escaped_bools_in_expr(bo->getRHS(), st, mark_escaped, depth + 1);
            } else if (bo->getOpcode() == BO_Assign || bo->isCompoundAssignmentOp()) {
                invalidate_escaped_bools_in_expr(bo->getLHS(), st, mark_escaped, depth + 1);
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            for (const Expr* arg : call->arguments()) {
                invalidate_escaped_bools_in_expr(arg, st, mark_escaped, depth + 1);
            }
            return;
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            if (mark_escaped) {
                st.invalidate_escaped_bools();
            } else {
                st.invalidate_aliasing_bools_for_indirect_write();
            }
            if (const Expr* ptr = strip_ptr_arith_base(ase->getBase())) {
                if (const Expr* addr_target = unwrap_addr_of_expr(ptr)) {
                    invalidate_escaped_bools_in_expr(addr_target, st, mark_escaped, depth + 1);
                }
            }
            return;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref) {
                if (mark_escaped) {
                    st.invalidate_escaped_bools();
                } else {
                    st.invalidate_aliasing_bools_for_indirect_write();
                }
                if (const Expr* ptr = strip_ptr_arith_base(uo->getSubExpr())) {
                    if (const Expr* addr_target = unwrap_addr_of_expr(ptr)) {
                        invalidate_escaped_bools_in_expr(addr_target, st, mark_escaped, depth + 1);
                    }
                }
            } else if (uo->isIncrementDecrementOp()) {
                invalidate_escaped_bools_in_expr(uo->getSubExpr(), st, mark_escaped, depth + 1);
            }
            return;
        }
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            if (!mark_escaped) {
                const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
                if ((fd && fd->getType()->isReferenceType()) || me->isArrow()) {
                    st.invalidate_aliasing_bools_for_indirect_write();
                } else {
                    const auto pk = extract_opt_place(me, true, st);
                    if (!pk || st.is_external_place(*pk)) {
                        st.invalidate_untracked_bool_refs();
                    }
                }
            }
            return;
        }
        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            invalidate_escaped_bools_in_expr(cast->getSubExpr(), st, mark_escaped, depth + 1);
            return;
        }
    }

    void invalidate_indirect_bool_write_target(const Expr* ptr_expr, OptCfgState& st) {
        st.invalidate_aliasing_bools_for_indirect_write();
        if (const Expr* base = strip_ptr_arith_base(ptr_expr)) {
            if (const Expr* addr_target = unwrap_addr_of_expr(base)) {
                invalidate_escaped_bools_in_expr(addr_target, st);
            }
        }
    }

    void record_deep_indirect_opt_types(QualType qt,
                                        OptCfgState& st,
                                        bool seen_indirection,
                                        bool mutable_only,
                                        unsigned depth = 0) {
        if (qt.isNull() || depth > 8) return;
        const bool is_ref = qt->isReferenceType();
        if (is_ref) {
            const QualType rty = qt.getNonReferenceType();
            if (rty->isPointerType()) {
                const QualType pty = rty->getPointeeType();
                record_deep_indirect_opt_types(pty, st, /*seen_indirection=*/true,
                                               /*mutable_only=*/pty.isConstQualified(), depth + 1);
                return;
            }
            record_deep_indirect_opt_types(rty, st, /*seen_indirection=*/true,
                                           /*mutable_only=*/rty.isConstQualified(), depth + 1);
            return;
        }
        qt = context.getBaseElementType(qt);
        if (qt.isNull()) return;
        if (qt->isPointerType()) {
            const QualType pty = qt->getPointeeType();
            record_deep_indirect_opt_types(pty, st, /*seen_indirection=*/true,
                                           /*mutable_only=*/pty.isConstQualified(), depth + 1);
            return;
        }
        if (is_optional_like_type(qt)) {
            if (seen_indirection && !mutable_only && !qt.isConstQualified()) {
                const QualType canon = qt.getCanonicalType().getUnqualifiedType();
                if (!canon.isNull()) {
                    st.escaped_indirect_opt_types.insert(canon.getTypePtr());
                }
            }
            if (is_std_optional_or_expected_type(qt)) {
                return;
            }
        }
        const RecordDecl* rd = qt->getAsRecordDecl();
        if (!rd) return;
        rd = rd->getDefinition();
        if (!rd || !rd->isCompleteDefinition() || rd->isInvalidDecl()) return;
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                record_deep_indirect_opt_types(base.getType(), st, seen_indirection, mutable_only,
                                               depth + 1);
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            const QualType raw_fty = fd->getType();
            if (raw_fty->isReferenceType() || raw_fty->isPointerType()) {
                record_deep_indirect_opt_types(raw_fty, st, /*seen_indirection=*/true,
                                               /*mutable_only=*/false, depth + 1);
                continue;
            }
            const bool next_mut_only = seen_indirection && mutable_only && !fd->isMutable();
            record_deep_indirect_opt_types(raw_fty, st, seen_indirection, next_mut_only,
                                           depth + 1);
        }
    }

    void record_escaped_opt_fields_of_record(const OptPlaceKey& base_pk,
                                             const RecordDecl* rd,
                                             OptCfgState& st,
                                             unsigned depth = 0,
                                             bool mutable_only = false,
                                             bool include_root = true) {
        if (!rd || depth > 8) return;
        rd = rd->getDefinition();
        if (!rd || !rd->isCompleteDefinition() || rd->isInvalidDecl()) return;

        if (include_root) {
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd);
                cxx_rd && is_optional_like_record(cxx_rd) &&
                (!mutable_only ||
                 (!is_std_optional_or_expected_record(cxx_rd) &&
                  record_has_const_mutable_state(context.getCanonicalTagType(cxx_rd))))) {
                st.escaped_places.insert(base_pk);
            }
        }

        const unsigned base_d = base_pk.depth();
        for (const auto& entry : st.places) {
            const OptPlaceKey& pk = entry.first;
            if (!include_root && pk == base_pk) continue;
            if (!base_pk.is_prefix_of(pk)) continue;
            if (const FieldDecl* leaf_fd = pk.leaf_field()) {
                const QualType lty = leaf_fd->getType().getNonReferenceType();
                const bool leaf_const =
                    lty->isPointerType() ? lty->getPointeeType().isConstQualified()
                                         : lty.isConstQualified();
                if (leaf_const) continue;
            }
            if (mutable_only) {
                bool has_mutable_sub = false;
                const unsigned pd = pk.depth();
                for (unsigned i = base_d; i < pd; ++i) {
                    if (pk.steps[i].is_field() &&
                        is_field_mutable_through_const(pk.steps[i].field)) {
                        has_mutable_sub = true;
                        break;
                    }
                }
                if (!has_mutable_sub && st.has_pointer_step(pk, base_d)) {
                    has_mutable_sub = true;
                }
                if (!has_mutable_sub) continue;
            }
            st.escaped_places.insert(pk);
        }

        if (base_d >= OptPlaceKey::kMaxSteps) return;

        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (const CXXRecordDecl* base_rd = base.getType()->getAsCXXRecordDecl()) {
                    record_escaped_opt_fields_of_record(base_pk, base_rd, st, depth + 1,
                                                        mutable_only, include_root);
                }
            }
        }

        for (const FieldDecl* fd : rd->fields()) {
            const QualType raw_fty = fd->getType();
            const FieldDecl* can_fd = canonical_field_decl(fd);
            const auto opt_field_pk = base_pk.append(OptPlaceStep::make_field(can_fd));
            if (!opt_field_pk) continue;
            const OptPlaceKey field_pk = *opt_field_pk;
            const bool can_recurse = field_pk.depth() < OptPlaceKey::kMaxSteps;
            if (raw_fty->isPointerType()) {
                const QualType pty = raw_fty->getPointeeType();
                if (is_optional_like_type(pty)) {
                    if (!pty.isConstQualified()) {
                        st.escaped_places.insert(field_pk);
                    }
                } else if (can_recurse) {
                    if (const RecordDecl* sub_rd = pty->getAsRecordDecl()) {
                        record_escaped_opt_fields_of_record(field_pk, sub_rd, st, depth + 1,
                                                            /*mutable_only=*/pty.isConstQualified());
                    }
                }
                continue;
            }
            const QualType fty = raw_fty.getNonReferenceType();
            const bool is_ref_field = raw_fty->isReferenceType();
            if (is_ref_field && fty->isPointerType()) {
                const QualType pty = fty->getPointeeType();
                if (is_optional_like_type(pty)) {
                    if (!pty.isConstQualified()) {
                        st.escaped_places.insert(field_pk);
                    }
                } else if (can_recurse) {
                    if (const RecordDecl* sub_rd = pty->getAsRecordDecl()) {
                        record_escaped_opt_fields_of_record(field_pk, sub_rd, st, depth + 1,
                                                            /*mutable_only=*/pty.isConstQualified());
                    }
                }
                continue;
            }
            const bool next_mutable_only =
                is_ref_field ? fty.isConstQualified() : (mutable_only && !fd->isMutable());
            if (is_optional_like_type(fty)) {
                if (!fty.isConstQualified() && !next_mutable_only) {
                    st.escaped_places.insert(field_pk);
                }
            } else if (fty->isArrayType() || is_std_array_type(fty)) {
                const QualType elem_ty = fty->isArrayType() ? context.getBaseElementType(fty)
                                                            : get_std_array_elem_type(fty);
                if (!elem_ty.isNull() &&
                    (!next_mutable_only || record_has_const_mutable_state(elem_ty)) &&
                    (!elem_ty.isConstQualified() || record_has_const_mutable_state(elem_ty))) {
                    if (is_optional_like_type(elem_ty) || elem_ty->getAsRecordDecl() ||
                        elem_ty->isPointerType()) {
                        st.escaped_places.insert(field_pk);
                    }
                }
            } else if (can_recurse) {
                if (const RecordDecl* sub_rd = fty->getAsRecordDecl()) {
                    const bool sub_mutable_only = next_mutable_only || fty.isConstQualified();
                    record_escaped_opt_fields_of_record(field_pk, sub_rd, st, depth + 1,
                                                        sub_mutable_only);
                }
            }
        }
    }

    // Records optional places reachable through at least one reference or pointer
    // indirection inside a record/array when it is copied or captured by value.
    // Plain value fields are NOT escaped unless reached through a ref/ptr indirection.
    void record_escaped_indirect_opt_fields_of_record(const OptPlaceKey& base_pk,
                                                      const RecordDecl* rd,
                                                      OptCfgState& st,
                                                      unsigned depth = 0) {
        if (!rd || depth > 8) return;
        rd = rd->getDefinition();
        if (!rd || !rd->isCompleteDefinition() || rd->isInvalidDecl()) return;

        if (base_pk.depth() >= OptPlaceKey::kMaxSteps) {
            record_deep_indirect_opt_types(context.getCanonicalTagType(rd), st,
                                           /*seen_indirection=*/false,
                                           /*mutable_only=*/false, depth + 1);
            return;
        }

        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (const CXXRecordDecl* base_rd = base.getType()->getAsCXXRecordDecl()) {
                    record_escaped_indirect_opt_fields_of_record(base_pk, base_rd, st, depth + 1);
                }
            }
        }

        for (const FieldDecl* fd : rd->fields()) {
            const QualType raw_fty = fd->getType();
            const FieldDecl* can_fd = canonical_field_decl(fd);
            const auto opt_field_pk = base_pk.append(OptPlaceStep::make_field(can_fd));
            if (!opt_field_pk) continue;
            const OptPlaceKey field_pk = *opt_field_pk;
            const bool can_recurse = field_pk.depth() < OptPlaceKey::kMaxSteps;

            if (raw_fty->isPointerType()) {
                const QualType pty = raw_fty->getPointeeType();
                if (is_optional_like_type(pty)) {
                    if (!pty.isConstQualified()) {
                        st.escaped_places.insert(field_pk);
                    }
                } else if (can_recurse) {
                    if (const RecordDecl* sub_rd = pty->getAsRecordDecl()) {
                        record_escaped_opt_fields_of_record(field_pk, sub_rd, st, depth + 1,
                                                            /*mutable_only=*/pty.isConstQualified());
                    }
                } else {
                    record_deep_indirect_opt_types(pty, st, /*seen_indirection=*/true,
                                                   /*mutable_only=*/pty.isConstQualified(),
                                                   depth + 1);
                }
                continue;
            }

            if (raw_fty->isReferenceType()) {
                const QualType rty = raw_fty.getNonReferenceType();
                if (rty->isPointerType()) {
                    const QualType pty = rty->getPointeeType();
                    if (is_optional_like_type(pty)) {
                        if (!pty.isConstQualified()) {
                            st.escaped_places.insert(field_pk);
                        }
                    } else if (can_recurse) {
                        if (const RecordDecl* sub_rd = pty->getAsRecordDecl()) {
                            record_escaped_opt_fields_of_record(
                                field_pk, sub_rd, st, depth + 1,
                                /*mutable_only=*/pty.isConstQualified());
                        }
                    } else {
                        record_deep_indirect_opt_types(pty, st, /*seen_indirection=*/true,
                                                       /*mutable_only=*/pty.isConstQualified(),
                                                       depth + 1);
                    }
                } else if (is_optional_like_type(rty)) {
                    if (!rty.isConstQualified()) {
                        st.escaped_places.insert(field_pk);
                    }
                } else if (can_recurse) {
                    if (const RecordDecl* sub_rd = rty->getAsRecordDecl()) {
                        record_escaped_opt_fields_of_record(field_pk, sub_rd, st, depth + 1,
                                                            /*mutable_only=*/rty.isConstQualified());
                    }
                } else {
                    record_deep_indirect_opt_types(rty, st, /*seen_indirection=*/true,
                                                   /*mutable_only=*/rty.isConstQualified(),
                                                   depth + 1);
                }
                continue;
            }

            const QualType elem_ty = context.getBaseElementType(raw_fty);
            if (!elem_ty.isNull() && elem_ty->isPointerType()) {
                const QualType pty = elem_ty->getPointeeType();
                record_deep_indirect_opt_types(pty, st, /*seen_indirection=*/true,
                                               /*mutable_only=*/pty.isConstQualified(), depth + 1);
                continue;
            }
            if (!elem_ty.isNull() && !is_std_optional_or_expected_type(elem_ty)) {
                if (const RecordDecl* sub_rd = elem_ty->getAsRecordDecl()) {
                    if (can_recurse) {
                        record_escaped_indirect_opt_fields_of_record(field_pk, sub_rd, st,
                                                                     depth + 1);
                    } else {
                        record_deep_indirect_opt_types(elem_ty, st, /*seen_indirection=*/false,
                                                       /*mutable_only=*/false, depth + 1);
                    }
                }
            }
        }
    }

    void record_escaped_indirect_opt_fields_from_expr(const Expr* e,
                                                      OptCfgState& st,
                                                      unsigned depth = 0) {
        if (!e || depth > 16) return;
        e = unwrap_place_identity(e);
        if (!e) return;

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            if (ctor->getConstructor() && ctor->getConstructor()->isCopyOrMoveConstructor() &&
                ctor->getNumArgs() >= 1) {
                record_escaped_indirect_opt_fields_from_expr(ctor->getArg(0), st, depth + 1);
            }
            return;
        }
        if (const auto* cond_op = dyn_cast<ConditionalOperator>(e)) {
            record_escaped_indirect_opt_fields_from_expr(cond_op->getTrueExpr(), st, depth + 1);
            record_escaped_indirect_opt_fields_from_expr(cond_op->getFalseExpr(), st, depth + 1);
            return;
        }
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
            record_escaped_indirect_opt_fields_from_expr(bco->getCommon(), st, depth + 1);
            record_escaped_indirect_opt_fields_from_expr(bco->getFalseExpr(), st, depth + 1);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                record_escaped_indirect_opt_fields_from_expr(bo->getRHS(), st, depth + 1);
            } else if (bo->getOpcode() == BO_Assign) {
                record_escaped_indirect_opt_fields_from_expr(bo->getLHS(), st, depth + 1);
            }
            return;
        }

        const QualType ety = context.getBaseElementType(e->getType().getNonReferenceType());
        if (ety.isNull() || is_std_optional_or_expected_type(ety)) return;
        const RecordDecl* rd = ety->getAsRecordDecl();
        if (!rd) return;

        if (is_this_object_expr(e)) {
            const auto* cur_md = dyn_cast_or_null<CXXMethodDecl>(current_opt_fn);
            const RecordDecl* self_rd =
                (cur_md && cur_md->getParent()) ? cur_md->getParent() : rd;
            record_escaped_indirect_opt_fields_of_record(OptPlaceKey(nullptr), self_rd, st);
            return;
        }
        if (auto pk = extract_opt_place(e, true, st)) {
            record_escaped_indirect_opt_fields_of_record(*pk, rd, st);
        } else {
            record_deep_indirect_opt_types(ety, st, /*seen_indirection=*/false,
                                           /*mutable_only=*/false);
        }
    }

    void invalidate_or_escape_enclosing_custom_opts(const Expr* e,
                                                    OptCfgState& st,
                                                    bool invalidate_now,
                                                    bool mark_escaped,
                                                    bool mutable_only = false,
                                                    unsigned rec_depth = 0) {
        if (!e || (!invalidate_now && !mark_escaped) || rec_depth > 16) return;
        const Expr* start = unwrap_place_identity(e);
        if (!start) return;
        if (const auto* cond_op = dyn_cast<ConditionalOperator>(start)) {
            invalidate_or_escape_enclosing_custom_opts(cond_op->getTrueExpr(), st, invalidate_now,
                                                       mark_escaped, mutable_only, rec_depth + 1);
            invalidate_or_escape_enclosing_custom_opts(cond_op->getFalseExpr(), st, invalidate_now,
                                                       mark_escaped, mutable_only, rec_depth + 1);
            return;
        }
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(start)) {
            invalidate_or_escape_enclosing_custom_opts(bco->getCommon(), st, invalidate_now,
                                                       mark_escaped, mutable_only, rec_depth + 1);
            invalidate_or_escape_enclosing_custom_opts(bco->getFalseExpr(), st, invalidate_now,
                                                       mark_escaped, mutable_only, rec_depth + 1);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(start)) {
            if (bo->getOpcode() == BO_Comma) {
                invalidate_or_escape_enclosing_custom_opts(bo->getRHS(), st, invalidate_now,
                                                           mark_escaped, mutable_only,
                                                           rec_depth + 1);
                return;
            }
            if (bo->getOpcode() == BO_Assign || bo->isCompoundAssignmentOp()) {
                invalidate_or_escape_enclosing_custom_opts(bo->getLHS(), st, invalidate_now,
                                                           mark_escaped, mutable_only,
                                                           rec_depth + 1);
                return;
            }
        }
        if (const Expr* decayed = unwrap_array_decay(start)) {
            start = decayed;
        }
        if (!start) return;

        if (mutable_only) {
            bool can_mutate_through_const = record_has_const_mutable_state(start->getType());
            if (!can_mutate_through_const) {
                if (const auto* me = dyn_cast<MemberExpr>(start)) {
                    if (const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl())) {
                        can_mutate_through_const = is_field_mutable_through_const(fd);
                    }
                }
            }
            if (!can_mutate_through_const) return;
        }

        auto handle_enc_place = [&](const OptPlaceKey& enc_pk) {
            const QualType enc_ty = st.place_object_type(enc_pk);
            if (!is_optional_like_type(enc_ty) || is_std_optional_or_expected_type(enc_ty)) {
                return;
            }
            if (invalidate_now) {
                st.set_place(enc_pk, EngageState::MaybeEmpty);
            }
            if (mark_escaped) {
                st.escaped_places.insert(enc_pk);
                st.external_backed_places.insert(enc_pk);
            }
        };

        auto handle_enc_expr = [&](const Expr* enc_expr, bool allow_deref) {
            if (auto enc_pk = extract_opt_place(enc_expr, allow_deref, st)) {
                handle_enc_place(*enc_pk);
                return;
            }
            if (invalidate_now) {
                invalidate_receiver_object(enc_expr, st);
            }
            if (mark_escaped) {
                record_escaped_opt_places(enc_expr, st);
            }
        };

        auto check_strict_ancestors_of_key = [&](const OptPlaceKey& full_pk) {
            const unsigned full_d = full_pk.depth();
            if (full_d == 0) return;
            // Walk strict ancestor prefixes from innermost to outermost, stopping before
            // crossing a pointer dereference strictly between the ancestor and the mutated leaf.
            QualType step_tys[OptPlaceKey::kMaxSteps];
            bool step_is_ptr[OptPlaceKey::kMaxSteps] = {};
            QualType cur_ty = full_pk.base ? full_pk.base->getType() : st.current_this_type;
            for (unsigned i = 0; i < full_d; ++i) {
                cur_ty = step_place_type(cur_ty, full_pk.steps[i], nullptr, &step_is_ptr[i]);
                step_tys[i] = cur_ty;
            }
            (void)step_tys;
            OptPlaceKey anc = full_pk;
            for (unsigned anc_d = full_d; anc_d > 0; --anc_d) {
                // Step `anc_d - 1` moves from depth `anc_d - 1` to `anc_d`.
                // If an intermediate step strictly before the leaf (`anc_d < full_d`) was a
                // pointer, then mutating the leaf writes through that pointer rather than
                // directly mutating the ancestor's own backing member.
                if (anc_d < full_d && step_is_ptr[anc_d - 1]) {
                    break;
                }
                anc = anc.parent();
                handle_enc_place(anc);
            }
        };

        if (auto pk = extract_opt_place(start, /*allow_deref=*/false, st)) {
            check_strict_ancestors_of_key(*pk);
        }

        const Expr* cur = start;
        for (unsigned depth = 0; cur && depth < 16; ++depth) {
            if (const Expr* decayed = unwrap_array_decay(cur)) {
                cur = decayed;
                continue;
            }
            if (const auto* me = dyn_cast<MemberExpr>(cur)) {
                const Expr* base = strip_place_casts(me->getBase());
                if (!base) break;
                if (me->isArrow()) {
                    if (const Expr* addr = unwrap_addr_of_expr(base)) {
                        const Expr* clean_addr = unwrap_place_identity(addr);
                        if (!clean_addr) break;
                        const QualType bty = clean_addr->getType().getNonReferenceType();
                        if (is_optional_like_type(bty) && !is_std_optional_or_expected_type(bty)) {
                            handle_enc_expr(clean_addr, /*allow_deref=*/true);
                        }
                        cur = clean_addr;
                        continue;
                    }
                    if (is_this_object_expr(base)) {
                        handle_enc_place(OptPlaceKey(nullptr));
                        break;
                    }
                    const QualType bty = base->getType().getNonReferenceType();
                    if (bty->isPointerType()) {
                        const QualType pty = bty->getPointeeType();
                        if (is_optional_like_type(pty) && !is_std_optional_or_expected_type(pty)) {
                            if (auto enc_pk = extract_deref_place(base, 0,
                                                                  /*allow_ptr_deref=*/true, st,
                                                                  0)) {
                                handle_enc_place(*enc_pk);
                            } else {
                                handle_enc_expr(base, /*allow_deref=*/false);
                            }
                        }
                    }
                    break;
                }
                const Expr* clean_base = unwrap_place_identity(base);
                if (!clean_base) break;
                if (is_this_object_expr(clean_base)) {
                    handle_enc_place(OptPlaceKey(nullptr));
                    break;
                }
                const QualType bty = clean_base->getType().getNonReferenceType();
                if (is_optional_like_type(bty) && !is_std_optional_or_expected_type(bty)) {
                    handle_enc_expr(clean_base, /*allow_deref=*/true);
                }
                cur = clean_base;
                continue;
            }
            if (const auto* ase = dyn_cast<ArraySubscriptExpr>(cur)) {
                const Expr* raw_base = strip_place_casts(ase->getBase());
                const Expr* ptr_base = strip_ptr_arith_base(raw_base);
                if (const Expr* decayed = unwrap_array_decay(ptr_base ? ptr_base : raw_base)) {
                    cur = decayed;
                    continue;
                }
                if (raw_base && raw_base->getType().getNonReferenceType()->isArrayType()) {
                    cur = unwrap_place_identity(raw_base);
                    continue;
                }
                if (const auto* dmcall =
                        dyn_cast_or_null<CXXMemberCallExpr>(ptr_base ? ptr_base : raw_base);
                    dmcall && (is_std_array_iter_or_data_call(dmcall) ||
                               is_std_container_mutable_handle_call(dmcall))) {
                    cur = unwrap_place_identity(dmcall->getImplicitObjectArgument());
                    continue;
                }
                break;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(cur);
                uo && uo->getOpcode() == UO_Deref) {
                if (const Expr* addr = unwrap_addr_of_expr(uo->getSubExpr())) {
                    cur = unwrap_place_identity(addr);
                    continue;
                }
                const Expr* sub = strip_ptr_arith_base(strip_place_casts(uo->getSubExpr()));
                if (const auto* dmcall = dyn_cast_or_null<CXXMemberCallExpr>(sub);
                    dmcall && (is_std_array_iter_or_data_call(dmcall) ||
                               is_std_container_mutable_handle_call(dmcall))) {
                    cur = unwrap_place_identity(dmcall->getImplicitObjectArgument());
                    continue;
                }
                break;
            }
            if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(cur)) {
                if (is_std_array_subscript_call(ocall)) {
                    cur = unwrap_place_identity(ocall->getArg(0));
                    continue;
                }
                const OverloadedOperatorKind ook = ocall->getOperator();
                if ((ook == OO_Star || ook == OO_Subscript) && ocall->getNumArgs() >= 1) {
                    const Expr* it_expr = unwrap_place_identity(ocall->getArg(0));
                    if (const auto* dmcall = dyn_cast_or_null<CXXMemberCallExpr>(it_expr);
                        dmcall && (is_std_array_iter_or_data_call(dmcall) ||
                                   is_std_container_mutable_handle_call(dmcall))) {
                        cur = unwrap_place_identity(dmcall->getImplicitObjectArgument());
                        continue;
                    }
                }
                break;
            }
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(cur);
                mcall && (is_std_array_elem_member_call(mcall) ||
                          is_std_array_iter_or_data_call(mcall) ||
                          is_std_container_mutable_handle_call(mcall))) {
                cur = unwrap_place_identity(mcall->getImplicitObjectArgument());
                continue;
            }
            if (const auto* call = dyn_cast<CallExpr>(cur); call && is_std_array_get_call(call)) {
                cur = unwrap_place_identity(call->getArg(0));
                continue;
            }
            if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
                if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl())) {
                    if (const Expr* binding = bd->getBinding()) {
                        cur = unwrap_place_identity(binding);
                        continue;
                    }
                }
                if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                    const OptPlaceKey resolved = st.resolve_place(OptPlaceKey(vd));
                    if (resolved.has_steps()) {
                        check_strict_ancestors_of_key(resolved);
                    }
                }
                break;
            }
            break;
        }
    }

    void record_escaped_const_ref_mutable_fields(const Expr* init,
                                                 QualType nr_ty,
                                                 OptCfgState& st) {
        if (!init || nr_ty.isNull()) return;
        const Expr* clean = unwrap_place_identity(init);
        if (!clean) return;
        invalidate_or_escape_enclosing_custom_opts(clean, st, /*invalidate_now=*/false,
                                                   /*mark_escaped=*/true,
                                                   /*mutable_only=*/true);
        const QualType init_ty = clean->getType().getNonReferenceType();
        if (is_std_optional_or_expected_type(init_ty) || is_std_optional_or_expected_type(nr_ty)) {
            return;
        }
        if (is_this_object_expr(clean)) {
            const RecordDecl* rd = nullptr;
            if (const auto* cur_md = dyn_cast_or_null<CXXMethodDecl>(current_opt_fn)) {
                rd = cur_md->getParent();
            }
            if (!rd) rd = init_ty->getAsRecordDecl();
            if (!rd) rd = nr_ty->getAsRecordDecl();
            if (rd) {
                record_escaped_opt_fields_of_record(OptPlaceKey(nullptr), rd, st, 0,
                                                    /*mutable_only=*/true);
            }
            return;
        }
        const RecordDecl* rd = init_ty->getAsRecordDecl();
        if (!rd) rd = nr_ty->getAsRecordDecl();
        if (!rd) return;
        if (auto pk = extract_opt_place(clean, true, st)) {
            record_escaped_opt_fields_of_record(*pk, rd, st, 0, /*mutable_only=*/true);
        }
    }

    void handle_ptr_escape(const Expr* rhs,
                           bool pointee_const,
                           OptCfgState& st,
                           unsigned depth = 0) {
        if (!rhs || depth > 16) return;
        const Expr* clean_rhs = unwrap_place_identity(rhs);
        if (const auto* cond_op = dyn_cast_or_null<ConditionalOperator>(clean_rhs)) {
            handle_ptr_escape(cond_op->getTrueExpr(), pointee_const, st, depth + 1);
            handle_ptr_escape(cond_op->getFalseExpr(), pointee_const, st, depth + 1);
            return;
        }
        if (const auto* bco = dyn_cast_or_null<BinaryConditionalOperator>(clean_rhs)) {
            handle_ptr_escape(bco->getCommon(), pointee_const, st, depth + 1);
            handle_ptr_escape(bco->getFalseExpr(), pointee_const, st, depth + 1);
            return;
        }
        if (const auto* bo = dyn_cast_or_null<BinaryOperator>(clean_rhs)) {
            if (bo->getOpcode() == BO_Comma || bo->getOpcode() == BO_Assign) {
                handle_ptr_escape(bo->getRHS(), pointee_const, st, depth + 1);
                return;
            }
        }
        if (clean_rhs && isa<CXXThisExpr>(clean_rhs)) {
            if (const auto* cur_md = dyn_cast_or_null<CXXMethodDecl>(current_opt_fn)) {
                if (const CXXRecordDecl* parent = cur_md->getParent()) {
                    record_escaped_opt_fields_of_record(
                        OptPlaceKey(nullptr), parent, st, 0,
                        /*mutable_only=*/pointee_const || cur_md->isConst());
                }
            }
            return;
        }
        const Expr* ptr_base = strip_ptr_arith_base(clean_rhs);
        if (const Expr* decayed = unwrap_array_decay(ptr_base ? ptr_base : rhs)) {
            const QualType elem_ty = context.getBaseElementType(decayed->getType());
            const bool mutable_only =
                pointee_const || (!elem_ty.isNull() && elem_ty.isConstQualified());
            invalidate_or_escape_enclosing_custom_opts(decayed, st, /*invalidate_now=*/false,
                                                       /*mark_escaped=*/true, mutable_only);
            if (!mutable_only || (!elem_ty.isNull() && record_has_const_mutable_state(elem_ty))) {
                if (auto pk = extract_opt_place(decayed, true, st)) {
                    st.escaped_places.insert(*pk);
                } else {
                    record_escaped_opt_places(decayed, st);
                }
            }
            return;
        }
        if (const auto* dmcall = dyn_cast_or_null<CXXMemberCallExpr>(ptr_base);
            dmcall && (is_std_array_iter_or_data_call(dmcall) ||
                       is_std_container_mutable_handle_call(dmcall))) {
            const Expr* arr_obj = dmcall->getImplicitObjectArgument();
            if (is_std_array_iter_or_data_call(dmcall)) {
                const QualType elem_ty = get_std_array_elem_type(arr_obj->getType());
                const bool mutable_only =
                    pointee_const || (!elem_ty.isNull() && elem_ty.isConstQualified());
                invalidate_or_escape_enclosing_custom_opts(arr_obj, st, /*invalidate_now=*/false,
                                                           /*mark_escaped=*/true, mutable_only);
                if (!mutable_only ||
                    (!elem_ty.isNull() && record_has_const_mutable_state(elem_ty))) {
                    if (auto pk = extract_optional_member_receiver(dmcall, st)) {
                        st.escaped_places.insert(*pk);
                    } else {
                        record_escaped_opt_places(arr_obj, st);
                    }
                }
            } else {
                invalidate_or_escape_enclosing_custom_opts(arr_obj, st, /*invalidate_now=*/false,
                                                           /*mark_escaped=*/true, pointee_const);
            }
            return;
        }
        if (const Expr* target = unwrap_addr_of_expr(ptr_base ? ptr_base : rhs)) {
            target = unwrap_place_identity(target);
            if (!target) return;
            const QualType tty = target->getType().getNonReferenceType();
            const bool mutable_only = pointee_const || tty.isConstQualified();
            invalidate_or_escape_enclosing_custom_opts(target, st, /*invalidate_now=*/false,
                                                       /*mark_escaped=*/true, mutable_only);
            // Taking the address of an array element (`&a[k]` or `&arr.at(k)`) allows pointer
            // arithmetic across the enclosing array, so escape the array place as well.
            if (!mutable_only) {
                if (const auto* ase = dyn_cast<ArraySubscriptExpr>(target)) {
                    record_escaped_opt_places(strip_ptr_arith_base(ase->getBase()), st);
                } else if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(target);
                           ocall && is_std_array_subscript_call(ocall)) {
                    record_escaped_opt_places(ocall->getArg(0), st);
                } else if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(target);
                           mcall && is_std_array_elem_member_call(mcall)) {
                    record_escaped_opt_places(mcall->getImplicitObjectArgument(), st);
                } else if (const auto* call = dyn_cast<CallExpr>(target);
                           call && is_std_array_get_call(call)) {
                    record_escaped_opt_places(call->getArg(0), st);
                }
            }
            if (is_optional_like_type(tty)) {
                if (!mutable_only) {
                    if (auto pk = extract_opt_place(target, true, st)) {
                        st.escaped_places.insert(*pk);
                    } else {
                        record_escaped_opt_places(target, st);
                    }
                }
                if (!is_std_optional_or_expected_type(tty)) {
                    if (const RecordDecl* rd = tty->getAsRecordDecl()) {
                        if (is_this_object_expr(target)) {
                            const auto* cur_md = dyn_cast_or_null<CXXMethodDecl>(current_opt_fn);
                            const RecordDecl* self_rd =
                                (cur_md && cur_md->getParent()) ? cur_md->getParent() : rd;
                            record_escaped_opt_fields_of_record(
                                OptPlaceKey(nullptr), self_rd, st, 0,
                                /*mutable_only=*/mutable_only || (cur_md && cur_md->isConst()),
                                /*include_root=*/false);
                        } else if (auto pk = extract_opt_place(target, true, st)) {
                            record_escaped_opt_fields_of_record(*pk, rd, st, 0, mutable_only,
                                                                /*include_root=*/false);
                        }
                    }
                }
            } else if (tty->isBooleanType()) {
                if (!mutable_only) {
                    invalidate_escaped_bools_in_expr(target, st, /*mark_escaped=*/true);
                }
            } else if (tty->isArrayType() || is_std_array_type(tty)) {
                const QualType elem_ty = tty->isArrayType() ? context.getBaseElementType(tty)
                                                            : get_std_array_elem_type(tty);
                if (!mutable_only ||
                    (!elem_ty.isNull() && record_has_const_mutable_state(elem_ty))) {
                    if (auto pk = extract_opt_place(target, true, st)) {
                        st.escaped_places.insert(*pk);
                    } else {
                        record_escaped_opt_places(target, st);
                    }
                }
            } else if (const RecordDecl* rd = tty->getAsRecordDecl()) {
                if (is_this_object_expr(target)) {
                    const auto* cur_md = dyn_cast_or_null<CXXMethodDecl>(current_opt_fn);
                    const RecordDecl* self_rd =
                        (cur_md && cur_md->getParent()) ? cur_md->getParent() : rd;
                    record_escaped_opt_fields_of_record(
                        OptPlaceKey(nullptr), self_rd, st, 0,
                        /*mutable_only=*/mutable_only || (cur_md && cur_md->isConst()));
                } else if (auto pk = extract_opt_place(target, true, st)) {
                    record_escaped_opt_fields_of_record(*pk, rd, st, 0, mutable_only);
                } else if (!mutable_only) {
                    record_escaped_opt_places(target, st);
                }
            } else if (!mutable_only) {
                if (const auto* dre = dyn_cast<DeclRefExpr>(target)) {
                    if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                        const OptPlaceKey base_pk = st.resolve_place(OptPlaceKey(vd));
                        for (const auto& entry : st.places) {
                            if (base_pk.is_prefix_of(entry.first)) {
                                st.escaped_places.insert(entry.first);
                            }
                        }
                        if (tty->isPointerType()) {
                            const QualType pty = tty->getPointeeType();
                            if (is_optional_like_type(pty)) {
                                if (!pty.isConstQualified()) {
                                    st.escaped_places.insert(base_pk);
                                }
                            } else if (const RecordDecl* rd = pty->getAsRecordDecl()) {
                                record_escaped_opt_fields_of_record(
                                    base_pk, rd, st, 0, /*mutable_only=*/pty.isConstQualified());
                            }
                        }
                    }
                }
            }
            return;
        }
        if (clean_rhs && clean_rhs->getType()->isPointerType()) {
            const QualType pty = clean_rhs->getType()->getPointeeType();
            const bool mutable_only = pointee_const || pty.isConstQualified();
            if (auto pk = extract_opt_place(ptr_base ? ptr_base : clean_rhs, false, st)) {
                if (is_optional_like_type(pty)) {
                    if (!mutable_only) {
                        st.escaped_places.insert(*pk);
                    }
                    if (!is_std_optional_or_expected_type(pty)) {
                        if (const RecordDecl* rd = pty->getAsRecordDecl()) {
                            record_escaped_opt_fields_of_record(*pk, rd, st, 0, mutable_only,
                                                                /*include_root=*/false);
                        }
                    }
                } else if (const RecordDecl* rd = pty->getAsRecordDecl()) {
                    record_escaped_opt_fields_of_record(*pk, rd, st, 0, mutable_only);
                }
            }
        }
    }

    void record_escaped_ref_escape(const Expr* init, QualType nr_ty, OptCfgState& st) {
        if (!init || nr_ty.isNull()) return;
        if (nr_ty.isConstQualified()) {
            record_escaped_const_ref_mutable_fields(init, nr_ty, st);
            return;
        }
        invalidate_or_escape_enclosing_custom_opts(init, st, /*invalidate_now=*/false,
                                                   /*mark_escaped=*/true,
                                                   /*mutable_only=*/false);
        const Expr* clean_init = unwrap_place_identity(init);
        const QualType init_ty =
            clean_init ? clean_init->getType().getNonReferenceType() : QualType();
        if (nr_ty->isBooleanType()) {
            invalidate_escaped_bools_in_expr(init, st, /*mark_escaped=*/true);
        } else if (is_optional_like_type(nr_ty) ||
                   (!init_ty.isNull() && is_optional_like_type(init_ty))) {
            if (auto pk = extract_opt_place(init, true, st)) {
                st.escaped_places.insert(*pk);
                const QualType eff_ty =
                    (!init_ty.isNull() && init_ty->getAsRecordDecl()) ? init_ty : nr_ty;
                if (!is_std_optional_or_expected_type(eff_ty)) {
                    if (const RecordDecl* rd = eff_ty->getAsRecordDecl()) {
                        record_escaped_opt_fields_of_record(*pk, rd, st, 0,
                                                            /*mutable_only=*/false,
                                                            /*include_root=*/false);
                    }
                }
            } else {
                record_escaped_opt_places(init, st);
            }
        } else if (nr_ty->isArrayType() || is_std_array_type(nr_ty)) {
            const QualType elem_ty = nr_ty->isArrayType() ? context.getBaseElementType(nr_ty)
                                                          : get_std_array_elem_type(nr_ty);
            if (elem_ty.isNull() || !elem_ty.isConstQualified() ||
                record_has_const_mutable_state(elem_ty)) {
                if (auto pk = extract_opt_place(init, true, st)) {
                    st.escaped_places.insert(*pk);
                } else {
                    record_escaped_opt_places(init, st);
                }
            }
        } else if (nr_ty->isPointerType()) {
            handle_ptr_escape(init, nr_ty->getPointeeType().isConstQualified(), st);
        } else if (const RecordDecl* rd =
                       (!init_ty.isNull() && init_ty->getAsRecordDecl())
                           ? init_ty->getAsRecordDecl()
                           : nr_ty->getAsRecordDecl()) {
            if (is_this_object_expr(init)) {
                const auto* cur_md = dyn_cast_or_null<CXXMethodDecl>(current_opt_fn);
                const RecordDecl* self_rd =
                    (cur_md && cur_md->getParent()) ? cur_md->getParent() : rd;
                record_escaped_opt_fields_of_record(
                    OptPlaceKey(nullptr), self_rd, st, 0,
                    /*mutable_only=*/cur_md && cur_md->isConst());
            } else if (auto pk = extract_opt_place(init, true, st)) {
                record_escaped_opt_fields_of_record(*pk, rd, st);
            } else {
                record_escaped_opt_places(init, st);
            }
        }
    }

    void record_escaped_receiver(const Expr* raw_obj, OptCfgState& st, bool mutable_only) {
        if (!raw_obj) return;
        const Expr* obj = unwrap_place_identity(raw_obj);
        if (!obj) return;
        if (obj->getType()->isPointerType()) {
            handle_ptr_escape(obj, mutable_only, st);
            return;
        }
        const QualType obj_ty = obj->getType().getNonReferenceType();
        if (mutable_only) {
            record_escaped_const_ref_mutable_fields(obj, obj_ty, st);
        } else {
            record_escaped_ref_escape(obj, obj_ty, st);
        }
    }

    void apply_opt_arg_escapes(const FunctionDecl* callee,
                               const FunctionProtoType* proto,
                               llvm::ArrayRef<const Expr*> args,
                               unsigned arg_offset,
                               OptCfgState& st,
                               bool record_escapes = true) {
        auto get_param_type = [&](unsigned param_idx) -> QualType {
            if (callee && param_idx < callee->getNumParams()) {
                return callee->getParamDecl(param_idx)->getType();
            }
            if (proto && param_idx < proto->getNumParams()) {
                return proto->getParamType(param_idx);
            }
            return QualType();
        };

        const auto* ctor_callee = dyn_cast_or_null<CXXConstructorDecl>(callee);
        const bool is_copy_or_move_ctor =
            ctor_callee && ctor_callee->isCopyOrMoveConstructor();
        const bool is_std_fn_wrapper_ctor = [&]() {
            if (!ctor_callee) return false;
            const CXXRecordDecl* parent = ctor_callee->getParent();
            if (!parent || !parent->isInStdNamespace() || !parent->getIdentifier()) return false;
            const llvm::StringRef pname = parent->getName();
            return pname == "function" || pname == "move_only_function" ||
                   pname == "copyable_function";
        }();

        for (unsigned i = arg_offset; i < args.size(); ++i) {
            const Expr* arg = strip_transparent(args[i]);
            if (!arg) continue;
            const QualType param_ty = get_param_type(i - arg_offset);

            if (!is_copy_or_move_ctor && !is_std_fn_wrapper_ctor) {
                if (const CXXRecordDecl* arg_rd =
                        arg->getType().getNonReferenceType()->getAsCXXRecordDecl();
                    arg_rd && is_callable_record(arg_rd)) {
                    st.invalidate_escaped_bools();
                    st.invalidate_escaped_places();
                    st.invalidate_globals();
                }
            }

            if (!param_ty.isNull() && param_ty->isReferenceType() &&
                !param_ty.getNonReferenceType().isConstQualified()) {
                const QualType ref_ty = param_ty.getNonReferenceType();
                invalidate_or_escape_enclosing_custom_opts(arg, st, /*invalidate_now=*/true,
                                                           /*mark_escaped=*/record_escapes);
                if (is_optional_like_type(ref_ty)) {
                    if (auto pk = extract_opt_place(arg, true, st)) {
                        st.set_place(*pk, EngageState::MaybeEmpty);
                        if (record_escapes) {
                            st.escaped_places.insert(*pk);
                        }
                    } else {
                        if (record_escapes) {
                            record_escaped_opt_places(arg, st);
                        }
                        invalidate_receiver_object(arg, st);
                        st.invalidate_escaped_places();
                    }
                } else if (ref_ty->isBooleanType()) {
                    invalidate_escaped_bools_in_expr(arg, st, /*mark_escaped=*/record_escapes);
                } else if (ref_ty->isPointerType()) {
                    if (auto pk = extract_opt_place(arg, false, st)) {
                        if (!pk->has_steps() && pk->base) {
                            st.invalidate_fields_of(pk->base);
                            st.detach_ref_aliases_to_base(pk->base);
                        } else {
                            st.invalidate_place_tree(*pk);
                        }
                    } else if (const auto* dre =
                                   dyn_cast_or_null<DeclRefExpr>(unwrap_place_identity(arg))) {
                        if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                            st.invalidate_fields_of(vd);
                            st.detach_ref_aliases_to_base(vd);
                        }
                    } else {
                        invalidate_pointer_rebind(arg, st);
                    }
                    if (record_escapes) {
                        record_escaped_ref_escape(arg, ref_ty, st);
                    }
                } else if (is_this_object_expr(arg)) {
                    st.invalidate_fields_of(nullptr);
                    if (record_escapes) {
                        record_escaped_ref_escape(arg, ref_ty, st);
                    }
                } else if (auto pk = extract_opt_place(arg, true, st)) {
                    st.invalidate_place_tree(*pk);
                    if (record_escapes) {
                        record_escaped_ref_escape(arg, ref_ty, st);
                    }
                } else if (const auto* dre =
                               dyn_cast_or_null<DeclRefExpr>(unwrap_place_identity(arg))) {
                    if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                        st.invalidate_fields_of(vd);
                    }
                    if (record_escapes) {
                        record_escaped_ref_escape(arg, ref_ty, st);
                    }
                } else {
                    invalidate_receiver_object(arg, st);
                    if (record_escapes) {
                        record_escaped_opt_places(arg, st);
                    }
                }
            } else if (!param_ty.isNull() && param_ty->isReferenceType() &&
                       param_ty.getNonReferenceType().isConstQualified()) {
                invalidate_or_escape_enclosing_custom_opts(arg, st, /*invalidate_now=*/true,
                                                           /*mark_escaped=*/record_escapes,
                                                           /*mutable_only=*/true);
                invalidate_mutable_receiver_fields(arg, st);
                if (record_escapes) {
                    record_escaped_ref_escape(arg, param_ty.getNonReferenceType(), st);
                }
            }

            if (const Expr* target = unwrap_addr_of_expr(arg)) {
                const QualType param_nr =
                    param_ty.isNull() ? QualType() : param_ty.getNonReferenceType();
                const bool param_const =
                    (!param_nr.isNull() && param_nr->isPointerType() &&
                     param_nr->getPointeeType().isConstQualified()) ||
                    target->getType().getNonReferenceType().isConstQualified();
                if (!param_const) {
                    invalidate_or_escape_enclosing_custom_opts(target, st, /*invalidate_now=*/true,
                                                               /*mark_escaped=*/record_escapes);
                    if (is_optional_like_type(target->getType())) {
                        if (auto pk = extract_opt_place(target, true, st)) {
                            st.set_place(*pk, EngageState::MaybeEmpty);
                        } else {
                            invalidate_receiver_object(target, st);
                            st.invalidate_escaped_places();
                        }
                    } else if (target->getType()->isBooleanType()) {
                        invalidate_escaped_bools_in_expr(target, st,
                                                         /*mark_escaped=*/record_escapes);
                    } else if (target->getType()->isPointerType()) {
                        if (const auto* dre =
                                dyn_cast_or_null<DeclRefExpr>(strip_place_casts(target))) {
                            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                                st.invalidate_fields_of(vd);
                                st.detach_ref_aliases_to_base(vd);
                            }
                        } else {
                            invalidate_pointer_rebind(target, st);
                        }
                    } else if (auto pk = extract_opt_place(target, true, st)) {
                        st.invalidate_place_tree(*pk);
                    } else if (const auto* dre =
                                   dyn_cast_or_null<DeclRefExpr>(strip_place_casts(target))) {
                        if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                            st.invalidate_fields_of(vd);
                        }
                    } else {
                        invalidate_receiver_object(target, st);
                    }
                    if (record_escapes) {
                        handle_ptr_escape(arg, /*pointee_const=*/false, st);
                    }
                } else {
                    invalidate_or_escape_enclosing_custom_opts(target, st, /*invalidate_now=*/true,
                                                               /*mark_escaped=*/record_escapes,
                                                               /*mutable_only=*/true);
                    invalidate_mutable_receiver_fields(target, st);
                    if (record_escapes) {
                        handle_ptr_escape(arg, /*pointee_const=*/true, st);
                    }
                }
                continue;
            }

            const bool non_const_ptr_param =
                (!param_ty.isNull() && param_ty->isPointerType() &&
                 !param_ty->getPointeeType().isConstQualified()) ||
                (param_ty.isNull() && arg->getType()->isPointerType() &&
                 !arg->getType()->getPointeeType().isConstQualified());
            const bool const_ptr_param =
                (!param_ty.isNull() && param_ty->isPointerType() &&
                 param_ty->getPointeeType().isConstQualified()) ||
                (param_ty.isNull() && arg->getType()->isPointerType() &&
                 arg->getType()->getPointeeType().isConstQualified());
            if (non_const_ptr_param) {
                const Expr* clean_arg = unwrap_place_identity(arg);
                const Expr* ptr_base = strip_ptr_arith_base(clean_arg);
                if (clean_arg && isa<CXXThisExpr>(clean_arg)) {
                    st.invalidate_fields_of(nullptr);
                } else if (const Expr* decayed = unwrap_array_decay(ptr_base ? ptr_base : arg)) {
                    invalidate_receiver_object(decayed, st);
                    invalidate_or_escape_enclosing_custom_opts(decayed, st, /*invalidate_now=*/true,
                                                               /*mark_escaped=*/record_escapes);
                } else if (const auto* dmcall = dyn_cast_or_null<CXXMemberCallExpr>(ptr_base);
                           dmcall && (is_std_array_iter_or_data_call(dmcall) ||
                                      is_std_container_mutable_handle_call(dmcall))) {
                    invalidate_receiver_object(dmcall->getImplicitObjectArgument(), st);
                    invalidate_or_escape_enclosing_custom_opts(dmcall->getImplicitObjectArgument(),
                                                               st, /*invalidate_now=*/true,
                                                               /*mark_escaped=*/record_escapes);
                } else if (const Expr* addr_target =
                               unwrap_addr_of_expr(ptr_base ? ptr_base : arg)) {
                    invalidate_ptr_arith_base(ptr_base ? ptr_base : arg, st, 0);
                    invalidate_or_escape_enclosing_custom_opts(addr_target, st,
                                                               /*invalidate_now=*/true,
                                                               /*mark_escaped=*/record_escapes);
                } else if (auto pk = extract_opt_place(ptr_base ? ptr_base : arg, false, st)) {
                    if (!pk->has_steps() && pk->base) {
                        st.invalidate_fields_of(pk->base);
                    } else {
                        st.invalidate_place_tree(*pk);
                    }
                } else if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(
                               strip_place_casts(ptr_base ? ptr_base : arg))) {
                    if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                        if (vd->getType()->isPointerType()) {
                            st.invalidate_fields_of(vd);
                        }
                    }
                }
                if (record_escapes) {
                    handle_ptr_escape(arg, /*pointee_const=*/false, st);
                }
            } else if (const_ptr_param) {
                const Expr* ptr_base = strip_ptr_arith_base(unwrap_place_identity(arg));
                if (const Expr* decayed = unwrap_array_decay(ptr_base ? ptr_base : arg)) {
                    invalidate_or_escape_enclosing_custom_opts(decayed, st, /*invalidate_now=*/true,
                                                               /*mark_escaped=*/record_escapes,
                                                               /*mutable_only=*/true);
                } else if (const auto* dmcall = dyn_cast_or_null<CXXMemberCallExpr>(ptr_base);
                           dmcall && (is_std_array_iter_or_data_call(dmcall) ||
                                      is_std_container_mutable_handle_call(dmcall))) {
                    invalidate_or_escape_enclosing_custom_opts(dmcall->getImplicitObjectArgument(),
                                                               st, /*invalidate_now=*/true,
                                                               /*mark_escaped=*/record_escapes,
                                                               /*mutable_only=*/true);
                }
                invalidate_mutable_receiver_fields(arg, st);
                if (record_escapes) {
                    handle_ptr_escape(arg, /*pointee_const=*/true, st);
                }
            } else if (record_escapes &&
                       (param_ty.isNull() ||
                        (!param_ty->isReferenceType() && !param_ty->isPointerType()))) {
                record_escaped_indirect_opt_fields_from_expr(arg, st);
            }
        }
    }

    static bool has_only_const_or_value_params(const FunctionDecl* fn) {
        if (!fn) return false;
        for (const ParmVarDecl* param : fn->parameters()) {
            const QualType pty = param->getType();
            if (pty->isReferenceType() && !pty.getNonReferenceType().isConstQualified()) {
                return false;
            }
            if (pty->isPointerType() && !pty->getPointeeType().isConstQualified()) {
                return false;
            }
        }
        return true;
    }

    bool is_std_allocator_type(QualType qt) const {
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        return rd && rd->isInStdNamespace() && rd->getIdentifier() &&
               rd->getName() == "allocator" && is_std_non_user_specialized(rd);
    }

    static bool is_std_char_type(QualType qt) {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        if (qt.hasQualifiers()) return false;
        return qt->isCharType() || qt->isWideCharType() || qt->isChar8Type() ||
               qt->isChar16Type() || qt->isChar32Type();
    }

    bool is_std_char_traits_type(QualType qt, QualType expected_char_ty = QualType()) const {
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        if (!rd || !rd->isInStdNamespace() || !rd->getIdentifier() ||
            rd->getName() != "char_traits" || !is_std_non_user_specialized(rd)) {
            return false;
        }
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd);
        if (!spec) return false;
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        if (targs.size() < 1 || targs[0].getKind() != TemplateArgument::Type) return false;
        const QualType traits_char_ty = targs[0].getAsType();
        if (!is_std_char_type(traits_char_ty)) return false;
        if (!expected_char_ty.isNull() &&
            traits_char_ty.getNonReferenceType().getCanonicalType() !=
                expected_char_ty.getNonReferenceType().getCanonicalType()) {
            return false;
        }
        return true;
    }

    bool is_std_default_delete_type(QualType qt) const {
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        return rd && rd->isInStdNamespace() && rd->getIdentifier() &&
               rd->getName() == "default_delete" && is_std_non_user_specialized(rd);
    }

    static bool is_in_gnu_cxx_namespace(const Decl* d) {
        if (!d) return false;
        for (const DeclContext* dc = d->getDeclContext(); dc; dc = dc->getParent()) {
            if (const auto* ns = dyn_cast<NamespaceDecl>(dc)) {
                if (ns->getIdentifier() && ns->getName() == "__gnu_cxx") return true;
            }
        }
        return false;
    }

    static bool is_in_std_subnamespace(const Decl* d, llvm::StringRef sub_ns) {
        if (!d) return false;
        for (const DeclContext* dc = d->getDeclContext(); dc; dc = dc->getParent()) {
            if (const auto* ns = dyn_cast<NamespaceDecl>(dc)) {
                if (ns->getIdentifier() && ns->getName() == sub_ns) {
                    const DeclContext* parent = ns->getParent();
                    return parent && parent->isStdNamespace();
                }
            }
        }
        return false;
    }

    static bool is_std_cmp_cat_tag(const CXXRecordDecl* def) {
        if (!def || !def->getIdentifier()) return false;
        const llvm::StringRef name = def->getName();
        if (def->isInStdNamespace() && name == "_CmpUnspecifiedParam") {
            return true;
        }
        if (!is_in_std_subnamespace(def, "__cmp_cat")) return false;
        return name == "__literal_zero" || name == "__unspec";
    }

    bool is_std_local_iterator_pure(const CXXRecordDecl* rd,
                                    bool check_increment,
                                    unsigned depth = 0) {
        if (!rd || depth > 8) return false;
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd);
        if (!spec) return false;
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        // libstdc++ _Local_iterator / _Local_const_iterator:
        // <_Key, _Value, _ExtractKey, _Hash, _RangeHash, _Unused, __constant_iterators, __cache>
        // libstdc++ _Local_iterator_base:
        // <_Key, _Value, _ExtractKey, _Hash, _RangeHash, _Unused, __cache>
        const bool is_base = rd->getIdentifier() && rd->getName() == "_Local_iterator_base";
        const unsigned cache_idx = is_base ? 6 : 7;
        if (targs.size() <= cache_idx || targs[0].getKind() != TemplateArgument::Type ||
            targs[3].getKind() != TemplateArgument::Type ||
            targs[cache_idx].getKind() != TemplateArgument::Integral) {
            return false;
        }
        if (targs[cache_idx].getAsIntegral().getBoolValue()) {
            return true;
        }
        const QualType hash_ty = targs[3].getAsType();
        if (type_ops_may_have_side_effects(hash_ty, depth + 1)) return false;
        if (check_increment) {
            const CXXRecordDecl* hash_rd = hash_ty.getNonReferenceType()->getAsCXXRecordDecl();
            if (!hash_rd || !hash_rd->isInStdNamespace() || !hash_rd->getIdentifier() ||
                hash_rd->getName() != "hash" || !is_std_non_user_specialized(hash_rd)) {
                return false;
            }
            const QualType key_ty = targs[0].getAsType();
            if (!is_std_matching_functor_spec(hash_rd, key_ty, /*allow_void=*/false) ||
                !is_std_pure_hash_key_type(key_ty)) {
                return false;
            }
        }
        return true;
    }

    bool is_std_iterator_record(const CXXRecordDecl* rd,
                                unsigned depth = 0,
                                bool check_increment = false) {
        if (!rd || !rd->getIdentifier() || depth > 8) return false;
        const llvm::StringRef name = rd->getName();
        if (is_in_gnu_cxx_namespace(rd)) {
            if (name != "__normal_iterator") return false;
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
                const TemplateArgumentList& targs = spec->getTemplateArgs();
                return targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type &&
                       targs[0].getAsType().getNonReferenceType()->isPointerType();
            }
            return false;
        }
        if (is_in_std_subnamespace(rd, "__detail")) {
            if (name == "_Node_iterator" || name == "_Node_const_iterator") return true;
            if (name == "_Local_iterator" || name == "_Local_const_iterator") {
                return is_std_local_iterator_pure(rd, check_increment, depth + 1);
            }
            return false;
        }
        if (!rd->isInStdNamespace()) return false;
        if (name == "reverse_iterator" || name == "move_iterator") {
            if (!is_std_non_user_specialized(rd)) return false;
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
                const TemplateArgumentList& targs = spec->getTemplateArgs();
                if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                    const QualType it_ty = targs[0].getAsType().getNonReferenceType();
                    if (it_ty->isPointerType()) return true;
                    return is_std_iterator_record(it_ty->getAsCXXRecordDecl(), depth + 1,
                                                  check_increment);
                }
            }
            return false;
        }
        if (name == "__wrap_iter" || name == "__hash_local_iterator" ||
            name == "__hash_const_local_iterator") {
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
                const TemplateArgumentList& targs = spec->getTemplateArgs();
                return targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type &&
                       targs[0].getAsType().getNonReferenceType()->isPointerType();
            }
            return false;
        }
        if (name == "_Local_iterator" || name == "_Local_const_iterator") {
            return is_std_local_iterator_pure(rd, check_increment, depth + 1);
        }
        return name == "_List_iterator" ||
               name == "_List_const_iterator" || name == "_Fwd_list_iterator" ||
               name == "_Fwd_list_const_iterator" || name == "_Deque_iterator" ||
               name == "_Rb_tree_iterator" || name == "_Rb_tree_const_iterator" ||
               name == "_Node_iterator" || name == "_Node_const_iterator" ||
               name == "__map_iterator" || name == "__map_const_iterator" ||
               name == "__tree_iterator" || name == "__tree_const_iterator" ||
               name == "__list_iterator" || name == "__list_const_iterator" ||
               name == "__forward_list_iterator" || name == "__forward_list_const_iterator" ||
               name == "__deque_iterator" || name == "__hash_iterator" ||
               name == "__hash_const_iterator" || name == "__hash_map_iterator" ||
               name == "__hash_map_const_iterator";
    }

    QualType get_std_iterator_adaptor_base_type(const CXXRecordDecl* def) const {
        if (!def || !def->isInStdNamespace() || !def->getIdentifier()) return QualType();
        const llvm::StringRef name = def->getName();
        if (name != "reverse_iterator" && name != "move_iterator") return QualType();
        if (!is_std_non_user_specialized(def)) return QualType();
        if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
            const TemplateArgumentList& targs = spec->getTemplateArgs();
            if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                return targs[0].getAsType();
            }
        }
        return QualType();
    }

    bool is_std_iterator_type(QualType qt, bool check_increment = false) {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType();
        if (qt->isPointerType()) return true;
        return is_std_iterator_record(qt->getAsCXXRecordDecl(), 0, check_increment);
    }

    bool has_std_string_default_traits(const CXXRecordDecl* def) const {
        if (!def || !is_std_non_user_specialized(def)) return false;
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
        if (!spec) return false;
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        if (targs.size() < 2 || targs[0].getKind() != TemplateArgument::Type ||
            targs[1].getKind() != TemplateArgument::Type) {
            return false;
        }
        const QualType char_ty = targs[0].getAsType();
        return is_std_char_type(char_ty) &&
               is_std_char_traits_type(targs[1].getAsType(), char_ty);
    }

    std::optional<QualType> get_std_container_allocator_type(const CXXRecordDecl* def,
                                                             llvm::StringRef cls) const {
        if (!def || !is_std_non_user_specialized(def)) return std::nullopt;
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
        if (!spec) return std::nullopt;
        unsigned alloc_idx = 0;
        if (cls == "vector" || cls == "deque" || cls == "list" || cls == "forward_list") {
            alloc_idx = 1;
        } else if (cls == "basic_string" || cls == "set" || cls == "multiset") {
            alloc_idx = 2;
        } else if (cls == "map" || cls == "multimap" || cls == "unordered_set" ||
                   cls == "unordered_multiset") {
            alloc_idx = 3;
        } else if (cls == "unordered_map" || cls == "unordered_multimap") {
            alloc_idx = 4;
        } else {
            return std::nullopt;
        }
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        if (targs.size() <= alloc_idx || targs[alloc_idx].getKind() != TemplateArgument::Type) {
            return std::nullopt;
        }
        return targs[alloc_idx].getAsType();
    }

    bool has_std_container_default_allocator(const CXXRecordDecl* def,
                                             llvm::StringRef cls) const {
        const auto alloc_ty = get_std_container_allocator_type(def, cls);
        return alloc_ty && is_std_allocator_type(*alloc_ty);
    }

    bool record_has_non_builtin_ptr_typedef(const CXXRecordDecl* rec,
                                            llvm::StringRef name,
                                            unsigned depth = 0) const {
        if (!rec || depth > 8) return true;
        const CXXRecordDecl* def = rec->getDefinition();
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return true;
        const IdentifierInfo& id = context.Idents.get(name);
        for (const NamedDecl* nd : def->lookup(&id)) {
            const NamedDecl* target = unwrap_using_shadow(nd);
            if (const auto* tnd = dyn_cast_or_null<TypedefNameDecl>(target)) {
                const QualType ut = tnd->getUnderlyingType().getCanonicalType();
                return !ut->isPointerType();
            }
        }
        for (const CXXBaseSpecifier& base : def->bases()) {
            if (const CXXRecordDecl* base_rd = base.getType()->getAsCXXRecordDecl()) {
                if (record_has_non_builtin_ptr_typedef(base_rd, name, depth + 1)) {
                    return true;
                }
            }
        }
        return false;
    }

    bool has_std_container_builtin_pointer_type(const CXXRecordDecl* def,
                                                llvm::StringRef cls) const {
        const auto alloc_ty = get_std_container_allocator_type(def, cls);
        if (!alloc_ty) return false;
        if (is_std_allocator_type(*alloc_ty)) return true;
        const CXXRecordDecl* alloc_rd = alloc_ty->getNonReferenceType()->getAsCXXRecordDecl();
        if (!alloc_rd) return false;
        if (record_has_non_builtin_ptr_typedef(alloc_rd, "pointer") ||
            record_has_non_builtin_ptr_typedef(alloc_rd, "const_pointer") ||
            record_has_non_builtin_ptr_typedef(alloc_rd, "void_pointer") ||
            record_has_non_builtin_ptr_typedef(alloc_rd, "const_void_pointer")) {
            return false;
        }
        if (record_has_non_builtin_ptr_typedef(def, "pointer") ||
            record_has_non_builtin_ptr_typedef(def, "const_pointer")) {
            return false;
        }
        return true;
    }

    bool has_std_adaptor_pure_container(const CXXRecordDecl* def) const {
        if (!def || !is_std_non_user_specialized(def)) return false;
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
        if (!spec) return false;
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        if (targs.size() < 2 || targs[1].getKind() != TemplateArgument::Type) return false;
        const CXXRecordDecl* cont_rd =
            targs[1].getAsType().getNonReferenceType()->getAsCXXRecordDecl();
        if (!cont_rd) return false;
        const CXXRecordDecl* cont_def = cont_rd->getDefinition();
        if (!cont_def) cont_def = cont_rd;
        if (!cont_def->isInStdNamespace() || !cont_def->getIdentifier()) return false;
        const llvm::StringRef cont_cls = cont_def->getName();
        if (cont_cls != "deque" && cont_cls != "vector" && cont_cls != "list" &&
            cont_cls != "basic_string") {
            return false;
        }
        return has_std_container_builtin_pointer_type(cont_def, cont_cls);
    }

    bool has_std_string_default_traits_and_allocator(const CXXRecordDecl* def) const {
        return has_std_string_default_traits(def) &&
               has_std_container_default_allocator(def, "basic_string");
    }

    bool has_std_string_view_default_traits(const CXXRecordDecl* def) const {
        return has_std_string_default_traits(def);
    }

    bool is_std_non_user_specialized(const CXXRecordDecl* rd) const {
        if (!rd || !rd->isInStdNamespace()) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
        if (!spec) return true;
        const auto& sm = context.getSourceManager();
        if (spec->isExplicitSpecialization()) {
            const SourceLocation loc = spec->getLocation();
            return loc.isValid() && sm.isInSystemHeader(sm.getExpansionLoc(loc));
        }
        if (const auto* partial = llvm::dyn_cast<ClassTemplatePartialSpecializationDecl*>(
                spec->getSpecializedTemplateOrPartial())) {
            const SourceLocation loc = partial->getLocation();
            return loc.isValid() && sm.isInSystemHeader(sm.getExpansionLoc(loc));
        }
        return true;
    }

    static bool is_std_from_range_t(QualType qt) {
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        return rd && rd->isInStdNamespace() && rd->getIdentifier() &&
               rd->getName() == "from_range_t";
    }

    bool is_std_initializer_list_type(QualType qt) const {
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        return rd && rd->isInStdNamespace() && rd->getIdentifier() &&
               rd->getName() == "initializer_list" && is_std_non_user_specialized(rd);
    }

    static QualType get_std_iterator_pointee_type(QualType qt, unsigned depth = 0) {
        if (qt.isNull() || depth > 4) return QualType();
        qt = qt.getNonReferenceType().getCanonicalType();
        if (qt->isPointerType()) return qt->getPointeeType();
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd || !rd->getIdentifier()) return QualType();
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd);
        if (!spec) return QualType();
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        if (targs.size() < 1 || targs[0].getKind() != TemplateArgument::Type) {
            return QualType();
        }
        const llvm::StringRef name = rd->getName();
        if ((is_in_gnu_cxx_namespace(rd) && name == "__normal_iterator") ||
            (rd->isInStdNamespace() &&
             (name == "__wrap_iter" || name == "reverse_iterator" ||
              name == "move_iterator" || name == "basic_const_iterator"))) {
            return get_std_iterator_pointee_type(targs[0].getAsType(), depth + 1);
        }
        if ((is_in_std_subnamespace(rd, "__detail") || rd->isInStdNamespace()) &&
            (name == "_Local_iterator" || name == "_Local_const_iterator")) {
            if (targs.size() >= 2 && targs[1].getKind() == TemplateArgument::Type) {
                return targs[1].getAsType();
            }
            return QualType();
        }
        return targs[0].getAsType();
    }

    bool is_std_pure_contiguous_iterator_type(QualType qt, unsigned depth = 0) const {
        if (qt.isNull() || depth > 4) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        if (qt->isPointerType()) return true;
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd || !rd->getIdentifier()) return false;
        const llvm::StringRef name = rd->getName();
        if (is_in_gnu_cxx_namespace(rd)) {
            if (name != "__normal_iterator") return false;
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
                const TemplateArgumentList& targs = spec->getTemplateArgs();
                return targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type &&
                       targs[0].getAsType().getNonReferenceType()->isPointerType();
            }
            return false;
        }
        if (!rd->isInStdNamespace()) return false;
        if (name == "__wrap_iter") {
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
                const TemplateArgumentList& targs = spec->getTemplateArgs();
                return targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type &&
                       targs[0].getAsType().getNonReferenceType()->isPointerType();
            }
            return false;
        }
        if (name == "basic_const_iterator" && is_std_non_user_specialized(rd)) {
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
                const TemplateArgumentList& targs = spec->getTemplateArgs();
                return targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type &&
                       is_std_pure_contiguous_iterator_type(targs[0].getAsType(), depth + 1);
            }
            return false;
        }
        return false;
    }

    bool is_std_pure_contiguous_range_type(QualType qt) const {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        if (qt->isArrayType()) return true;
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        if (!is_std_non_user_specialized(def)) return false;
        const llvm::StringRef name = def->getName();
        if (name == "span" || name == "array" || name == "initializer_list") {
            return true;
        }
        if (name == "vector") {
            return has_std_container_builtin_pointer_type(def, "vector");
        }
        if (name == "basic_string") {
            return has_std_string_default_traits(def) &&
                   has_std_container_builtin_pointer_type(def, "basic_string");
        }
        if (name == "basic_string_view") {
            return has_std_string_view_default_traits(def);
        }
        return false;
    }

    bool is_std_pure_container_range_type(QualType qt) const {
        if (is_std_pure_contiguous_range_type(qt)) return true;
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        if (!is_std_non_user_specialized(def)) return false;
        const llvm::StringRef name = def->getName();
        if (name == "deque" || name == "list" || name == "forward_list" ||
            name == "set" || name == "multiset" || name == "map" || name == "multimap" ||
            name == "unordered_set" || name == "unordered_multiset" ||
            name == "unordered_map" || name == "unordered_multimap") {
            return has_std_container_builtin_pointer_type(def, name);
        }
        return false;
    }

    bool is_pure_span_ctor_args(llvm::ArrayRef<const Expr*> explicit_args,
                                const CXXConstructorDecl* cdecl = nullptr) {
        if (explicit_args.empty()) return true;
        if (explicit_args.size() == 1) {
            return is_std_pure_contiguous_range_type(explicit_args[0]->getType());
        }
        if (explicit_args.size() == 2) {
            const QualType t0 = explicit_args[0]->getType().getNonReferenceType();
            const QualType t1 = explicit_args[1]->getType().getNonReferenceType();
            if (!is_std_pure_contiguous_iterator_type(t0) ||
                std_iterator_type_ops_may_have_side_effects(t0)) {
                return false;
            }
            const bool count_param_ok =
                !cdecl || (cdecl->getNumParams() >= 2 &&
                           cdecl->getParamDecl(1)->getType()->isIntegerType());
            if (count_param_ok && t1->isIntegerType()) {
                return true;
            }
            return is_std_pure_contiguous_iterator_type(t1) &&
                   !std_iterator_type_ops_may_have_side_effects(t1);
        }
        return false;
    }

    bool is_pure_string_view_ctor_args(llvm::ArrayRef<const Expr*> explicit_args,
                                       const CXXConstructorDecl* cdecl = nullptr) {
        if (explicit_args.empty()) return true;
        if (explicit_args.size() == 1) {
            const QualType t0 = explicit_args[0]->getType().getNonReferenceType();
            return t0->isPointerType() || is_std_pure_contiguous_range_type(t0);
        }
        if (explicit_args.size() == 2) {
            const QualType t0 = explicit_args[0]->getType().getNonReferenceType();
            const QualType t1 = explicit_args[1]->getType().getNonReferenceType();
            if (!is_std_pure_contiguous_iterator_type(t0) ||
                std_iterator_type_ops_may_have_side_effects(t0)) {
                return false;
            }
            const bool count_param_ok =
                !cdecl || (cdecl->getNumParams() >= 2 &&
                           cdecl->getParamDecl(1)->getType()->isIntegerType());
            if (count_param_ok && t1->isIntegerType()) {
                return true;
            }
            return is_std_pure_contiguous_iterator_type(t1) &&
                   !std_iterator_type_ops_may_have_side_effects(t1);
        }
        return false;
    }

    static bool expr_has_user_defined_conversion(const Expr* e) {
        while (e) {
            if (const auto* ce = dyn_cast<CastExpr>(e)) {
                if (ce->getCastKind() == CK_UserDefinedConversion) {
                    return true;
                }
                e = ce->getSubExpr();
            } else if (const auto* ew = dyn_cast<ExprWithCleanups>(e)) {
                e = ew->getSubExpr();
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                e = bte->getSubExpr();
            } else if (const auto* pe = dyn_cast<ParenExpr>(e)) {
                e = pe->getSubExpr();
            } else {
                break;
            }
        }
        return false;
    }

    bool is_std_char_pointer_or_array_type(QualType qt) const {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        QualType elem_ty;
        if (qt->isPointerType()) {
            elem_ty = qt->getPointeeType().getCanonicalType();
        } else if (const auto* at = context.getAsArrayType(qt)) {
            elem_ty = at->getElementType().getCanonicalType();
        } else {
            return false;
        }
        if (elem_ty.isVolatileQualified() || elem_ty.isRestrictQualified()) return false;
        return is_std_char_type(elem_ty.getUnqualifiedType());
    }

    bool is_pure_bitset_converting_source_type(QualType qt) const {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        if (qt->isIntegerType() || is_std_char_pointer_or_array_type(qt)) {
            return true;
        }
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        const llvm::StringRef name = def->getName();
        if (name == "bitset") {
            return is_std_non_user_specialized(def);
        }
        if (name == "basic_string") {
            return has_std_string_default_traits_and_allocator(def);
        }
        if (name == "basic_string_view") {
            return has_std_string_view_default_traits(def);
        }
        return false;
    }

    bool is_pure_bitset_ctor_args(llvm::ArrayRef<const Expr*> explicit_args,
                                  const CXXConstructorDecl* cdecl = nullptr) const {
        if (explicit_args.empty()) return true;
        for (const Expr* arg : explicit_args) {
            if (!arg || expr_has_user_defined_conversion(arg)) return false;
        }
        const QualType t0 = explicit_args[0]->getType().getNonReferenceType().getCanonicalType();
        if (explicit_args.size() == 1) {
            if (t0->isIntegerType()) {
                return !cdecl || (cdecl->getNumParams() == 1 &&
                                  cdecl->getParamDecl(0)->getType()->isIntegerType());
            }
            if (const CXXRecordDecl* rd = t0->getAsCXXRecordDecl()) {
                const CXXRecordDecl* def = rd->getDefinition();
                if (!def) def = rd;
                if (def->isInStdNamespace() && def->getIdentifier() &&
                    def->getName() == "bitset" && is_std_non_user_specialized(def)) {
                    return true;
                }
            }
        }
        auto check_trailing_scalar_args = [&](size_t max_args) -> bool {
            if (explicit_args.size() > max_args) return false;
            for (size_t i = 1; i < explicit_args.size(); ++i) {
                const QualType ti =
                    explicit_args[i]->getType().getNonReferenceType().getCanonicalType();
                if (!ti->isIntegerType()) return false;
            }
            return true;
        };
        if (is_std_char_pointer_or_array_type(t0)) {
            if (cdecl) {
                if (cdecl->getNumParams() < 1 ||
                    !is_std_char_pointer_or_array_type(cdecl->getParamDecl(0)->getType())) {
                    return false;
                }
                if (const TemplateArgumentList* targs = cdecl->getTemplateSpecializationArgs();
                    targs && targs->size() >= 1 &&
                    (*targs)[0].getKind() == TemplateArgument::Type &&
                    !is_std_char_type((*targs)[0].getAsType())) {
                    return false;
                }
            }
            return check_trailing_scalar_args(4);
        }
        if (const CXXRecordDecl* rd = t0->getAsCXXRecordDecl()) {
            const CXXRecordDecl* def = rd->getDefinition();
            if (!def) def = rd;
            if (def->isInStdNamespace() && def->getIdentifier()) {
                const llvm::StringRef aname = def->getName();
                if (aname == "basic_string" &&
                    has_std_string_default_traits_and_allocator(def)) {
                    if (cdecl) {
                        if (cdecl->getNumParams() < 1) return false;
                        const CXXRecordDecl* p0_rd =
                            cdecl->getParamDecl(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
                        const CXXRecordDecl* p0_def = p0_rd ? p0_rd->getDefinition() : nullptr;
                        if (!p0_def) p0_def = p0_rd;
                        if (!p0_def || !p0_def->isInStdNamespace() || !p0_def->getIdentifier() ||
                            p0_def->getName() != "basic_string" ||
                            !has_std_string_default_traits_and_allocator(p0_def)) {
                            return false;
                        }
                    }
                    return check_trailing_scalar_args(5);
                }
                if (aname == "basic_string_view" &&
                    has_std_string_view_default_traits(def)) {
                    if (cdecl) {
                        if (cdecl->getNumParams() < 1) return false;
                        const CXXRecordDecl* p0_rd =
                            cdecl->getParamDecl(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
                        const CXXRecordDecl* p0_def = p0_rd ? p0_rd->getDefinition() : nullptr;
                        if (!p0_def) p0_def = p0_rd;
                        if (!p0_def || !p0_def->isInStdNamespace() || !p0_def->getIdentifier() ||
                            p0_def->getName() != "basic_string_view" ||
                            !has_std_string_view_default_traits(p0_def)) {
                            return false;
                        }
                    }
                    return check_trailing_scalar_args(5);
                }
            }
        }
        return false;
    }

    bool is_std_error_category_or_derived(QualType qt) const {
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (def->isInStdNamespace() && def->getIdentifier() &&
            def->getName() == "error_category") {
            return true;
        }
        if (!def->isCompleteDefinition()) return false;
        bool found = false;
        def->forallBases([&](const CXXRecordDecl* base) {
            if (base && base->isInStdNamespace() && base->getIdentifier() &&
                base->getName() == "error_category") {
                found = true;
                return false;
            }
            return true;
        });
        return found;
    }

    bool is_std_errc_enum(QualType qt) const {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        const auto* et = qt->getAs<EnumType>();
        if (!et) return false;
        const EnumDecl* ed = et->getDecl();
        return ed && ed->isInStdNamespace() && ed->getIdentifier() &&
               ed->getName() == "errc" && is_system_header_loc(ed->getLocation());
    }

    bool type_has_std_converting_target(QualType qt, unsigned depth = 0) const {
        if (qt.isNull()) return false;
        if (depth > 8) return true;
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        const llvm::StringRef name = def->getName();
        if (name == "span" || name == "basic_string_view" || name == "bitset" ||
            name == "error_code" || name == "error_condition") {
            return true;
        }
        if (name == "optional" || name == "expected" || name == "unexpected" ||
            name == "variant" || name == "tuple" || name == "pair" || name == "array") {
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                    if (targ.getKind() == TemplateArgument::Type) {
                        if (type_has_std_converting_target(targ.getAsType(), depth + 1)) {
                            return true;
                        }
                    } else if (targ.getKind() == TemplateArgument::Pack) {
                        for (const TemplateArgument& pt : targ.pack_elements()) {
                            if (pt.getKind() == TemplateArgument::Type &&
                                type_has_std_converting_target(pt.getAsType(), depth + 1)) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        return false;
    }

    static bool collect_std_template_elem_types(const CXXRecordDecl* def,
                                                llvm::SmallVectorImpl<QualType>& out) {
        const auto* spec = dyn_cast_or_null<ClassTemplateSpecializationDecl>(def);
        if (!spec) return false;
        for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
            if (targ.getKind() == TemplateArgument::Type) {
                out.push_back(targ.getAsType());
            } else if (targ.getKind() == TemplateArgument::Pack) {
                for (const TemplateArgument& pt : targ.pack_elements()) {
                    if (pt.getKind() == TemplateArgument::Type) {
                        out.push_back(pt.getAsType());
                    }
                }
            }
        }
        return true;
    }

    bool std_view_target_ctor_args_may_have_side_effects(
        QualType target_ty,
        llvm::ArrayRef<const Expr*> explicit_args,
        unsigned depth = 0) {
        if (target_ty.isNull()) return false;
        if (depth > 8) return true;
        const CXXRecordDecl* rd = target_ty.getNonReferenceType()->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        const llvm::StringRef name = def->getName();
        if (name == "span") {
            return !is_std_non_user_specialized(def) ||
                   !is_pure_span_ctor_args(explicit_args);
        }
        if (name == "basic_string_view") {
            return !has_std_string_view_default_traits(def) ||
                   !is_pure_string_view_ctor_args(explicit_args);
        }
        if (name == "bitset") {
            return !is_std_non_user_specialized(def) ||
                   !is_pure_bitset_ctor_args(explicit_args);
        }
        if (name == "error_code" || name == "error_condition") {
            if (explicit_args.empty()) return false;
            if (explicit_args.size() == 1) {
                const QualType aty = explicit_args[0]->getType().getNonReferenceType();
                if (name == "error_condition" && is_std_errc_enum(aty)) {
                    return false;
                }
                const CXXRecordDecl* ard = aty->getAsCXXRecordDecl();
                const CXXRecordDecl* adef = ard ? ard->getDefinition() : nullptr;
                if (!adef) adef = ard;
                if (adef && adef->isInStdNamespace() && adef->getIdentifier() &&
                    adef->getName() == name) {
                    return false;
                }
                // 1-arg ErrorCodeEnum/ErrorConditionEnum constructors invoke ADL
                // make_error_code / make_error_condition, which may have side effects.
                return true;
            }
            if (explicit_args.size() == 2) {
                const QualType a0 = explicit_args[0]->getType().getNonReferenceType();
                const QualType a1 = explicit_args[1]->getType().getNonReferenceType();
                return !(a0->isIntegerType() && is_std_error_category_or_derived(a1));
            }
            return true;
        }
        if (name == "optional" || name == "expected") {
            if (!is_std_non_user_specialized(def)) return true;
            if (explicit_args.size() == 1) {
                const QualType aty = explicit_args[0]->getType().getNonReferenceType();
                if (is_std_optional_or_expected_type(aty)) {
                    return optional_preserving_conversion_may_have_side_effects(target_ty, aty,
                                                                                depth + 1);
                }
            }
            return optional_forwarding_args_may_have_side_effects(target_ty, explicit_args, 0,
                                                                  /*check_error_type=*/true,
                                                                  depth + 1);
        }
        if (name == "unexpected") {
            if (!is_std_non_user_specialized(def)) return true;
            llvm::SmallVector<QualType, 2> elem_tys;
            if (!collect_std_template_elem_types(def, elem_tys) || elem_tys.empty()) return true;
            llvm::SmallVector<const Expr*, 4> fwd_args;
            for (const Expr* arg : explicit_args) {
                if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                const CXXRecordDecl* ard =
                    arg->getType().getNonReferenceType()->getAsCXXRecordDecl();
                if (fwd_args.empty() && ard && ard->isInStdNamespace() && ard->getIdentifier() &&
                    ard->getName() == "in_place_t") {
                    continue;
                }
                fwd_args.push_back(arg);
            }
            if (fwd_args.size() == 1) {
                const QualType aty = fwd_args[0]->getType().getNonReferenceType();
                if (const CXXRecordDecl* ard = aty->getAsCXXRecordDecl();
                    ard && ard->isInStdNamespace() && ard->getIdentifier() &&
                    ard->getName() == "unexpected") {
                    llvm::SmallVector<QualType, 2> src_tys;
                    if (collect_std_template_elem_types(ard, src_tys) && !src_tys.empty()) {
                        return std_view_conversion_may_have_side_effects(elem_tys[0], src_tys[0],
                                                                         depth + 1);
                    }
                    return true;
                }
            }
            return std_view_target_ctor_args_may_have_side_effects(elem_tys[0], fwd_args,
                                                                   depth + 1);
        }
        if (name == "pair" || name == "tuple") {
            if (!is_std_non_user_specialized(def)) return true;
            llvm::SmallVector<QualType, 4> elem_tys;
            if (!collect_std_template_elem_types(def, elem_tys)) return true;
            if (explicit_args.empty()) return false;
            if (explicit_args.size() == 1) {
                const QualType aty = explicit_args[0]->getType().getNonReferenceType();
                if (const CXXRecordDecl* ard = aty->getAsCXXRecordDecl();
                    ard && ard->isInStdNamespace() && ard->getIdentifier() &&
                    (ard->getName() == "pair" || ard->getName() == "tuple")) {
                    llvm::SmallVector<QualType, 4> src_tys;
                    if (collect_std_template_elem_types(ard, src_tys) &&
                        src_tys.size() == elem_tys.size()) {
                        for (size_t i = 0; i < elem_tys.size(); ++i) {
                            if (std_view_conversion_may_have_side_effects(elem_tys[i], src_tys[i],
                                                                          depth + 1)) {
                                return true;
                            }
                        }
                        return false;
                    }
                }
            }
            if (explicit_args.size() == elem_tys.size()) {
                for (size_t i = 0; i < elem_tys.size(); ++i) {
                    if (std_view_target_ctor_args_may_have_side_effects(
                            elem_tys[i], llvm::ArrayRef<const Expr*>(&explicit_args[i], 1),
                            depth + 1)) {
                        return true;
                    }
                }
                return false;
            }
            for (QualType et : elem_tys) {
                if (type_has_std_converting_target(et, depth + 1)) return true;
            }
            return false;
        }
        if (name == "variant") {
            if (!is_std_non_user_specialized(def)) return true;
            if (explicit_args.empty()) return false;
            if (explicit_args.size() == 1) {
                const QualType aty =
                    explicit_args[0]->getType().getNonReferenceType().getCanonicalType()
                        .getUnqualifiedType();
                const QualType tty =
                    target_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
                if (aty == tty) return false;
            }
            return type_has_std_converting_target(target_ty, depth + 1);
        }
        return false;
    }

    bool std_view_conversion_may_have_side_effects(QualType dst_ty,
                                                   QualType src_ty,
                                                   unsigned depth = 0) const {
        if (dst_ty.isNull() || src_ty.isNull()) return false;
        if (depth > 8) return true;
        const CXXRecordDecl* rd = dst_ty.getNonReferenceType()->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        const llvm::StringRef name = def->getName();
        if (name == "span") {
            return !is_std_non_user_specialized(def) ||
                   !is_std_pure_contiguous_range_type(src_ty);
        }
        if (name == "basic_string_view") {
            const QualType src_nr = src_ty.getNonReferenceType();
            return !has_std_string_view_default_traits(def) ||
                   (!src_nr->isPointerType() && !is_std_pure_contiguous_range_type(src_nr));
        }
        if (name == "bitset") {
            return !is_std_non_user_specialized(def) ||
                   !is_pure_bitset_converting_source_type(src_ty);
        }
        if (name == "error_code" || name == "error_condition") {
            const QualType src_nr = src_ty.getNonReferenceType();
            if (name == "error_condition" && is_std_errc_enum(src_nr)) {
                return false;
            }
            const CXXRecordDecl* srd = src_nr->getAsCXXRecordDecl();
            const CXXRecordDecl* sdef = srd ? srd->getDefinition() : nullptr;
            if (!sdef) sdef = srd;
            if (sdef && sdef->isInStdNamespace() && sdef->getIdentifier() &&
                sdef->getName() == name) {
                return false;
            }
            return true;
        }
        if (name == "optional" || name == "expected") {
            if (!is_std_non_user_specialized(def)) return true;
            const QualType src_nr = src_ty.getNonReferenceType();
            if (is_std_nullopt_type(src_nr) || is_std_unexpect_tag_type(src_nr)) {
                return false;
            }
            if (is_std_optional_or_expected_type(src_nr)) {
                return optional_preserving_conversion_may_have_side_effects(dst_ty, src_nr,
                                                                            depth + 1);
            }
            const QualType err_ty = get_optional_error_type(dst_ty);
            if (!err_ty.isNull()) {
                if (const CXXRecordDecl* srd = src_nr->getAsCXXRecordDecl();
                    srd && srd->isInStdNamespace() && srd->getIdentifier() &&
                    srd->getName() == "unexpected") {
                    llvm::SmallVector<QualType, 2> src_tys;
                    if (collect_std_template_elem_types(srd, src_tys) && !src_tys.empty()) {
                        return std_view_conversion_may_have_side_effects(err_ty, src_tys[0],
                                                                         depth + 1);
                    }
                    return true;
                }
            }
            return std_view_conversion_may_have_side_effects(get_optional_value_type(dst_ty),
                                                             src_nr, depth + 1);
        }
        if (name == "unexpected") {
            if (!is_std_non_user_specialized(def)) return true;
            llvm::SmallVector<QualType, 2> dst_tys;
            if (!collect_std_template_elem_types(def, dst_tys) || dst_tys.empty()) return true;
            const QualType src_nr = src_ty.getNonReferenceType();
            if (const CXXRecordDecl* srd = src_nr->getAsCXXRecordDecl();
                srd && srd->isInStdNamespace() && srd->getIdentifier() &&
                srd->getName() == "unexpected") {
                llvm::SmallVector<QualType, 2> src_tys;
                if (collect_std_template_elem_types(srd, src_tys) && !src_tys.empty()) {
                    return std_view_conversion_may_have_side_effects(dst_tys[0], src_tys[0],
                                                                     depth + 1);
                }
                return true;
            }
            return std_view_conversion_may_have_side_effects(dst_tys[0], src_nr, depth + 1);
        }
        if (name == "pair" || name == "tuple") {
            if (!is_std_non_user_specialized(def)) return true;
            llvm::SmallVector<QualType, 4> dst_tys;
            if (!collect_std_template_elem_types(def, dst_tys)) return true;
            const QualType src_nr = src_ty.getNonReferenceType();
            if (const CXXRecordDecl* srd = src_nr->getAsCXXRecordDecl();
                srd && srd->isInStdNamespace() && srd->getIdentifier() &&
                (srd->getName() == "pair" || srd->getName() == "tuple")) {
                llvm::SmallVector<QualType, 4> src_tys;
                if (collect_std_template_elem_types(srd, src_tys) &&
                    src_tys.size() == dst_tys.size()) {
                    for (size_t i = 0; i < dst_tys.size(); ++i) {
                        if (std_view_conversion_may_have_side_effects(dst_tys[i], src_tys[i],
                                                                      depth + 1)) {
                            return true;
                        }
                    }
                    return false;
                }
            }
            return type_has_std_converting_target(dst_ty, depth + 1);
        }
        if (name == "variant") {
            if (!is_std_non_user_specialized(def)) return true;
            const QualType d_canon =
                dst_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
            const QualType s_canon =
                src_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
            if (d_canon == s_canon) return false;
            return type_has_std_converting_target(dst_ty, depth + 1);
        }
        return false;
    }

    bool optional_forwarding_args_may_have_side_effects(QualType target_opt_ty,
                                                        llvm::ArrayRef<const Expr*> args,
                                                        unsigned arg_offset,
                                                        bool check_error_type = true,
                                                        unsigned depth = 0) {
        if (depth > 8) return true;
        const QualType val_ty = get_optional_value_type(target_opt_ty);
        const QualType err_ty =
            check_error_type ? get_optional_error_type(target_opt_ty) : QualType();
        llvm::SmallVector<const Expr*, 4> fwd_args;
        bool targets_error = false;
        for (unsigned i = arg_offset; i < args.size(); ++i) {
            const Expr* arg = args[i];
            if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
            const QualType aty = arg->getType().getNonReferenceType();
            if (fwd_args.empty()) {
                if (is_std_nullopt_type(aty)) return false;
                if (is_std_unexpect_tag_type(aty)) {
                    targets_error = true;
                    continue;
                }
                if (const CXXRecordDecl* ard = aty->getAsCXXRecordDecl();
                    ard && ard->isInStdNamespace() && ard->getIdentifier() &&
                    ard->getName() == "in_place_t") {
                    continue;
                }
            }
            fwd_args.push_back(arg);
        }
        if (targets_error) {
            return std_view_target_ctor_args_may_have_side_effects(err_ty, fwd_args, depth + 1);
        }
        if (!err_ty.isNull() && fwd_args.size() == 1) {
            const QualType aty = fwd_args[0]->getType().getNonReferenceType();
            if (const CXXRecordDecl* ard = aty->getAsCXXRecordDecl();
                ard && ard->isInStdNamespace() && ard->getIdentifier() &&
                ard->getName() == "unexpected") {
                if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(ard)) {
                    const TemplateArgumentList& targs = spec->getTemplateArgs();
                    if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                        return std_view_conversion_may_have_side_effects(
                            err_ty, targs[0].getAsType(), depth + 1);
                    }
                }
                return true;
            }
        }
        return std_view_target_ctor_args_may_have_side_effects(val_ty, fwd_args, depth + 1);
    }

    bool optional_preserving_conversion_may_have_side_effects(QualType dst_opt_ty,
                                                              QualType src_opt_ty,
                                                              unsigned depth = 0) const {
        if (depth > 8) return true;
        return std_view_conversion_may_have_side_effects(get_optional_value_type(dst_opt_ty),
                                                         get_optional_value_type(src_opt_ty),
                                                         depth + 1) ||
               std_view_conversion_may_have_side_effects(get_optional_error_type(dst_opt_ty),
                                                         get_optional_error_type(src_opt_ty),
                                                         depth + 1);
    }

    bool is_std_pure_hash_key_type(QualType qt) const {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        if (qt->isArithmeticType() || qt->isEnumeralType() || qt->isPointerType() ||
            qt->isNullPtrType()) {
            return true;
        }
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        const llvm::StringRef name = def->getName();
        if (name == "basic_string" || name == "basic_string_view") {
            return has_std_string_default_traits(def);
        }
        return false;
    }

    std::optional<QualType> get_std_assoc_functor_type(const CXXRecordDecl* def,
                                                       unsigned idx) const {
        if (!def || !is_std_non_user_specialized(def)) return std::nullopt;
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
        if (!spec) return std::nullopt;
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        if (targs.size() <= idx || targs[idx].getKind() != TemplateArgument::Type) {
            return std::nullopt;
        }
        return targs[idx].getAsType();
    }

    bool is_std_matching_functor_spec(const CXXRecordDecl* fn_rd,
                                      QualType key_ty,
                                      bool allow_void) const {
        const auto* spec = dyn_cast_or_null<ClassTemplateSpecializationDecl>(fn_rd);
        if (!spec) return false;
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        if (targs.size() != 1 || targs[0].getKind() != TemplateArgument::Type) return false;
        const QualType fn_ty =
            targs[0].getAsType().getNonReferenceType().getCanonicalType().getUnqualifiedType();
        if (allow_void && fn_ty->isVoidType()) return true;
        const QualType k_ty = key_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        return fn_ty == k_ty;
    }

    bool has_std_ordered_assoc_pure_comparator(const CXXRecordDecl* def,
                                               llvm::StringRef cls,
                                               llvm::ArrayRef<const Expr*> args) {
        const auto* spec = dyn_cast_or_null<ClassTemplateSpecializationDecl>(def);
        if (!spec) return false;
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        const unsigned cmp_idx = (cls == "map" || cls == "multimap") ? 2 : 1;
        if (targs.size() <= cmp_idx || targs[0].getKind() != TemplateArgument::Type ||
            targs[cmp_idx].getKind() != TemplateArgument::Type) {
            return false;
        }
        const CXXRecordDecl* cmp_rd =
            targs[cmp_idx].getAsType().getNonReferenceType()->getAsCXXRecordDecl();
        if (!cmp_rd || !cmp_rd->isInStdNamespace() || !cmp_rd->getIdentifier()) return false;
        const llvm::StringRef cmp_name = cmp_rd->getName();
        if (cmp_name != "less" && cmp_name != "greater") return false;
        if (!is_std_non_user_specialized(cmp_rd)) return false;
        const QualType key_ty = targs[0].getAsType();
        if (!is_std_matching_functor_spec(cmp_rd, key_ty, /*allow_void=*/true)) {
            return false;
        }
        if (type_comparison_may_have_side_effects(key_ty, /*is_ordering=*/true)) {
            return false;
        }
        for (const Expr* arg : args) {
            if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
            if (type_pair_comparison_may_have_side_effects(key_ty, arg->getType(),
                                                           /*is_ordering=*/true)) {
                return false;
            }
        }
        return true;
    }

    bool has_std_unordered_assoc_pure_hash(const CXXRecordDecl* def,
                                           llvm::StringRef cls,
                                           llvm::ArrayRef<const Expr*> args) {
        const auto* spec = dyn_cast_or_null<ClassTemplateSpecializationDecl>(def);
        if (!spec) return false;
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        const unsigned hash_idx =
            (cls == "unordered_map" || cls == "unordered_multimap") ? 2 : 1;
        if (targs.size() <= hash_idx || targs[0].getKind() != TemplateArgument::Type ||
            targs[hash_idx].getKind() != TemplateArgument::Type) {
            return false;
        }
        const CXXRecordDecl* hash_rd =
            targs[hash_idx].getAsType().getNonReferenceType()->getAsCXXRecordDecl();
        if (!hash_rd || !hash_rd->isInStdNamespace() || !hash_rd->getIdentifier() ||
            hash_rd->getName() != "hash" || !is_std_non_user_specialized(hash_rd)) {
            return false;
        }
        const QualType key_ty = targs[0].getAsType();
        if (!is_std_matching_functor_spec(hash_rd, key_ty, /*allow_void=*/false) ||
            !is_std_pure_hash_key_type(key_ty)) {
            return false;
        }
        for (const Expr* arg : args) {
            if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
            if (!is_std_pure_hash_key_type(arg->getType()) ||
                std_view_conversion_may_have_side_effects(key_ty, arg->getType())) {
                return false;
            }
        }
        return true;
    }

    bool has_std_unordered_assoc_pure_ops(const CXXRecordDecl* def,
                                          llvm::StringRef cls,
                                          llvm::ArrayRef<const Expr*> args) {
        const auto* spec = dyn_cast_or_null<ClassTemplateSpecializationDecl>(def);
        if (!spec) return false;
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        const unsigned hash_idx =
            (cls == "unordered_map" || cls == "unordered_multimap") ? 2 : 1;
        const unsigned eq_idx = hash_idx + 1;
        if (targs.size() <= eq_idx || targs[0].getKind() != TemplateArgument::Type ||
            targs[hash_idx].getKind() != TemplateArgument::Type ||
            targs[eq_idx].getKind() != TemplateArgument::Type) {
            return false;
        }
        const CXXRecordDecl* hash_rd =
            targs[hash_idx].getAsType().getNonReferenceType()->getAsCXXRecordDecl();
        const CXXRecordDecl* eq_rd =
            targs[eq_idx].getAsType().getNonReferenceType()->getAsCXXRecordDecl();
        if (!hash_rd || !hash_rd->isInStdNamespace() || !hash_rd->getIdentifier() ||
            hash_rd->getName() != "hash" || !is_std_non_user_specialized(hash_rd)) {
            return false;
        }
        if (!eq_rd || !eq_rd->isInStdNamespace() || !eq_rd->getIdentifier() ||
            eq_rd->getName() != "equal_to" || !is_std_non_user_specialized(eq_rd)) {
            return false;
        }
        const QualType key_ty = targs[0].getAsType();
        if (!is_std_matching_functor_spec(hash_rd, key_ty, /*allow_void=*/false) ||
            !is_std_matching_functor_spec(eq_rd, key_ty, /*allow_void=*/true)) {
            return false;
        }
        if (!is_std_pure_hash_key_type(key_ty) ||
            type_comparison_may_have_side_effects(key_ty, /*is_ordering=*/false)) {
            return false;
        }
        for (const Expr* arg : args) {
            if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
            if (!is_std_pure_hash_key_type(arg->getType()) ||
                type_pair_comparison_may_have_side_effects(key_ty, arg->getType(),
                                                           /*is_ordering=*/false)) {
                return false;
            }
        }
        return true;
    }

    bool record_subobjects_comparison_may_have_side_effects(const CXXRecordDecl* def,
                                                            bool is_ordering,
                                                            unsigned depth) {
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl() || depth > 8) {
            return true;
        }
        for (const CXXBaseSpecifier& base : def->bases()) {
            if (type_comparison_may_have_side_effects(base.getType(), is_ordering, depth + 1)) {
                return true;
            }
        }
        for (const FieldDecl* fd : def->fields()) {
            if (type_comparison_may_have_side_effects(fd->getType(), is_ordering, depth + 1)) {
                return true;
            }
        }
        return false;
    }

    static bool is_comparison_operator_kind(OverloadedOperatorKind ook) {
        switch (ook) {
            case OO_EqualEqual:
            case OO_ExclaimEqual:
            case OO_Less:
            case OO_LessEqual:
            case OO_Greater:
            case OO_GreaterEqual:
            case OO_Spaceship:
                return true;
            default:
                return false;
        }
    }

    bool is_system_header_loc(SourceLocation loc) const {
        if (loc.isInvalid()) return false;
        const auto& sm = context.getSourceManager();
        return sm.isInSystemHeader(sm.getExpansionLoc(loc));
    }

    static bool is_template_constrained(const FunctionTemplateDecl* ftd) {
        if (!ftd) return false;
        if (const TemplateParameterList* tpl = ftd->getTemplateParameters()) {
            if (tpl->hasAssociatedConstraints()) return true;
            for (const NamedDecl* tp : *tpl) {
                if (const auto* ttpd = dyn_cast<TemplateTypeParmDecl>(tp)) {
                    if (ttpd->hasTypeConstraint()) return true;
                    if (ttpd->hasDefaultArgument()) {
                        auto is_dep_default = [](const auto& def_arg) -> bool {
                            using DefTy = std::decay_t<decltype(def_arg)>;
                            if constexpr (std::is_same_v<DefTy, QualType>) {
                                return !def_arg.isNull() && def_arg->isDependentType();
                            } else {
                                const TemplateArgument& ta = def_arg.getArgument();
                                return ta.getKind() == TemplateArgument::Type &&
                                       !ta.getAsType().isNull() &&
                                       ta.getAsType()->isDependentType();
                            }
                        };
                        if (is_dep_default(ttpd->getDefaultArgument())) return true;
                    }
                } else if (const auto* nttp = dyn_cast<NonTypeTemplateParmDecl>(tp)) {
                    if (nttp->getType()->isDependentType()) return true;
                }
            }
        }
        if (const FunctionDecl* tfn = ftd->getTemplatedDecl()) {
            if (static_cast<bool>(tfn->getTrailingRequiresClause())) return true;
            const QualType rty = tfn->getReturnType();
            if (!rty.isNull() && rty->isDependentType() && !isa<AutoType>(rty.getTypePtr())) {
                return true;
            }
        }
        return false;
    }

    void collect_record_friend_comparison_ops(const CXXRecordDecl* rd) {
        if (!rd || !rd->isThisDeclarationADefinition()) return;
        const CXXRecordDecl* canon_rd = rd->getCanonicalDecl();
        for (const FriendDecl* fr : rd->friends()) {
            const NamedDecl* fnd = fr->getFriendDecl();
            if (!fnd) continue;
            if (const auto* fn = dyn_cast<FunctionDecl>(fnd)) {
                if (isa<CXXMethodDecl>(fn) || fn->isImplicit()) continue;
                const OverloadedOperatorKind ook = fn->getOverloadedOperator();
                if (is_comparison_operator_kind(ook) && !is_system_header_loc(fn->getLocation())) {
                    tu_user_cmp_ops.push_back({ook, fn, nullptr, canon_rd});
                }
            } else if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(fnd)) {
                const FunctionDecl* tfn = ftd->getTemplatedDecl();
                if (!tfn || isa<CXXMethodDecl>(tfn)) continue;
                const OverloadedOperatorKind ook = tfn->getOverloadedOperator();
                if (is_comparison_operator_kind(ook) && !is_system_header_loc(ftd->getLocation())) {
                    tu_user_cmp_ops.push_back({ook, nullptr, ftd, canon_rd});
                }
            }
        }
    }

    void collect_user_comparison_ops_in_dc(const DeclContext* dc,
                                           llvm::DenseSet<const Decl*>& visited) {
        if (!dc) return;
        for (const Decl* d : dc->decls()) {
            if (!d) continue;
            if (const auto* nsd = dyn_cast<NamespaceDecl>(d)) {
                if (is_system_header_loc(nsd->getLocation())) continue;
                collect_user_comparison_ops_in_dc(nsd, visited);
                continue;
            }
            if (isa<LinkageSpecDecl>(d) || isa<ExportDecl>(d)) {
                if (is_system_header_loc(d->getLocation())) continue;
                collect_user_comparison_ops_in_dc(cast<DeclContext>(d), visited);
                continue;
            }
            if (const auto* ctd = dyn_cast<ClassTemplateDecl>(d)) {
                if (is_system_header_loc(ctd->getLocation())) continue;
                for (const ClassTemplateSpecializationDecl* spec : ctd->specializations()) {
                    if (!spec || !spec->isThisDeclarationADefinition()) continue;
                    if (is_system_header_loc(spec->getLocation())) continue;
                    if (!visited.insert(spec).second) continue;
                    collect_record_friend_comparison_ops(spec);
                    collect_user_comparison_ops_in_dc(spec, visited);
                }
                continue;
            }
            if (const auto* rd = dyn_cast<CXXRecordDecl>(d)) {
                if (!rd->isThisDeclarationADefinition()) continue;
                if (is_system_header_loc(rd->getLocation())) continue;
                if (!visited.insert(rd).second) continue;
                collect_record_friend_comparison_ops(rd);
                collect_user_comparison_ops_in_dc(rd, visited);
                continue;
            }
            if (const auto* fn = dyn_cast<FunctionDecl>(d)) {
                if (isa<CXXMethodDecl>(fn) || fn->isImplicit()) continue;
                const OverloadedOperatorKind ook = fn->getOverloadedOperator();
                if (is_comparison_operator_kind(ook) && !is_system_header_loc(fn->getLocation())) {
                    tu_user_cmp_ops.push_back({ook, fn, nullptr, nullptr});
                }
                continue;
            }
            if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(d)) {
                const FunctionDecl* tfn = ftd->getTemplatedDecl();
                if (!tfn || isa<CXXMethodDecl>(tfn)) continue;
                const OverloadedOperatorKind ook = tfn->getOverloadedOperator();
                if (is_comparison_operator_kind(ook) && !is_system_header_loc(ftd->getLocation())) {
                    tu_user_cmp_ops.push_back({ook, nullptr, ftd, nullptr});
                }
                continue;
            }
        }
    }

    void scan_tu_user_comparison_ops() {
        if (scanned_tu_user_cmp_ops) return;
        scanned_tu_user_cmp_ops = true;
        const TranslationUnitDecl* tu = context.getTranslationUnitDecl();
        if (!tu) return;
        llvm::DenseSet<const Decl*> visited;
        collect_user_comparison_ops_in_dc(tu, visited);
    }

    static bool is_enclosing_class_of_enum(const CXXRecordDecl* cls, const EnumDecl* ed) {
        if (!cls || !ed) return false;
        const CXXRecordDecl* canon_cls = cls->getCanonicalDecl();
        for (const DeclContext* dc = ed->getDeclContext(); dc; dc = dc->getParent()) {
            const auto* rd = dyn_cast<CXXRecordDecl>(dc);
            if (!rd) break;
            if (rd->getCanonicalDecl() == canon_cls) return true;
        }
        return false;
    }

    static bool op_matches_comparison_category(OverloadedOperatorKind ook, bool is_ordering) {
        if (is_ordering) {
            return ook == OO_Less || ook == OO_LessEqual || ook == OO_Greater ||
                   ook == OO_GreaterEqual || ook == OO_Spaceship;
        }
        return ook == OO_EqualEqual || ook == OO_ExclaimEqual;
    }

    static bool is_deleted_or_defaulted_cmp(const FunctionDecl* fn) {
        if (!fn) return true;
        if (fn->isDeleted() || fn->isDefaulted()) return true;
        if (const FunctionDecl* def_fn = fn->getDefinition()) {
            if (def_fn->isDeleted() || def_fn->isDefaulted()) return true;
        }
        return false;
    }

    static void add_ns_and_inline_parents(const DeclContext* ns,
                                          llvm::SmallVectorImpl<const DeclContext*>& out) {
        while (ns) {
            const DeclContext* prim = ns->getPrimaryContext();
            if (!llvm::is_contained(out, prim)) {
                out.push_back(prim);
            }
            if (const auto* nsd = dyn_cast<NamespaceDecl>(ns); nsd && nsd->isInline()) {
                ns = nsd->getParent() ? nsd->getParent()->getEnclosingNamespaceContext() : nullptr;
            } else {
                break;
            }
        }
    }

    static void collect_enum_associated_namespaces(
        const EnumDecl* ed,
        llvm::SmallVectorImpl<const DeclContext*>& out) {
        if (!ed) return;
        add_ns_and_inline_parents(ed->getEnclosingNamespaceContext(), out);
    }

    bool ftd_reachable_in_namespaces(const FunctionTemplateDecl* ftd,
                                     OverloadedOperatorKind ook,
                                     llvm::ArrayRef<const DeclContext*> assoc_nss) const {
        if (!ftd) return false;
        const DeclContext* ns =
            ftd->getDeclContext() ? ftd->getDeclContext()->getEnclosingNamespaceContext()
                                  : nullptr;
        while (ns) {
            const DeclContext* prim = ns->getPrimaryContext();
            if (prim->isTranslationUnit()) return true;
            for (const DeclContext* ans : assoc_nss) {
                if (ans == prim) return true;
            }
            if (const auto* nsd = dyn_cast<NamespaceDecl>(ns); nsd && nsd->isInline()) {
                ns = nsd->getParent() ? nsd->getParent()->getEnclosingNamespaceContext() : nullptr;
            } else {
                break;
            }
        }
        const DeclarationName dn = context.DeclarationNames.getCXXOperatorName(ook);
        const Decl* canon_ftd = ftd->getCanonicalDecl();
        for (const DeclContext* ans : assoc_nss) {
            for (const NamedDecl* nd : ans->lookup(dn)) {
                if (isa<UsingShadowDecl>(nd)) {
                    const NamedDecl* target = unwrap_using_shadow(nd);
                    if (target && target->getCanonicalDecl() == canon_ftd) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    void collect_type_associated_entities(
        QualType qt,
        llvm::SmallVectorImpl<const CXXRecordDecl*>& assoc_classes,
        llvm::SmallVectorImpl<const DeclContext*>& assoc_nss,
        llvm::DenseSet<const Decl*>& visited,
        unsigned depth) const {
        if (qt.isNull() || depth > 16) return;
        qt = qt.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        if (qt.isNull()) return;
        if (qt->isPointerType()) {
            collect_type_associated_entities(qt->getPointeeType(), assoc_classes, assoc_nss,
                                             visited, depth + 1);
            return;
        }
        if (const auto* at = context.getAsArrayType(qt)) {
            collect_type_associated_entities(at->getElementType(), assoc_classes, assoc_nss,
                                             visited, depth + 1);
            return;
        }
        if (const auto* mpt = qt->getAs<MemberPointerType>()) {
            collect_type_associated_entities(mpt->getPointeeType(), assoc_classes, assoc_nss,
                                             visited, depth + 1);
            if (const CXXRecordDecl* cls_rd = mpt->getMostRecentCXXRecordDecl()) {
                collect_record_associated_entities(cls_rd, assoc_classes, assoc_nss, visited,
                                                   depth + 1);
            }
            return;
        }
        if (const auto* fpt = qt->getAs<FunctionProtoType>()) {
            collect_type_associated_entities(fpt->getReturnType(), assoc_classes, assoc_nss,
                                             visited, depth + 1);
            for (QualType param_ty : fpt->param_types()) {
                collect_type_associated_entities(param_ty, assoc_classes, assoc_nss, visited,
                                                 depth + 1);
            }
            return;
        }
        if (const EnumDecl* ed = qt->getAsEnumDecl()) {
            const EnumDecl* canon_ed = ed->getCanonicalDecl();
            if (!visited.insert(canon_ed).second) return;
            add_ns_and_inline_parents(ed->getEnclosingNamespaceContext(), assoc_nss);
            for (const DeclContext* dc = ed->getDeclContext(); dc; dc = dc->getParent()) {
                if (const auto* enc = dyn_cast<CXXRecordDecl>(dc)) {
                    collect_record_associated_entities(enc, assoc_classes, assoc_nss, visited,
                                                       depth + 1);
                } else {
                    break;
                }
            }
            return;
        }
        if (const CXXRecordDecl* rd = qt->getAsCXXRecordDecl()) {
            collect_record_associated_entities(rd, assoc_classes, assoc_nss, visited, depth);
        }
    }

    void collect_record_associated_entities(
        const CXXRecordDecl* rd,
        llvm::SmallVectorImpl<const CXXRecordDecl*>& assoc_classes,
        llvm::SmallVectorImpl<const DeclContext*>& assoc_nss,
        llvm::DenseSet<const Decl*>& visited,
        unsigned depth = 0) const {
        if (!rd || depth > 16) return;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        const CXXRecordDecl* canon = def->getCanonicalDecl();
        if (!visited.insert(canon).second) return;

        assoc_classes.push_back(canon);
        add_ns_and_inline_parents(def->getEnclosingNamespaceContext(), assoc_nss);

        for (const DeclContext* dc = def->getDeclContext(); dc; dc = dc->getParent()) {
            if (const auto* enc = dyn_cast<CXXRecordDecl>(dc)) {
                collect_record_associated_entities(enc, assoc_classes, assoc_nss, visited,
                                                   depth + 1);
            } else {
                break;
            }
        }

        if (def->isCompleteDefinition() && !def->isInvalidDecl()) {
            for (const CXXBaseSpecifier& base : def->bases()) {
                if (const CXXRecordDecl* brd = base.getType()->getAsCXXRecordDecl()) {
                    collect_record_associated_entities(brd, assoc_classes, assoc_nss, visited,
                                                       depth + 1);
                }
            }
        }

        if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
            if (const ClassTemplateDecl* ctd = spec->getSpecializedTemplate()) {
                if (const DeclContext* dc = ctd->getDeclContext()) {
                    add_ns_and_inline_parents(dc->getEnclosingNamespaceContext(), assoc_nss);
                }
            }
            auto visit_targ = [&](const TemplateArgument& targ, auto&& self) -> void {
                if (targ.getKind() == TemplateArgument::Type) {
                    collect_type_associated_entities(targ.getAsType(), assoc_classes, assoc_nss,
                                                     visited, depth + 1);
                } else if (targ.getKind() == TemplateArgument::Pack) {
                    for (const TemplateArgument& pt : targ.pack_elements()) {
                        self(pt, self);
                    }
                } else if (targ.getKind() == TemplateArgument::Template) {
                    if (const TemplateDecl* td = targ.getAsTemplate().getAsTemplateDecl()) {
                        if (const DeclContext* dc = td->getDeclContext()) {
                            add_ns_and_inline_parents(dc->getEnclosingNamespaceContext(),
                                                      assoc_nss);
                        }
                    }
                }
            };
            for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                visit_targ(targ, visit_targ);
            }
        }
    }

    static bool record_matches_or_derives_from_template(
        const CXXRecordDecl* def,
        const ClassTemplateDecl* target_ctd,
        llvm::SmallPtrSetImpl<const CXXRecordDecl*>& visited) {
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return false;
        const CXXRecordDecl* canon = def->getCanonicalDecl();
        if (!visited.insert(canon).second) return false;
        if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
            if (!target_ctd) return true;
            if (spec->getSpecializedTemplate()->getCanonicalDecl() ==
                target_ctd->getCanonicalDecl()) {
                return true;
            }
        }
        for (const CXXBaseSpecifier& base : def->bases()) {
            const CXXRecordDecl* brd = base.getType()->getAsCXXRecordDecl();
            const CXXRecordDecl* bdef = brd ? brd->getDefinition() : nullptr;
            if (bdef && record_matches_or_derives_from_template(bdef, target_ctd, visited)) {
                return true;
            }
        }
        return false;
    }

    static bool record_concrete_param_can_accept(QualType param_ty, const CXXRecordDecl* def) {
        if (param_ty.isNull() || !def) return false;
        const QualType p = param_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        const CXXRecordDecl* p_rd = p->getAsCXXRecordDecl();
        if (!p_rd) return false;
        const CXXRecordDecl* p_def = p_rd->getDefinition();
        if (!p_def) p_def = p_rd;
        if (p_def->getCanonicalDecl() == def->getCanonicalDecl()) return true;
        return def->isCompleteDefinition() && p_def->isCompleteDefinition() &&
               def->isDerivedFrom(p_def);
    }

    static bool record_template_param_can_accept(QualType param_ty, const CXXRecordDecl* def) {
        if (param_ty.isNull() || !def) return false;
        const QualType nr = param_ty.getNonReferenceType();
        if (!nr->isDependentType()) {
            return record_concrete_param_can_accept(nr, def);
        }
        const Type* t = nr.getCanonicalType().getTypePtr();
        if (isa<PointerType, MemberPointerType, ArrayType, FunctionType, RecordType>(t)) {
            return false;
        }
        if (const auto* tst = dyn_cast<TemplateSpecializationType>(t)) {
            const TemplateDecl* td = tst->getTemplateName().getAsTemplateDecl();
            if (!td) {
                llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited;
                return record_matches_or_derives_from_template(def, nullptr, visited);
            }
            if (const auto* ctd = dyn_cast<ClassTemplateDecl>(td)) {
                llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited;
                return record_matches_or_derives_from_template(def, ctd, visited);
            }
            if (isa<TypeAliasTemplateDecl>(td)) {
                return true;
            }
            return false;
        }
        if (const auto* icnt = dyn_cast<InjectedClassNameType>(t)) {
            const CXXRecordDecl* ird = icnt->getDecl();
            const ClassTemplateDecl* ctd = ird ? ird->getDescribedClassTemplate() : nullptr;
            if (!ctd) return false;
            llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited;
            return record_matches_or_derives_from_template(def, ctd, visited);
        }
        return true;
    }

    bool qual_concrete_param_can_accept(QualType param_ty, QualType arg_ty) const {
        if (param_ty.isNull() || arg_ty.isNull()) return false;
        const QualType p = param_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        const QualType a = arg_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        if (p.isNull() || a.isNull()) return false;
        if (const CXXRecordDecl* a_rd = a->getAsCXXRecordDecl()) {
            const CXXRecordDecl* a_def = a_rd->getDefinition();
            if (!a_def) a_def = a_rd;
            return record_concrete_param_can_accept(p, a_def);
        }
        if (p == a) return true;
        if (a->isNullPtrType()) {
            return p->isNullPtrType() || p->isPointerType() || p->isMemberPointerType();
        }
        auto ptr_pointee_compatible = [](QualType p_ptee, QualType a_ptee) -> bool {
            p_ptee = p_ptee.getCanonicalType().getUnqualifiedType();
            a_ptee = a_ptee.getCanonicalType().getUnqualifiedType();
            if (p_ptee == a_ptee || p_ptee->isVoidType()) return true;
            const CXXRecordDecl* p_rd = p_ptee->getAsCXXRecordDecl();
            const CXXRecordDecl* a_rd = a_ptee->getAsCXXRecordDecl();
            if (p_rd && a_rd) {
                const CXXRecordDecl* p_def = p_rd->getDefinition() ? p_rd->getDefinition() : p_rd;
                const CXXRecordDecl* a_def = a_rd->getDefinition() ? a_rd->getDefinition() : a_rd;
                return a_def->isCompleteDefinition() && p_def->isCompleteDefinition() &&
                       a_def->isDerivedFrom(p_def);
            }
            return false;
        };
        if (const auto* at = context.getAsArrayType(a)) {
            return p->isPointerType() &&
                   ptr_pointee_compatible(p->getPointeeType(), at->getElementType());
        }
        if (a->isPointerType()) {
            return p->isPointerType() &&
                   ptr_pointee_compatible(p->getPointeeType(), a->getPointeeType());
        }
        if (a->isMemberPointerType()) {
            return p->isMemberPointerType();
        }
        if (a->isArithmeticType() && !a->isEnumeralType()) {
            return p->isArithmeticType() && !p->isEnumeralType();
        }
        if (a->isEnumeralType() && !a->isScopedEnumeralType()) {
            return p->isArithmeticType() && !p->isEnumeralType();
        }
        return false;
    }

    bool qual_template_param_can_accept(QualType param_ty, QualType arg_ty) const {
        if (param_ty.isNull() || arg_ty.isNull()) return false;
        const QualType a = arg_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        if (a.isNull()) return false;
        if (const CXXRecordDecl* a_rd = a->getAsCXXRecordDecl()) {
            const CXXRecordDecl* a_def = a_rd->getDefinition();
            if (!a_def) a_def = a_rd;
            return record_template_param_can_accept(param_ty, a_def);
        }
        const QualType nr = param_ty.getNonReferenceType();
        if (!nr->isDependentType()) {
            return qual_concrete_param_can_accept(nr, a);
        }
        const Type* t = nr.getCanonicalType().getTypePtr();
        if (isa<RecordType, TemplateSpecializationType, InjectedClassNameType>(t)) {
            return false;
        }
        if (isa<PointerType>(t)) {
            return a->isPointerType() || a->isArrayType();
        }
        if (isa<ArrayType>(t)) {
            return a->isArrayType();
        }
        if (isa<MemberPointerType>(t)) {
            return a->isMemberPointerType();
        }
        if (isa<FunctionType>(t)) {
            return a->isFunctionType();
        }
        return true;
    }

    bool qual_pair_non_member_comparison_may_have_side_effects(QualType lhs,
                                                               QualType rhs,
                                                               bool is_ordering) {
        if (lhs.isNull() || rhs.isNull()) return true;
        lhs = lhs.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        rhs = rhs.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        if (lhs.isNull() || rhs.isNull()) return true;

        if (const CXXRecordDecl* rd_a = lhs->getAsCXXRecordDecl()) {
            const CXXRecordDecl* def_a = rd_a->getDefinition();
            if (!def_a || !def_a->isCompleteDefinition() || def_a->isInvalidDecl()) return true;
        }
        if (const CXXRecordDecl* rd_b = rhs->getAsCXXRecordDecl()) {
            const CXXRecordDecl* def_b = rd_b->getDefinition();
            if (!def_b || !def_b->isCompleteDefinition() || def_b->isInvalidDecl()) return true;
        }

        scan_tu_user_comparison_ops();

        llvm::SmallVector<const CXXRecordDecl*, 8> assoc_classes;
        llvm::SmallVector<const DeclContext*, 8> assoc_nss;
        llvm::DenseSet<const Decl*> visited_entities;
        collect_type_associated_entities(lhs, assoc_classes, assoc_nss, visited_entities, 0);
        const bool same_ty = (lhs == rhs);
        if (!same_ty) {
            collect_type_associated_entities(rhs, assoc_classes, assoc_nss, visited_entities, 0);
        }

        auto is_assoc_class = [&](const CXXRecordDecl* cls) -> bool {
            if (!cls) return false;
            return llvm::is_contained(assoc_classes, cls->getCanonicalDecl());
        };

        auto concrete_fn_matches = [&](const FunctionDecl* fn) -> bool {
            if (!fn || fn->isInvalidDecl() || is_deleted_or_defaulted_cmp(fn)) return false;
            if (fn->getNumParams() != 2) return false;
            const QualType p0 = fn->getParamDecl(0)->getType();
            const QualType p1 = fn->getParamDecl(1)->getType();
            if (qual_concrete_param_can_accept(p0, lhs) &&
                qual_concrete_param_can_accept(p1, rhs)) {
                return true;
            }
            if (!same_ty && qual_concrete_param_can_accept(p0, rhs) &&
                qual_concrete_param_can_accept(p1, lhs)) {
                return true;
            }
            return false;
        };

        auto check_op = [&](const UserComparisonOp& op) -> bool {
            if (!op_matches_comparison_category(op.op, is_ordering)) return false;
            if (op.friend_class && !is_assoc_class(op.friend_class)) return false;
            if (op.fn) {
                return concrete_fn_matches(op.fn);
            }
            if (op.ftd) {
                for (const FunctionDecl* spec : op.ftd->specializations()) {
                    if (concrete_fn_matches(spec)) return true;
                }
                const FunctionDecl* tfn = op.ftd->getTemplatedDecl();
                if (!tfn || tfn->isDeleted() || tfn->getNumParams() != 2) return false;
                const QualType p0 = tfn->getParamDecl(0)->getType();
                const QualType p1 = tfn->getParamDecl(1)->getType();
                const bool fwd_ok = qual_template_param_can_accept(p0, lhs) &&
                                    qual_template_param_can_accept(p1, rhs);
                const bool rev_ok = !same_ty && qual_template_param_can_accept(p0, rhs) &&
                                    qual_template_param_can_accept(p1, lhs);
                if (!fwd_ok && !rev_ok) {
                    return false;
                }
                const QualType p0_nr = p0.getNonReferenceType();
                const QualType p1_nr = p1.getNonReferenceType();
                if (is_template_constrained(op.ftd)) {
                    return !p0_nr->isDependentType() && !p1_nr->isDependentType();
                }
                const bool names_concrete_record =
                    (!p0_nr->isDependentType() && p0_nr->getAsCXXRecordDecl() != nullptr) ||
                    (!p1_nr->isDependentType() && p1_nr->getAsCXXRecordDecl() != nullptr);
                if (names_concrete_record) return true;
                if (op.friend_class) {
                    return is_assoc_class(op.friend_class);
                }
                if (ftd_reachable_in_namespaces(op.ftd, op.op, assoc_nss)) {
                    return true;
                }
            }
            return false;
        };

        for (const UserComparisonOp& op : tu_user_cmp_ops) {
            if (check_op(op)) return true;
        }

        // Also inspect friends of associated classes directly (covers local structs inside
        // function bodies that are not visited by TU-level namespace/record scanning).
        for (const CXXRecordDecl* canon_cls : assoc_classes) {
            const CXXRecordDecl* cls_def = canon_cls->getDefinition();
            if (!cls_def || !cls_def->isCompleteDefinition() || cls_def->isInvalidDecl()) continue;
            for (const FriendDecl* fr : cls_def->friends()) {
                const NamedDecl* fnd = fr->getFriendDecl();
                if (!fnd) continue;
                if (const auto* fn = dyn_cast<FunctionDecl>(fnd)) {
                    if (isa<CXXMethodDecl>(fn) || fn->isImplicit()) continue;
                    const OverloadedOperatorKind ook = fn->getOverloadedOperator();
                    if (is_comparison_operator_kind(ook) &&
                        !is_system_header_loc(fn->getLocation()) &&
                        check_op({ook, fn, nullptr, canon_cls})) {
                        return true;
                    }
                } else if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(fnd)) {
                    const FunctionDecl* tfn = ftd->getTemplatedDecl();
                    if (!tfn || isa<CXXMethodDecl>(tfn)) continue;
                    const OverloadedOperatorKind ook = tfn->getOverloadedOperator();
                    if (is_comparison_operator_kind(ook) &&
                        !is_system_header_loc(ftd->getLocation()) &&
                        check_op({ook, nullptr, ftd, canon_cls})) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    bool enum_pair_comparison_may_have_side_effects(QualType lhs,
                                                    QualType rhs,
                                                    bool is_ordering) {
        if (lhs.isNull() || rhs.isNull()) return true;
        lhs = lhs.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        rhs = rhs.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        if (lhs.isNull() || rhs.isNull()) return true;

        scan_tu_user_comparison_ops();

        const EnumDecl* lhs_ed = lhs->getAsEnumDecl();
        const EnumDecl* rhs_ed = rhs->getAsEnumDecl();
        if (!lhs_ed && !rhs_ed) return false;

        llvm::SmallVector<const DeclContext*, 4> assoc_nss;
        collect_enum_associated_namespaces(lhs_ed, assoc_nss);
        if (rhs_ed && rhs_ed != lhs_ed) {
            collect_enum_associated_namespaces(rhs_ed, assoc_nss);
        }

        auto is_non_enum_arithmetic = [](QualType qt) -> bool {
            return qt->isArithmeticType() && !qt->isEnumeralType();
        };

        auto concrete_param_can_accept = [&](QualType param_ty, QualType arg_ty) -> bool {
            if (param_ty.isNull() || arg_ty.isNull()) return false;
            const QualType p =
                param_ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
            if (p == arg_ty) return true;
            if (arg_ty->isEnumeralType() && !arg_ty->isScopedEnumeralType()) {
                return is_non_enum_arithmetic(p);
            }
            if (is_non_enum_arithmetic(arg_ty)) {
                return is_non_enum_arithmetic(p);
            }
            return false;
        };

        auto concrete_fn_matches = [&](const FunctionDecl* fn) -> bool {
            if (!fn || fn->isInvalidDecl() || fn->isDeleted() || fn->getNumParams() != 2) {
                return false;
            }
            const QualType p0 = fn->getParamDecl(0)->getType();
            const QualType p1 = fn->getParamDecl(1)->getType();
            if (concrete_param_can_accept(p0, lhs) && concrete_param_can_accept(p1, rhs)) {
                return true;
            }
            if (lhs != rhs && concrete_param_can_accept(p0, rhs) &&
                concrete_param_can_accept(p1, lhs)) {
                return true;
            }
            return false;
        };

        auto template_param_can_accept = [&](QualType param_ty, QualType arg_ty) -> bool {
            if (param_ty.isNull() || arg_ty.isNull()) return false;
            const QualType nr = param_ty.getNonReferenceType();
            if (!nr->isDependentType()) {
                return concrete_param_can_accept(nr, arg_ty);
            }
            const Type* t = nr.getCanonicalType().getTypePtr();
            if (isa<PointerType, MemberPointerType, ArrayType, FunctionType, RecordType,
                    TemplateSpecializationType, InjectedClassNameType>(t)) {
                return false;
            }
            return true;
        };

        auto is_enclosing_cls = [&](const CXXRecordDecl* cls) -> bool {
            return is_enclosing_class_of_enum(cls, lhs_ed) ||
                   is_enclosing_class_of_enum(cls, rhs_ed);
        };

        auto ftd_reachable_from_enum = [&](const FunctionTemplateDecl* ftd,
                                           const CXXRecordDecl* friend_cls,
                                           OverloadedOperatorKind ook) -> bool {
            if (friend_cls) {
                return is_enclosing_cls(friend_cls);
            }
            return ftd_reachable_in_namespaces(ftd, ook, assoc_nss);
        };

        auto check_op = [&](const UserComparisonOp& op) -> bool {
            if (!op_matches_comparison_category(op.op, is_ordering)) return false;
            if (op.friend_class && !is_enclosing_cls(op.friend_class)) return false;
            if (op.fn) {
                return concrete_fn_matches(op.fn);
            }
            if (op.ftd) {
                for (const FunctionDecl* spec : op.ftd->specializations()) {
                    if (concrete_fn_matches(spec)) return true;
                }
                const FunctionDecl* tfn = op.ftd->getTemplatedDecl();
                if (!tfn || tfn->getNumParams() != 2) return false;
                const QualType p0 = tfn->getParamDecl(0)->getType();
                const QualType p1 = tfn->getParamDecl(1)->getType();
                const bool fwd_ok = template_param_can_accept(p0, lhs) &&
                                    template_param_can_accept(p1, rhs);
                const bool rev_ok = lhs != rhs && template_param_can_accept(p0, rhs) &&
                                    template_param_can_accept(p1, lhs);
                if (!fwd_ok && !rev_ok) return false;
                const QualType p0_nr = p0.getNonReferenceType();
                const QualType p1_nr = p1.getNonReferenceType();
                const bool names_concrete_enum =
                    (!p0_nr->isDependentType() && p0_nr->isEnumeralType()) ||
                    (!p1_nr->isDependentType() && p1_nr->isEnumeralType());
                if (names_concrete_enum) return true;
                if (!is_template_constrained(op.ftd) &&
                    ftd_reachable_from_enum(op.ftd, op.friend_class, op.op)) {
                    return true;
                }
            }
            return false;
        };

        for (const UserComparisonOp& op : tu_user_cmp_ops) {
            if (check_op(op)) return true;
        }

        // Also inspect enclosing record friends directly for local enums inside function bodies.
        auto check_local_enclosing_friends = [&](const EnumDecl* ed) -> bool {
            if (!ed) return false;
            for (const DeclContext* dc = ed->getDeclContext(); dc; dc = dc->getParent()) {
                const auto* rd = dyn_cast<CXXRecordDecl>(dc);
                if (!rd) break;
                const CXXRecordDecl* def = rd->getDefinition();
                if (!def) continue;
                const CXXRecordDecl* canon_rd = def->getCanonicalDecl();
                for (const FriendDecl* fr : def->friends()) {
                    const NamedDecl* fnd = fr->getFriendDecl();
                    if (!fnd) continue;
                    if (const auto* fn = dyn_cast<FunctionDecl>(fnd)) {
                        if (isa<CXXMethodDecl>(fn) || fn->isImplicit()) continue;
                        const OverloadedOperatorKind ook = fn->getOverloadedOperator();
                        if (is_comparison_operator_kind(ook) &&
                            !is_system_header_loc(fn->getLocation()) &&
                            check_op({ook, fn, nullptr, canon_rd})) {
                            return true;
                        }
                    } else if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(fnd)) {
                        const FunctionDecl* tfn = ftd->getTemplatedDecl();
                        if (!tfn || isa<CXXMethodDecl>(tfn)) continue;
                        const OverloadedOperatorKind ook = tfn->getOverloadedOperator();
                        if (is_comparison_operator_kind(ook) &&
                            !is_system_header_loc(ftd->getLocation()) &&
                            check_op({ook, nullptr, ftd, canon_rd})) {
                            return true;
                        }
                    }
                }
            }
            return false;
        };
        if (check_local_enclosing_friends(lhs_ed) ||
            (rhs_ed && rhs_ed != lhs_ed && check_local_enclosing_friends(rhs_ed))) {
            return true;
        }
        return false;
    }

    bool type_comparison_may_have_side_effects(QualType qt,
                                               bool is_ordering,
                                               unsigned depth = 0) {
        if (qt.isNull() || depth > 8) return true;
        qt = context.getBaseElementType(qt.getNonReferenceType());
        if (qt.isNull()) return false;
        if (qt->isEnumeralType()) {
            return enum_pair_comparison_may_have_side_effects(qt, qt, is_ordering);
        }
        if ((qt->isArithmeticType() && !qt->isEnumeralType()) || qt->isNullPtrType() ||
            qt->isPointerType() || qt->isMemberPointerType()) {
            return false;
        }
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return true;

        // Check user non-member/ADL/friend comparisons before exempting any standard
        // iterator, smart pointer, wrapper, or container type (their template arguments,
        // including pointer arguments like model::Tag*, can introduce user ADL namespaces).
        if (qual_pair_non_member_comparison_may_have_side_effects(qt, qt, is_ordering)) {
            return true;
        }

        if (is_std_cmp_cat_tag(def)) return false;
        if (is_std_iterator_record(def, depth + 1)) {
            const QualType base_it = get_std_iterator_adaptor_base_type(def);
            if (!base_it.isNull()) {
                return type_comparison_may_have_side_effects(base_it, is_ordering, depth + 1);
            }
            return false;
        }

        if (def->isInStdNamespace() && def->getIdentifier()) {
            const llvm::StringRef name = def->getName();
            if (name == "unique_ptr") {
                return !is_std_non_user_specialized(def) ||
                       !unique_ptr_has_builtin_pointer_type(def);
            }
            if (name == "shared_ptr" || name == "bitset" ||
                name == "error_code" || name == "error_condition" || name == "monostate" ||
                name == "nullopt_t" || name == "strong_ordering" || name == "weak_ordering" ||
                name == "partial_ordering" || name == "type_index") {
                return !is_std_non_user_specialized(def);
            }
            if (name == "basic_string_view") {
                return !has_std_string_view_default_traits(def);
            }
            if (name == "basic_string") {
                return !has_std_string_default_traits_and_allocator(def);
            }
            if (name == "optional" || name == "expected" || name == "unexpected" ||
                name == "variant" || name == "tuple" || name == "pair" || name == "array" ||
                name == "reference_wrapper") {
                if (!is_std_non_user_specialized(def)) return true;
                if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                    for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                        if (targ.getKind() == TemplateArgument::Type) {
                            if (type_comparison_may_have_side_effects(targ.getAsType(), is_ordering,
                                                                      depth + 1)) {
                                return true;
                            }
                        } else if (targ.getKind() == TemplateArgument::Pack) {
                            for (const TemplateArgument& pt : targ.pack_elements()) {
                                if (pt.getKind() == TemplateArgument::Type &&
                                    type_comparison_may_have_side_effects(pt.getAsType(),
                                                                          is_ordering, depth + 1)) {
                                    return true;
                                }
                            }
                        }
                    }
                    return false;
                }
                return true;
            }
            if (name == "vector" || name == "deque" || name == "list" || name == "forward_list") {
                if (!is_std_non_user_specialized(def)) return true;
                if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                    const TemplateArgumentList& targs = spec->getTemplateArgs();
                    if (targs.size() >= 2 && targs[0].getKind() == TemplateArgument::Type &&
                        targs[1].getKind() == TemplateArgument::Type &&
                        is_std_allocator_type(targs[1].getAsType())) {
                        return type_comparison_may_have_side_effects(targs[0].getAsType(),
                                                                     is_ordering, depth + 1);
                    }
                }
                return true;
            }
            if (name == "set" || name == "multiset" || name == "map" || name == "multimap") {
                if (!is_std_non_user_specialized(def)) return true;
                if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                    const TemplateArgumentList& targs = spec->getTemplateArgs();
                    const unsigned key_val_count = (name == "map" || name == "multimap") ? 2 : 1;
                    if (targs.size() >= key_val_count + 2) {
                        const TemplateArgument& cmp_arg = targs[key_val_count];
                        const TemplateArgument& alloc_arg = targs[key_val_count + 1];
                        if (cmp_arg.getKind() == TemplateArgument::Type &&
                            alloc_arg.getKind() == TemplateArgument::Type &&
                            is_std_allocator_type(alloc_arg.getAsType())) {
                            const CXXRecordDecl* cmp_rd =
                                cmp_arg.getAsType().getNonReferenceType()->getAsCXXRecordDecl();
                            if (cmp_rd && cmp_rd->isInStdNamespace() && cmp_rd->getIdentifier() &&
                                (cmp_rd->getName() == "less" || cmp_rd->getName() == "greater") &&
                                is_std_non_user_specialized(cmp_rd)) {
                                for (unsigned i = 0; i < key_val_count; ++i) {
                                    if (targs[i].getKind() != TemplateArgument::Type ||
                                        type_comparison_may_have_side_effects(targs[i].getAsType(),
                                                                              is_ordering,
                                                                              depth + 1)) {
                                        return true;
                                    }
                                }
                                return false;
                            }
                        }
                    }
                }
                return true;
            }
            return true;
        }

        // For non-std records encountered as subobjects (e.g., inside std::optional<T> or a
        // defaulted outer comparison), allow them only when the record itself has a defaulted
        // comparison for this category, no user-provided member/friend/namespace-scope
        // comparison for this category, and all bases/fields are recursively pure.
        bool has_defaulted_eq = false;
        bool has_defaulted_spaceship = false;
        bool has_deleted_eq = false;
        auto inspect_cmp = [&](const FunctionDecl* fn) -> bool {
            if (!fn) return false;
            const OverloadedOperatorKind ook = fn->getOverloadedOperator();
            const bool is_eq_op = (ook == OO_EqualEqual || ook == OO_ExclaimEqual);
            const bool is_ord_op = (ook == OO_Less || ook == OO_LessEqual || ook == OO_Greater ||
                                    ook == OO_GreaterEqual || ook == OO_Spaceship);
            if (!is_eq_op && !is_ord_op) return false;
            if (is_ordering) {
                if (is_ord_op && fn->isUserProvided()) return true;
                if (ook == OO_Spaceship && fn->isDefaulted() && !fn->isDeleted()) {
                    has_defaulted_spaceship = true;
                }
            } else {
                if (is_eq_op && fn->isUserProvided()) return true;
                if (ook == OO_EqualEqual && fn->isDeleted()) {
                    has_deleted_eq = true;
                }
                if (ook == OO_EqualEqual && fn->isDefaulted() && !fn->isDeleted()) {
                    has_defaulted_eq = true;
                }
                if (ook == OO_Spaceship && fn->isDefaulted() && !fn->isDeleted()) {
                    has_defaulted_spaceship = true;
                }
            }
            return false;
        };
        for (const CXXMethodDecl* md : def->methods()) {
            if (inspect_cmp(md)) return true;
        }
        for (const Decl* d : def->decls()) {
            const NamedDecl* target = dyn_cast<NamedDecl>(d);
            if (target) target = unwrap_using_shadow(target);
            const auto* ftd = dyn_cast_or_null<FunctionTemplateDecl>(target);
            if (!ftd) continue;
            const auto* tfn = dyn_cast_or_null<CXXMethodDecl>(ftd->getTemplatedDecl());
            if (!tfn) continue;
            const OverloadedOperatorKind ook = tfn->getOverloadedOperator();
            if (!op_matches_comparison_category(ook, is_ordering)) continue;
            for (const FunctionDecl* spec : ftd->specializations()) {
                if (!spec || spec->isInvalidDecl() || is_deleted_or_defaulted_cmp(spec)) continue;
                if (spec->getNumParams() == 1 &&
                    record_concrete_param_can_accept(spec->getParamDecl(0)->getType(), def)) {
                    return true;
                }
            }
            if (!tfn->isDeleted() && tfn->getNumParams() == 1 &&
                record_template_param_can_accept(tfn->getParamDecl(0)->getType(), def)) {
                if (!is_template_constrained(ftd) ||
                    !tfn->getParamDecl(0)->getType().getNonReferenceType()->isDependentType()) {
                    return true;
                }
            }
        }
        for (const FriendDecl* fr : def->friends()) {
            if (const auto* fn = dyn_cast_or_null<FunctionDecl>(fr->getFriendDecl())) {
                if (inspect_cmp(fn)) return true;
            }
        }
        const bool has_defaulted_cmp =
            is_ordering ? has_defaulted_spaceship
                        : (has_defaulted_eq || (has_defaulted_spaceship && !has_deleted_eq));
        if (!has_defaulted_cmp) return true;
        return record_subobjects_comparison_may_have_side_effects(def, is_ordering, depth);
    }

    struct ErrorCodeCmpKinds {
        bool has_error_code = false;
        bool has_error_condition = false;
        bool has_enum = false;
    };

    void collect_error_code_cmp_kinds(QualType qt,
                                      ErrorCodeCmpKinds& out,
                                      unsigned depth = 0) const {
        if (qt.isNull() || depth > 8) return;
        qt = context.getBaseElementType(qt.getNonReferenceType());
        if (qt.isNull()) return;
        if (qt->isEnumeralType()) {
            out.has_enum = true;
            return;
        }
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (def->isInStdNamespace() && def->getIdentifier()) {
            const llvm::StringRef name = def->getName();
            if (name == "error_code") {
                out.has_error_code = true;
                return;
            }
            if (name == "error_condition") {
                out.has_error_condition = true;
                return;
            }
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                    if (targ.getKind() == TemplateArgument::Type) {
                        collect_error_code_cmp_kinds(targ.getAsType(), out, depth + 1);
                    } else if (targ.getKind() == TemplateArgument::Pack) {
                        for (const TemplateArgument& pt : targ.pack_elements()) {
                            if (pt.getKind() == TemplateArgument::Type) {
                                collect_error_code_cmp_kinds(pt.getAsType(), out, depth + 1);
                            }
                        }
                    }
                }
            }
            return;
        }
        if (def->isCompleteDefinition() && !def->isInvalidDecl()) {
            for (const CXXBaseSpecifier& base : def->bases()) {
                collect_error_code_cmp_kinds(base.getType(), out, depth + 1);
            }
            for (const FieldDecl* fd : def->fields()) {
                collect_error_code_cmp_kinds(fd->getType(), out, depth + 1);
            }
        }
    }

    bool std_comparison_may_invoke_error_category_virtual(QualType t0, QualType t1) const {
        const QualType c0 = t0.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        const QualType c1 = t1.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        if (c0 == c1) return false;
        ErrorCodeCmpKinds k0;
        ErrorCodeCmpKinds k1;
        collect_error_code_cmp_kinds(c0, k0);
        collect_error_code_cmp_kinds(c1, k1);
        const bool any_code = k0.has_error_code || k1.has_error_code;
        const bool any_cond = k0.has_error_condition || k1.has_error_condition;
        if (!any_code && !any_cond) return false;
        if (any_code && any_cond) return true;
        if (k0.has_enum || k1.has_enum) return true;
        return false;
    }

    bool is_std_ordering_or_cmp_cat_type(QualType qt) const {
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (is_std_cmp_cat_tag(def)) return true;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        const llvm::StringRef name = def->getName();
        return name == "strong_ordering" || name == "weak_ordering" ||
               name == "partial_ordering";
    }

    QualType get_std_pure_string_char_type(QualType qt) const {
        if (qt.isNull()) return QualType();
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        if (!rd) return QualType();
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return QualType();
        const llvm::StringRef name = def->getName();
        if (name == "basic_string") {
            if (!has_std_string_default_traits_and_allocator(def)) return QualType();
        } else if (name == "basic_string_view") {
            if (!has_std_string_view_default_traits(def)) return QualType();
        } else {
            return QualType();
        }
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
        if (!spec || spec->getTemplateArgs().size() < 1 ||
            spec->getTemplateArgs()[0].getKind() != TemplateArgument::Type) {
            return QualType();
        }
        return spec->getTemplateArgs()[0].getAsType().getCanonicalType().getUnqualifiedType();
    }

    QualType get_cstr_char_type(QualType qt) const {
        if (!is_std_char_pointer_or_array_type(qt)) return QualType();
        qt = qt.getNonReferenceType().getCanonicalType();
        if (qt->isPointerType()) {
            return qt->getPointeeType().getCanonicalType().getUnqualifiedType();
        }
        if (const auto* at = context.getAsArrayType(qt)) {
            return at->getElementType().getCanonicalType().getUnqualifiedType();
        }
        return QualType();
    }

    const ClassTemplateSpecializationDecl* get_std_non_user_spec(
        QualType qt,
        llvm::StringRef expected_name) const {
        if (qt.isNull()) return nullptr;
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        if (!rd) return nullptr;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier() ||
            def->getName() != expected_name) {
            return nullptr;
        }
        if (!is_std_non_user_specialized(def)) return nullptr;
        return dyn_cast<ClassTemplateSpecializationDecl>(def);
    }

    bool extract_std_pair_or_tuple_elements(QualType qt,
                                            llvm::SmallVectorImpl<QualType>& out) const {
        out.clear();
        const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        const llvm::StringRef name = def->getName();
        if (name != "pair" && name != "tuple") return false;
        if (!is_std_non_user_specialized(def)) return false;
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
        if (!spec) return false;
        for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
            if (targ.getKind() == TemplateArgument::Type) {
                out.push_back(targ.getAsType());
            } else if (targ.getKind() == TemplateArgument::Pack) {
                for (const TemplateArgument& pt : targ.pack_elements()) {
                    if (pt.getKind() != TemplateArgument::Type) return false;
                    out.push_back(pt.getAsType());
                }
            } else {
                return false;
            }
        }
        if (name == "pair" && out.size() != 2) return false;
        return true;
    }

    bool type_pair_comparison_may_have_side_effects(QualType lhs,
                                                    QualType rhs,
                                                    bool is_ordering,
                                                    unsigned depth = 0) {
        if (lhs.isNull() || rhs.isNull() || depth > 8) return true;
        lhs = lhs.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        rhs = rhs.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        if (lhs.isNull() || rhs.isNull()) return true;

        // Homogeneous comparison: identical canonical unqualified operand types.
        if (lhs == rhs) {
            return type_comparison_may_have_side_effects(lhs, is_ordering, depth);
        }

        // Built-in non-enum arithmetic/pointer/nullptr_t/array-to-pointer comparisons can
        // never invoke overloaded operators. Unscoped enum vs non-enum arithmetic can invoke
        // user-defined comparison operators. Scoped enums and distinct enum pairs never have
        // safe built-in heterogeneous comparisons.
        auto is_non_enum_arithmetic = [](QualType qt) -> bool {
            return qt->isArithmeticType() && !qt->isEnumeralType();
        };
        auto is_builtin_non_enum_scalar_or_ptr = [&](QualType qt) -> bool {
            return is_non_enum_arithmetic(qt) || qt->isNullPtrType() || qt->isPointerType() ||
                   qt->isMemberPointerType() || qt->isArrayType();
        };
        auto is_unscoped_enum = [](QualType qt) -> bool {
            return qt->isEnumeralType() && !qt->isScopedEnumeralType();
        };
        if (is_builtin_non_enum_scalar_or_ptr(lhs) && is_builtin_non_enum_scalar_or_ptr(rhs)) {
            return false;
        }
        if ((is_unscoped_enum(lhs) && is_non_enum_arithmetic(rhs)) ||
            (is_unscoped_enum(rhs) && is_non_enum_arithmetic(lhs))) {
            return enum_pair_comparison_may_have_side_effects(lhs, rhs, is_ordering);
        }

        // Check user non-member/ADL/friend comparisons before exempting any standard
        // iterator, smart pointer, wrapper, or container pair.
        if (lhs->getAsCXXRecordDecl() || rhs->getAsCXXRecordDecl()) {
            if (qual_pair_non_member_comparison_may_have_side_effects(lhs, rhs, is_ordering)) {
                return true;
            }
        }

        // Standard comparison category tags (e.g., strong_ordering vs 0 / __unspec).
        auto is_non_enum_integer = [](QualType qt) -> bool {
            return qt->isIntegerType() && !qt->isEnumeralType();
        };
        if (is_std_ordering_or_cmp_cat_type(lhs) &&
            (is_std_ordering_or_cmp_cat_type(rhs) || rhs->isNullPtrType() ||
             is_non_enum_integer(rhs))) {
            return false;
        }
        if (is_std_ordering_or_cmp_cat_type(rhs) &&
            (lhs->isNullPtrType() || is_non_enum_integer(lhs))) {
            return false;
        }

        // Standard container iterators (e.g., iterator vs const_iterator).
        if (const CXXRecordDecl* lhs_rd = lhs->getAsCXXRecordDecl()) {
            if (const CXXRecordDecl* rhs_rd = rhs->getAsCXXRecordDecl()) {
                const CXXRecordDecl* lhs_def =
                    lhs_rd->getDefinition() ? lhs_rd->getDefinition() : lhs_rd;
                const CXXRecordDecl* rhs_def =
                    rhs_rd->getDefinition() ? rhs_rd->getDefinition() : rhs_rd;
                if (is_std_iterator_record(lhs_def, depth + 1) &&
                    is_std_iterator_record(rhs_def, depth + 1)) {
                    const QualType lhs_base = get_std_iterator_adaptor_base_type(lhs_def);
                    const QualType rhs_base = get_std_iterator_adaptor_base_type(rhs_def);
                    if (!lhs_base.isNull() || !rhs_base.isNull()) {
                        if (lhs_base.isNull() || rhs_base.isNull() ||
                            lhs_def->getName() != rhs_def->getName()) {
                            return true;
                        }
                        return type_pair_comparison_may_have_side_effects(
                            lhs_base, rhs_base, is_ordering, depth + 1);
                    }
                    return false;
                }
            }
        }

        // std::basic_string / std::basic_string_view vs each other or C-string pointers/arrays
        // with the same character type and default std::char_traits.
        const QualType lhs_str_char = get_std_pure_string_char_type(lhs);
        const QualType rhs_str_char = get_std_pure_string_char_type(rhs);
        if (!lhs_str_char.isNull() && !rhs_str_char.isNull()) {
            return lhs_str_char != rhs_str_char;
        }
        if (!lhs_str_char.isNull()) {
            const QualType rhs_cstr_char = get_cstr_char_type(rhs);
            if (!rhs_cstr_char.isNull() && lhs_str_char == rhs_cstr_char) {
                return false;
            }
        }
        if (!rhs_str_char.isNull()) {
            const QualType lhs_cstr_char = get_cstr_char_type(lhs);
            if (!lhs_cstr_char.isNull() && rhs_str_char == lhs_cstr_char) {
                return false;
            }
        }

        // Smart pointers and nullable function wrappers.
        auto is_pure_std_unique_ptr = [&](QualType qt) -> bool {
            const auto* spec = get_std_non_user_spec(qt, "unique_ptr");
            return spec && unique_ptr_has_builtin_pointer_type(spec);
        };
        auto is_pure_std_shared_ptr = [&](QualType qt) -> bool {
            return get_std_non_user_spec(qt, "shared_ptr") != nullptr;
        };
        auto is_pure_std_function_wrapper = [&](QualType qt) -> bool {
            return get_std_non_user_spec(qt, "function") != nullptr ||
                   get_std_non_user_spec(qt, "move_only_function") != nullptr ||
                   get_std_non_user_spec(qt, "copyable_function") != nullptr;
        };
        if (is_pure_std_unique_ptr(lhs) &&
            (is_pure_std_unique_ptr(rhs) || rhs->isNullPtrType())) {
            return false;
        }
        if (is_pure_std_unique_ptr(rhs) && lhs->isNullPtrType()) {
            return false;
        }
        if (is_pure_std_shared_ptr(lhs) &&
            (is_pure_std_shared_ptr(rhs) || rhs->isNullPtrType())) {
            return false;
        }
        if (is_pure_std_shared_ptr(rhs) && lhs->isNullPtrType()) {
            return false;
        }
        if ((is_pure_std_function_wrapper(lhs) && rhs->isNullPtrType()) ||
            (is_pure_std_function_wrapper(rhs) && lhs->isNullPtrType())) {
            return false;
        }

        auto get_targ_type = [](const ClassTemplateSpecializationDecl* spec,
                                unsigned idx) -> QualType {
            if (!spec) return QualType();
            const TemplateArgumentList& targs = spec->getTemplateArgs();
            if (targs.size() > idx && targs[idx].getKind() == TemplateArgument::Type) {
                return targs[idx].getAsType();
            }
            return QualType();
        };

        // std::optional<T>:
        // - optional<T> vs nullopt_t only inspects engagement.
        // - optional<T> vs optional<U> or optional<T> vs U compares (T, U).
        const auto* lhs_opt = get_std_non_user_spec(lhs, "optional");
        const auto* rhs_opt = get_std_non_user_spec(rhs, "optional");
        if (lhs_opt || rhs_opt) {
            if ((lhs_opt && is_std_nullopt_tag_type(rhs)) ||
                (rhs_opt && is_std_nullopt_tag_type(lhs))) {
                return false;
            }
            const QualType next_lhs = lhs_opt ? get_targ_type(lhs_opt, 0) : lhs;
            const QualType next_rhs = rhs_opt ? get_targ_type(rhs_opt, 0) : rhs;
            return type_pair_comparison_may_have_side_effects(next_lhs, next_rhs, is_ordering,
                                                              depth + 1);
        }

        // std::expected<T, E> and std::unexpected<E>.
        const auto* lhs_exp = get_std_non_user_spec(lhs, "expected");
        const auto* rhs_exp = get_std_non_user_spec(rhs, "expected");
        const auto* lhs_unexp = get_std_non_user_spec(lhs, "unexpected");
        const auto* rhs_unexp = get_std_non_user_spec(rhs, "unexpected");
        if (lhs_exp || rhs_exp || lhs_unexp || rhs_unexp) {
            if (is_ordering) return true;
            if (lhs_exp && rhs_exp) {
                const QualType t1 = get_targ_type(lhs_exp, 0);
                const QualType e1 = get_targ_type(lhs_exp, 1);
                const QualType t2 = get_targ_type(rhs_exp, 0);
                const QualType e2 = get_targ_type(rhs_exp, 1);
                if (t1.isNull() || e1.isNull() || t2.isNull() || e2.isNull()) return true;
                if (t1->isVoidType() != t2->isVoidType()) return true;
                if (!t1->isVoidType() &&
                    type_pair_comparison_may_have_side_effects(t1, t2, is_ordering, depth + 1)) {
                    return true;
                }
                return type_pair_comparison_may_have_side_effects(e1, e2, is_ordering, depth + 1);
            }
            if (lhs_exp && rhs_unexp) {
                return type_pair_comparison_may_have_side_effects(
                    get_targ_type(lhs_exp, 1), get_targ_type(rhs_unexp, 0), is_ordering, depth + 1);
            }
            if (rhs_exp && lhs_unexp) {
                return type_pair_comparison_may_have_side_effects(
                    get_targ_type(lhs_unexp, 0), get_targ_type(rhs_exp, 1), is_ordering, depth + 1);
            }
            if (lhs_unexp && rhs_unexp) {
                return type_pair_comparison_may_have_side_effects(
                    get_targ_type(lhs_unexp, 0), get_targ_type(rhs_unexp, 0), is_ordering,
                    depth + 1);
            }
            if (lhs_exp) {
                const QualType t1 = get_targ_type(lhs_exp, 0);
                if (t1.isNull() || t1->isVoidType()) return true;
                return type_pair_comparison_may_have_side_effects(t1, rhs, is_ordering, depth + 1);
            }
            if (rhs_exp) {
                const QualType t2 = get_targ_type(rhs_exp, 0);
                if (t2.isNull() || t2->isVoidType()) return true;
                return type_pair_comparison_may_have_side_effects(lhs, t2, is_ordering, depth + 1);
            }
            return true;
        }

        // std::reference_wrapper<T> unwraps to T.
        const auto* lhs_ref = get_std_non_user_spec(lhs, "reference_wrapper");
        const auto* rhs_ref = get_std_non_user_spec(rhs, "reference_wrapper");
        if (lhs_ref || rhs_ref) {
            const QualType next_lhs = lhs_ref ? get_targ_type(lhs_ref, 0) : lhs;
            const QualType next_rhs = rhs_ref ? get_targ_type(rhs_ref, 0) : rhs;
            return type_pair_comparison_may_have_side_effects(next_lhs, next_rhs, is_ordering,
                                                              depth + 1);
        }

        // std::pair / std::tuple pairwise element comparisons.
        llvm::SmallVector<QualType, 8> lhs_elems;
        llvm::SmallVector<QualType, 8> rhs_elems;
        if (extract_std_pair_or_tuple_elements(lhs, lhs_elems) &&
            extract_std_pair_or_tuple_elements(rhs, rhs_elems)) {
            if (lhs_elems.size() != rhs_elems.size()) return true;
            for (size_t i = 0; i < lhs_elems.size(); ++i) {
                if (type_pair_comparison_may_have_side_effects(lhs_elems[i], rhs_elems[i],
                                                               is_ordering, depth + 1)) {
                    return true;
                }
            }
            return false;
        }

        // Conservatively treat all other heterogeneous comparisons (e.g., cross-type user
        // record overloads, error_code vs error_condition/enum) as potentially side-effecting.
        return true;
    }

    static bool is_local_or_this_member_lvalue(const Expr* e, bool this_is_local) {
        while (e) {
            if (const auto* pe = dyn_cast<ParenExpr>(e)) {
                e = pe->getSubExpr();
            } else if (const auto* ce = dyn_cast<CastExpr>(e)) {
                const CastKind ck = ce->getCastKind();
                if (ck == CK_NoOp || ck == CK_DerivedToBase ||
                    ck == CK_UncheckedDerivedToBase) {
                    e = ce->getSubExpr();
                } else {
                    return false;
                }
            } else if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                const Expr* sub = mte->getSubExpr();
                return sub && sub->isPRValue();
            } else if (const auto* uo = dyn_cast<UnaryOperator>(e);
                       uo && uo->getOpcode() == UO_Deref) {
                const Expr* sub = strip_transparent(uo->getSubExpr());
                return this_is_local && isa_and_nonnull<CXXThisExpr>(sub);
            } else if (const auto* me = dyn_cast<MemberExpr>(e)) {
                const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
                if (!fd || fd->getType()->isReferenceType()) return false;
                if (me->isArrow()) {
                    const Expr* base = strip_transparent(me->getBase());
                    return this_is_local && isa_and_nonnull<CXXThisExpr>(base);
                }
                e = me->getBase();
            } else if (isa<CXXThisExpr>(e)) {
                return this_is_local;
            } else if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
                const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
                if (!vd) return false;
                return vd->hasLocalStorage() && !vd->isStaticLocal() &&
                       vd->getTLSKind() == VarDecl::TLS_None &&
                       !vd->getType()->isReferenceType();
            } else {
                return false;
            }
        }
        return false;
    }

    bool is_trusted_system_header_fn(const FunctionDecl* fn) const {
        if (!fn || fn->isInvalidDecl()) return false;
        if (fn->isImplicit()) {
            if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
                if (md->isTrivial()) return true;
                const CXXRecordDecl* parent = md->getParent();
                return parent && is_system_header_loc(parent->getLocation()) &&
                       (!parent->isInStdNamespace() || is_std_non_user_specialized(parent));
            }
            return false;
        }
        if (!is_system_header_loc(fn->getLocation())) return false;
        for (const FunctionDecl* rd : fn->redecls()) {
            if (rd && !rd->isImplicit() && !is_system_header_loc(rd->getLocation())) {
                return false;
            }
        }
        if (const FunctionTemplateDecl* ftd = fn->getPrimaryTemplate();
            ftd && !is_system_header_loc(ftd->getLocation())) {
            return false;
        }
        if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
            const CXXRecordDecl* parent = md->getParent();
            if (!parent || !is_system_header_loc(parent->getLocation())) return false;
            if (parent->isInStdNamespace() && !is_std_non_user_specialized(parent)) {
                return false;
            }
        }
        return true;
    }

    bool is_trusted_std_noreturn_helper(const FunctionDecl* fn) const {
        return fn && fn->isNoReturn() && is_trusted_system_header_fn(fn);
    }

    bool is_std_delegated_stmt_pure(
        const Stmt* s,
        llvm::SmallDenseSet<std::pair<const FunctionDecl*, unsigned>, 16>& active,
        unsigned call_depth,
        unsigned stmt_depth,
        bool this_is_local,
        bool& hit_cycle) {
        if (!s) return true;
        if (stmt_depth > 48) return false;

        if (const auto* cs = dyn_cast<CompoundStmt>(s)) {
            for (const Stmt* child : cs->body()) {
                if (!is_std_delegated_stmt_pure(child, active, call_depth, stmt_depth + 1,
                                                this_is_local, hit_cycle)) {
                    return false;
                }
            }
            return true;
        }
        if (const auto* rs = dyn_cast<ReturnStmt>(s)) {
            return is_std_delegated_stmt_pure(rs->getRetValue(), active, call_depth,
                                              stmt_depth + 1, this_is_local, hit_cycle);
        }
        if (isa<NullStmt>(s)) return true;
        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
            for (const Decl* d : ds->decls()) {
                if (isa<TypedefNameDecl, StaticAssertDecl, UsingDirectiveDecl, UsingDecl,
                        UsingShadowDecl>(d)) {
                    continue;
                }
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) return false;
                if (!vd->hasLocalStorage() || vd->isStaticLocal() ||
                    vd->getTLSKind() != VarDecl::TLS_None) {
                    return false;
                }
                if (vd->getType().isVolatileQualified()) return false;
                if (dtor_may_mutate_type(vd->getType())) return false;
                if (const Expr* init = vd->getInit()) {
                    if (!is_std_delegated_stmt_pure(init, active, call_depth, stmt_depth + 1,
                                                    this_is_local, hit_cycle)) {
                        return false;
                    }
                }
            }
            return true;
        }
        if (const auto* ifs = dyn_cast<IfStmt>(s)) {
            if (ifs->getInit() &&
                !is_std_delegated_stmt_pure(ifs->getInit(), active, call_depth, stmt_depth + 1,
                                             this_is_local, hit_cycle)) {
                return false;
            }
            if (ifs->isConstexpr()) {
                if (const auto active_case = ifs->getNondiscardedCase(context)) {
                    return is_std_delegated_stmt_pure(*active_case, active, call_depth,
                                                      stmt_depth + 1, this_is_local, hit_cycle);
                }
                return false;
            }
            if (ifs->getConditionVariableDeclStmt() &&
                !is_std_delegated_stmt_pure(ifs->getConditionVariableDeclStmt(), active,
                                             call_depth, stmt_depth + 1, this_is_local,
                                             hit_cycle)) {
                return false;
            }
            return is_std_delegated_stmt_pure(ifs->getCond(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(ifs->getThen(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(ifs->getElse(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* ws = dyn_cast<WhileStmt>(s)) {
            if (ws->getConditionVariableDeclStmt() &&
                !is_std_delegated_stmt_pure(ws->getConditionVariableDeclStmt(), active, call_depth,
                                             stmt_depth + 1, this_is_local, hit_cycle)) {
                return false;
            }
            return is_std_delegated_stmt_pure(ws->getCond(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(ws->getBody(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* dws = dyn_cast<DoStmt>(s)) {
            return is_std_delegated_stmt_pure(dws->getBody(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(dws->getCond(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* fs = dyn_cast<ForStmt>(s)) {
            if (fs->getConditionVariableDeclStmt() &&
                !is_std_delegated_stmt_pure(fs->getConditionVariableDeclStmt(), active, call_depth,
                                             stmt_depth + 1, this_is_local, hit_cycle)) {
                return false;
            }
            return is_std_delegated_stmt_pure(fs->getInit(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(fs->getCond(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(fs->getInc(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(fs->getBody(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* pe = dyn_cast<ParenExpr>(s)) {
            return is_std_delegated_stmt_pure(pe->getSubExpr(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* ewc = dyn_cast<ExprWithCleanups>(s)) {
            return is_std_delegated_stmt_pure(ewc->getSubExpr(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(s)) {
            return is_std_delegated_stmt_pure(mte->getSubExpr(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* ce = dyn_cast<ConstantExpr>(s)) {
            return is_std_delegated_stmt_pure(ce->getSubExpr(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* snt = dyn_cast<SubstNonTypeTemplateParmExpr>(s)) {
            return is_std_delegated_stmt_pure(snt->getReplacement(), active, call_depth,
                                              stmt_depth + 1, this_is_local, hit_cycle);
        }
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
            return is_std_delegated_stmt_pure(die->getExpr(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            return is_std_delegated_stmt_pure(dae->getExpr(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* rbo = dyn_cast<CXXRewrittenBinaryOperator>(s)) {
            return is_std_delegated_stmt_pure(rbo->getSemanticForm(), active, call_depth,
                                              stmt_depth + 1, this_is_local, hit_cycle);
        }
        if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(s)) {
            if (dtor_may_mutate_type(bte->getType())) return false;
            return is_std_delegated_stmt_pure(bte->getSubExpr(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* cast_e = dyn_cast<CastExpr>(s)) {
            if (cast_e->getCastKind() == CK_Dynamic) return false;
            if (cast_e->getCastKind() == CK_LValueToRValue && cast_e->getSubExpr() &&
                cast_e->getSubExpr()->getType().isVolatileQualified()) {
                return false;
            }
            return is_std_delegated_stmt_pure(cast_e->getSubExpr(), active, call_depth,
                                              stmt_depth + 1, this_is_local, hit_cycle);
        }
        if (const auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(s)) {
            return !is_evaluated_vla_sizeof(uett);
        }
        if (isa<CXXThisExpr, DeclRefExpr, IntegerLiteral, CXXBoolLiteralExpr,
                CXXNullPtrLiteralExpr, FloatingLiteral, CharacterLiteral, GNUNullExpr,
                StringLiteral, PredefinedExpr, ImplicitValueInitExpr, CXXScalarValueInitExpr,
                TypeTraitExpr, ConceptSpecializationExpr, RequiresExpr>(s)) {
            return true;
        }
        if (const auto* me = dyn_cast<MemberExpr>(s)) {
            return is_std_delegated_stmt_pure(me->getBase(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(s)) {
            return is_std_delegated_stmt_pure(ase->getBase(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(ase->getIdx(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* ile = dyn_cast<InitListExpr>(s)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) sem = ile;
            for (const Expr* init : sem->inits()) {
                if (!is_std_delegated_stmt_pure(init, active, call_depth, stmt_depth + 1,
                                                this_is_local, hit_cycle)) {
                    return false;
                }
            }
            return true;
        }
        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(s)) {
            for (const Expr* init : plie->getInitExprs()) {
                if (!is_std_delegated_stmt_pure(init, active, call_depth, stmt_depth + 1,
                                                this_is_local, hit_cycle)) {
                    return false;
                }
            }
            return true;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(s)) {
            return is_std_delegated_stmt_pure(cond->getCond(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(cond->getTrueExpr(), active, call_depth,
                                              stmt_depth + 1, this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(cond->getFalseExpr(), active, call_depth,
                                              stmt_depth + 1, this_is_local, hit_cycle);
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(s)) {
            if (uo->isIncrementDecrementOp()) {
                if (!is_local_or_this_member_lvalue(uo->getSubExpr(), this_is_local)) {
                    return false;
                }
            }
            return is_std_delegated_stmt_pure(uo->getSubExpr(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(s)) {
            if (bo->isAssignmentOp()) {
                if (!is_local_or_this_member_lvalue(bo->getLHS(), this_is_local)) {
                    return false;
                }
            }
            return is_std_delegated_stmt_pure(bo->getLHS(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle) &&
                   is_std_delegated_stmt_pure(bo->getRHS(), active, call_depth, stmt_depth + 1,
                                              this_is_local, hit_cycle);
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            for (const Expr* arg : ctor->arguments()) {
                if (!is_std_delegated_stmt_pure(arg, active, call_depth, stmt_depth + 1,
                                                this_is_local, hit_cycle)) {
                    return false;
                }
            }
            const CXXConstructorDecl* cdecl = ctor->getConstructor();
            if (!cdecl) return false;
            if (cdecl->isTrivial()) return true;
            return is_std_delegated_op_body_pure_impl(cdecl, active, call_depth + 1,
                                                      /*this_is_local=*/true, hit_cycle);
        }
        if (const auto* call = dyn_cast<CallExpr>(s)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (!callee) return false;
            for (const Expr* arg : call->arguments()) {
                if (!is_std_delegated_stmt_pure(arg, active, call_depth, stmt_depth + 1,
                                                this_is_local, hit_cycle)) {
                    return false;
                }
            }
            if (is_trusted_std_noreturn_helper(callee)) {
                return true;
            }
            if (callee->isVariadic() && callee->getBuiltinID() == 0) return false;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                const Expr* obj = mcall->getImplicitObjectArgument();
                if (!obj || !is_std_delegated_stmt_pure(obj, active, call_depth, stmt_depth + 1,
                                                        this_is_local, hit_cycle)) {
                    return false;
                }
                const CXXMethodDecl* cmd = mcall->getMethodDecl();
                if (!cmd || cmd->isVirtual()) return false;
                const bool callee_this_local =
                    is_local_or_this_member_lvalue(obj, this_is_local);
                return is_std_delegated_op_body_pure_impl(cmd, active, call_depth + 1,
                                                          callee_this_local, hit_cycle);
            }
            if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(call)) {
                if (const auto* cmd = dyn_cast<CXXMethodDecl>(callee)) {
                    if (cmd->isVirtual() || ocall->getNumArgs() < 1) return false;
                    const bool callee_this_local =
                        is_local_or_this_member_lvalue(ocall->getArg(0), this_is_local);
                    return is_std_delegated_op_body_pure_impl(cmd, active, call_depth + 1,
                                                              callee_this_local, hit_cycle);
                }
            }
            return is_std_delegated_op_body_pure_impl(callee, active, call_depth + 1,
                                                      /*this_is_local=*/false, hit_cycle);
        }
        return false;
    }

    bool is_std_delegated_op_body_pure_impl(
        const FunctionDecl* fn,
        llvm::SmallDenseSet<std::pair<const FunctionDecl*, unsigned>, 16>& active,
        unsigned call_depth,
        bool this_is_local,
        bool& hit_cycle) {
        if (!fn || fn->isInvalidDecl() || call_depth > 12) return false;

        if (const unsigned bid = fn->getBuiltinID()) {
            switch (bid) {
                case Builtin::BIaddressof:
                case Builtin::BI__addressof:
                case Builtin::BIas_const:
                case Builtin::BIforward:
                case Builtin::BIforward_like:
                case Builtin::BImove:
                case Builtin::BImove_if_noexcept:
                case Builtin::BI__builtin_addressof:
                case Builtin::BI__builtin_expect:
                case Builtin::BI__builtin_expect_with_probability:
                case Builtin::BI__builtin_is_constant_evaluated:
                case Builtin::BI__builtin_constant_p:
                case Builtin::BI__builtin_unreachable:
                case Builtin::BI__builtin_assume:
                case Builtin::BI__builtin_assume_aligned:
                case Builtin::BI__builtin_trap:
                case Builtin::BI__builtin_launder:
                    return true;
                default:
                    return false;
            }
        }

        if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
            if (md->isVirtual()) return false;
            if (md->isTrivial()) {
                if (isa<CXXConstructorDecl, CXXDestructorDecl>(md)) return true;
                return this_is_local;
            }
        }

        const FunctionDecl* canon = fn->getCanonicalDecl();
        const std::pair<const FunctionDecl*, unsigned> key{
            canon, static_cast<unsigned>(this_is_local)};
        if (const auto it = std_delegated_op_pure_cache.find(key);
            it != std_delegated_op_pure_cache.end()) {
            return it->second;
        }

        if (!is_trusted_system_header_fn(fn)) {
            std_delegated_op_pure_cache[key] = false;
            return false;
        }

        // Known out-of-line libstdc++ red-black tree iterator pointer steppers.
        if (fn->isInStdNamespace() && fn->getIdentifier()) {
            const llvm::StringRef fname = fn->getName();
            if (fname == "_Rb_tree_increment" || fname == "_Rb_tree_decrement") {
                std_delegated_op_pure_cache[key] = true;
                return true;
            }
        }

        if (is_trusted_std_noreturn_helper(fn)) {
            return true;
        }

        const FunctionDecl* def_fn = nullptr;
        if (!fn->hasBody(def_fn) || !def_fn || !def_fn->getBody()) {
            if (const auto* cdecl = dyn_cast<CXXConstructorDecl>(fn);
                cdecl && cdecl->isDefaulted()) {
                const bool pure =
                    !ctor_decl_may_have_side_effects(cdecl, cdecl->getParent(), {});
                std_delegated_op_pure_cache[key] = pure;
                return pure;
            }
            return false;
        }
        if (!is_trusted_system_header_fn(def_fn)) {
            std_delegated_op_pure_cache[key] = false;
            return false;
        }

        for (const ParmVarDecl* p : def_fn->parameters()) {
            if (p && !p->getType()->isReferenceType() && dtor_may_mutate_type(p->getType())) {
                std_delegated_op_pure_cache[key] = false;
                return false;
            }
        }

        if (!active.insert(key).second) {
            hit_cycle = true;
            return false;
        }

        bool local_hit_cycle = false;
        bool pure = true;
        if (const auto* def_cdecl = dyn_cast<CXXConstructorDecl>(def_fn)) {
            for (const CXXCtorInitializer* init : def_cdecl->inits()) {
                if (!init || !init->getInit()) continue;
                if (!is_std_delegated_stmt_pure(init->getInit(), active, call_depth, 0,
                                                this_is_local, local_hit_cycle)) {
                    pure = false;
                    break;
                }
            }
        }
        if (pure) {
            pure = is_std_delegated_stmt_pure(def_fn->getBody(), active, call_depth, 0,
                                              this_is_local, local_hit_cycle);
        }

        active.erase(key);
        if (local_hit_cycle) {
            hit_cycle = true;
        } else {
            std_delegated_op_pure_cache[key] = pure;
        }
        return pure;
    }

    bool is_std_delegated_op_body_pure(const FunctionDecl* fn) {
        if (!fn) return false;
        const std::pair<const FunctionDecl*, unsigned> key{fn->getCanonicalDecl(), 0u};
        if (const auto it = std_delegated_op_pure_cache.find(key);
            it != std_delegated_op_pure_cache.end()) {
            return it->second;
        }
        llvm::SmallDenseSet<std::pair<const FunctionDecl*, unsigned>, 16> active;
        bool hit_cycle = false;
        return is_std_delegated_op_body_pure_impl(fn, active, 0, /*this_is_local=*/false,
                                                  hit_cycle);
    }

    bool iterator_op_decl_matches_record(const NamedDecl* nd,
                                         const CXXRecordDecl* def,
                                         unsigned min_arity,
                                         unsigned max_arity) const {
        if (!nd || !def) return false;
        const NamedDecl* target = unwrap_using_shadow(nd);
        if (!target || target->isInvalidDecl()) return false;
        if (is_system_header_loc(target->getLocation())) {
            if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(target)) {
                for (const FunctionDecl* spec : ftd->specializations()) {
                    if (spec && !spec->isInvalidDecl() &&
                        spec->getTemplateSpecializationKind() == TSK_ExplicitSpecialization &&
                        !is_system_header_loc(spec->getLocation()) &&
                        iterator_op_decl_matches_record(spec, def, min_arity, max_arity)) {
                        return true;
                    }
                }
            }
            return false;
        }
        auto fn_matches = [&](const FunctionDecl* fd) -> bool {
            if (!fd || fd->isInvalidDecl() || fd->isDeleted() || isa<CXXMethodDecl>(fd)) {
                return false;
            }
            bool arity_ok = false;
            for (unsigned a = min_arity; a <= max_arity; ++a) {
                if (fn_accepts_arity(fd, a)) {
                    arity_ok = true;
                    break;
                }
            }
            if (!arity_ok || fd->getNumParams() == 0) return false;
            for (const ParmVarDecl* p : fd->parameters()) {
                if (p && record_concrete_param_can_accept(p->getType(), def)) {
                    return true;
                }
            }
            return false;
        };
        if (const auto* fd = dyn_cast<FunctionDecl>(target)) {
            return fn_matches(fd);
        }
        if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(target)) {
            for (const FunctionDecl* spec : ftd->specializations()) {
                if (fn_matches(spec)) return true;
            }
            const FunctionDecl* tfn = ftd->getTemplatedDecl();
            if (!tfn || tfn->isDeleted() || isa<CXXMethodDecl>(tfn)) return false;
            bool arity_ok = false;
            for (unsigned a = min_arity; a <= max_arity; ++a) {
                if (fn_accepts_arity(tfn, a)) {
                    arity_ok = true;
                    break;
                }
            }
            if (!arity_ok || tfn->getNumParams() == 0) return false;
            bool any_param_accepts = false;
            bool names_concrete = false;
            for (const ParmVarDecl* p : tfn->parameters()) {
                if (!p) continue;
                if (p->isParameterPack()) {
                    if (!is_template_constrained(ftd)) return true;
                    continue;
                }
                const QualType pty = p->getType();
                if (record_template_param_can_accept(pty, def)) {
                    any_param_accepts = true;
                    if (!pty.getNonReferenceType()->isDependentType()) {
                        names_concrete = true;
                    }
                }
            }
            if (!any_param_accepts) return false;
            return names_concrete || !is_template_constrained(ftd);
        }
        return false;
    }

    bool std_iterator_type_ops_may_have_side_effects(QualType qt, unsigned depth = 0) {
        if (qt.isNull() || depth > 8) return true;
        qt = qt.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        if (qt.isNull()) return true;
        if (qt->isPointerType()) return false;
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition() ? rd->getDefinition() : rd;
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return true;

        if (qual_pair_non_member_comparison_may_have_side_effects(qt, qt, /*is_ordering=*/false) ||
            qual_pair_non_member_comparison_may_have_side_effects(qt, qt, /*is_ordering=*/true)) {
            return true;
        }

        llvm::SmallVector<const CXXRecordDecl*, 8> assoc_classes;
        llvm::SmallVector<const DeclContext*, 8> assoc_nss;
        llvm::DenseSet<const Decl*> visited_entities;
        collect_record_associated_entities(def, assoc_classes, assoc_nss, visited_entities);

        struct IterOpSpec {
            OverloadedOperatorKind op;
            const char* ident;
            unsigned min_arity;
            unsigned max_arity;
        };
        static constexpr IterOpSpec kIterOps[] = {
            {OO_Star, nullptr, 1, 1},
            {OO_PlusPlus, nullptr, 1, 2},
            {OO_MinusMinus, nullptr, 1, 2},
            {OO_Plus, nullptr, 2, 2},
            {OO_Minus, nullptr, 2, 2},
            {OO_PlusEqual, nullptr, 2, 2},
            {OO_MinusEqual, nullptr, 2, 2},
            {OO_None, "iter_move", 1, 1},
            {OO_None, "iter_swap", 2, 2},
        };

        auto check_decl_for_any_op = [&](const NamedDecl* fnd) -> bool {
            if (!fnd) return false;
            const NamedDecl* target = unwrap_using_shadow(fnd);
            const FunctionDecl* fn = dyn_cast_or_null<FunctionDecl>(target);
            if (!fn) {
                if (const auto* ftd = dyn_cast_or_null<FunctionTemplateDecl>(target)) {
                    fn = ftd->getTemplatedDecl();
                }
            }
            if (!fn) return false;
            const OverloadedOperatorKind ook = fn->getOverloadedOperator();
            for (const IterOpSpec& spec : kIterOps) {
                if (spec.op != OO_None) {
                    if (ook == spec.op &&
                        iterator_op_decl_matches_record(target, def, spec.min_arity,
                                                        spec.max_arity)) {
                        return true;
                    }
                } else if (fn->getIdentifier() && fn->getName() == spec.ident) {
                    if (iterator_op_decl_matches_record(target, def, spec.min_arity,
                                                        spec.max_arity)) {
                        return true;
                    }
                }
            }
            return false;
        };

        for (const CXXRecordDecl* canon_cls : assoc_classes) {
            const CXXRecordDecl* cls_def = canon_cls->getDefinition();
            if (!cls_def || !cls_def->isCompleteDefinition() || cls_def->isInvalidDecl()) continue;
            for (const FriendDecl* fr : cls_def->friends()) {
                if (check_decl_for_any_op(fr->getFriendDecl())) return true;
            }
        }

        for (const DeclContext* ans : assoc_nss) {
            if (!ans || is_std_namespace_context(ans)) continue;
            for (const IterOpSpec& spec : kIterOps) {
                const DeclarationName dn =
                    spec.op != OO_None
                        ? context.DeclarationNames.getCXXOperatorName(spec.op)
                        : DeclarationName(&context.Idents.get(spec.ident));
                for (const NamedDecl* nd : ans->lookup(dn)) {
                    if (iterator_op_decl_matches_record(nd, def, spec.min_arity, spec.max_arity)) {
                        return true;
                    }
                }
            }
        }

        const QualType adaptor_base = get_std_iterator_adaptor_base_type(def);
        if (!adaptor_base.isNull()) {
            return std_iterator_type_ops_may_have_side_effects(adaptor_base, depth + 1);
        }
        if (def->isInStdNamespace() && def->getIdentifier() &&
            def->getName() == "basic_const_iterator" && is_std_non_user_specialized(def)) {
            if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                const TemplateArgumentList& targs = spec->getTemplateArgs();
                if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                    return std_iterator_type_ops_may_have_side_effects(targs[0].getAsType(),
                                                                       depth + 1);
                }
            }
        }
        return false;
    }

    bool is_pure_const_observer_op(const CallExpr* call, const FunctionDecl* callee) {
        const auto* ocall = dyn_cast<CXXOperatorCallExpr>(call);
        if (!ocall || !callee) return false;
        const OverloadedOperatorKind ook = ocall->getOperator();
        switch (ook) {
            case OO_EqualEqual:
            case OO_ExclaimEqual:
            case OO_Less:
            case OO_LessEqual:
            case OO_Greater:
            case OO_GreaterEqual:
            case OO_Spaceship: {
                if (const auto* md = dyn_cast<CXXMethodDecl>(callee)) {
                    if (!md->isConst()) return false;
                }
                if (!has_only_const_or_value_params(callee)) return false;

                const bool is_ordering = (ook != OO_EqualEqual && ook != OO_ExclaimEqual);
                if (callee->isDefaulted()) {
                    const CXXRecordDecl* cmp_rd = nullptr;
                    if (const auto* md = dyn_cast<CXXMethodDecl>(callee)) {
                        cmp_rd = md->getParent();
                    } else if (callee->getNumParams() >= 2) {
                        cmp_rd =
                            callee->getParamDecl(0)->getType().getNonReferenceType()->getAsCXXRecordDecl();
                    }
                    if (!cmp_rd) return false;
                    return !record_subobjects_comparison_may_have_side_effects(
                        cmp_rd->getDefinition(), is_ordering, 0);
                }

                const bool in_std_ns =
                    is_trusted_std_comparison_callee(callee, /*allow_std_detail=*/true);
                if (in_std_ns) {
                    if (ocall->getNumArgs() != 2) return false;
                    const QualType raw_t0 = unwrap_derived_to_base_type(ocall->getArg(0));
                    const QualType raw_t1 = unwrap_derived_to_base_type(ocall->getArg(1));
                    const QualType t0 =
                        !raw_t0.isNull() ? raw_t0 : ocall->getArg(0)->getType().getNonReferenceType();
                    const QualType t1 =
                        !raw_t1.isNull() ? raw_t1 : ocall->getArg(1)->getType().getNonReferenceType();
                    // Comparing std::optional with std::nullopt_t only inspects engagement.
                    if ((is_std_nullopt_tag_type(t0) && is_std_optional_or_expected_type(t1) &&
                         !is_std_expected_type(t1)) ||
                        (is_std_nullopt_tag_type(t1) && is_std_optional_or_expected_type(t0) &&
                         !is_std_expected_type(t0))) {
                        return true;
                    }
                    // Comparing std smart pointers / function wrappers against nullptr is pure
                    // when unique_ptr uses a built-in raw pointer type (not a fancy pointer).
                    auto is_std_nullable_handle = [&](QualType qt) -> bool {
                        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
                        if (!rd || !rd->isInStdNamespace() || !rd->getIdentifier()) {
                            return false;
                        }
                        if (!is_std_non_user_specialized(rd)) return false;
                        const llvm::StringRef n = rd->getName();
                        if (n == "unique_ptr") {
                            return unique_ptr_has_builtin_pointer_type(rd);
                        }
                        return n == "shared_ptr" || n == "function" ||
                               n == "move_only_function" || n == "copyable_function";
                    };
                    if ((t0->isNullPtrType() && is_std_nullable_handle(t1)) ||
                        (t1->isNullPtrType() && is_std_nullable_handle(t0))) {
                        return true;
                    }
                    // Cross-type std::error_code vs std::error_condition comparisons invoke
                    // virtual std::error_category::equivalent(...), which may mutate state.
                    if (std_comparison_may_invoke_error_category_virtual(t0, t1)) {
                        return false;
                    }
                    if (type_pair_comparison_may_have_side_effects(t0, t1, is_ordering)) {
                        return false;
                    }
                    auto is_std_iter_adaptor = [&](QualType qt) -> bool {
                        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
                        const CXXRecordDecl* def =
                            rd ? (rd->getDefinition() ? rd->getDefinition() : rd) : nullptr;
                        return def && !get_std_iterator_adaptor_base_type(def).isNull();
                    };
                    if (is_std_iter_adaptor(t0) || is_std_iter_adaptor(t1)) {
                        return is_std_delegated_op_body_pure(callee);
                    }
                    return true;
                }

                if (is_in_gnu_cxx_namespace(callee) &&
                    is_system_header_loc(callee->getLocation())) {
                    if (const FunctionTemplateDecl* ftd = callee->getPrimaryTemplate();
                        ftd && !is_system_header_loc(ftd->getLocation())) {
                        return false;
                    }
                    const FunctionDecl* def_fn = nullptr;
                    if (callee->hasBody(def_fn) && def_fn &&
                        !is_system_header_loc(def_fn->getLocation())) {
                        return false;
                    }
                    for (const Expr* arg : ocall->arguments()) {
                        if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                        if (!is_std_iterator_type(arg->getType())) return false;
                    }
                    return true;
                }

                return false;
            }
            case OO_Subscript:
            case OO_Star:
            case OO_Arrow: {
                const auto* md = dyn_cast<CXXMethodDecl>(callee);
                if (!md) return false;
                if (!md->isConst() &&
                    !(ook == OO_Subscript && is_std_array_subscript_call(ocall))) {
                    return false;
                }
                if (md->getReturnType()->isVoidType()) return false;
                if (!has_only_const_or_value_params(md)) return false;
                llvm::SmallVector<const Expr*, 4> explicit_args;
                for (unsigned i = 1; i < ocall->getNumArgs(); ++i) {
                    explicit_args.push_back(ocall->getArg(i));
                }
                if (md->isConst() && is_std_iterator_record(md->getParent())) {
                    for (const Expr* arg : explicit_args) {
                        if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                        if (type_ops_may_have_side_effects(arg->getType())) return false;
                    }
                    return is_std_delegated_op_body_pure(md);
                }
                return is_std_pure_const_observer(md->getParent(), md, explicit_args);
            }
            default:
                return false;
        }
    }

    bool is_std_pure_const_observer(const CXXRecordDecl* rd,
                                    const CXXMethodDecl* md,
                                    llvm::ArrayRef<const Expr*> args) {
        if (!rd || !md) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        if (!has_only_const_or_value_params(md)) return false;
        for (const Expr* arg : args) {
            if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
            if (type_ops_may_have_side_effects(arg->getType())) return false;
        }

        const llvm::StringRef cls = def->getName();

        if (!md->isConst()) {
            // Non-const element accessors on std::array return references without mutating
            // the array itself (any subsequent write through the reference is checked at the
            // write or escape site).
            if (cls == "array" && is_std_non_user_specialized(def)) {
                if (md->getOverloadedOperator() == OO_Subscript && md->getNumParams() == 1) {
                    return true;
                }
                if (md->getIdentifier()) {
                    const llvm::StringRef name = md->getName();
                    if ((name == "at" && md->getNumParams() == 1) ||
                        ((name == "front" || name == "back") && md->getNumParams() == 0)) {
                        return true;
                    }
                }
            }
            // Non-const iterator/data accessors on standard containers/strings never mutate
            // objects or globals by themselves (any subsequent write through the returned
            // iterator/pointer is checked at that write site).
            if ((cls == "basic_string" || cls == "vector" || cls == "array" || cls == "deque" ||
                 cls == "list" || cls == "forward_list" || cls == "span") &&
                md->getIdentifier() && md->getNumParams() == 0) {
                const llvm::StringRef name = md->getName();
                if (name == "data" || name == "begin" || name == "end" || name == "rbegin" ||
                    name == "rend") {
                    if (cls == "array" || cls == "span") {
                        return is_std_non_user_specialized(def);
                    }
                    return has_std_container_builtin_pointer_type(def, cls);
                }
            }
            return false;
        }

        if (cls == "reference_wrapper") {
            if (!is_std_non_user_specialized(def)) return false;
            if (isa<CXXConversionDecl>(md) && md->getNumParams() == 0) return true;
            return md->getIdentifier() && md->getName() == "get" && md->getNumParams() == 0;
        }

        if (cls == "function" || cls == "move_only_function" || cls == "copyable_function") {
            if (!is_std_non_user_specialized(def)) return false;
            if (isa<CXXConversionDecl>(md) && md->getReturnType()->isBooleanType() &&
                md->getNumParams() == 0) {
                return true;
            }
            return md->getIdentifier() && md->getName() == "target_type" &&
                   md->getNumParams() == 0;
        }

        if (cls == "unique_ptr" || cls == "shared_ptr" || cls == "weak_ptr") {
            if (!is_std_non_user_specialized(def)) return false;
            if (cls == "unique_ptr" && !unique_ptr_has_builtin_pointer_type(def)) {
                return false;
            }
            if (isa<CXXConversionDecl>(md) && md->getReturnType()->isBooleanType() &&
                md->getNumParams() == 0) {
                return true;
            }
            const OverloadedOperatorKind ook = md->getOverloadedOperator();
            if (ook == OO_Star || ook == OO_Arrow || ook == OO_Subscript) return true;
            if (!md->getIdentifier()) return false;
            const llvm::StringRef name = md->getName();
            return name == "get" || name == "use_count" || name == "expired" || name == "unique";
        }

        if (cls == "basic_string" || cls == "basic_string_view") {
            if (!is_std_non_user_specialized(def)) return false;
            if (cls == "basic_string" && !has_std_container_builtin_pointer_type(def, cls)) {
                return false;
            }
            if (cls == "basic_string" && isa<CXXConversionDecl>(md) && md->getNumParams() == 0) {
                if (const CXXRecordDecl* ret_rd =
                        md->getReturnType().getNonReferenceType()->getAsCXXRecordDecl();
                    ret_rd && ret_rd->isInStdNamespace() && ret_rd->getIdentifier() &&
                    ret_rd->getName() == "basic_string_view") {
                    return true;
                }
            }
            if (md->getOverloadedOperator() == OO_Subscript) return true;
            if (!md->getIdentifier()) return false;
            const llvm::StringRef name = md->getName();
            if (name == "substr") {
                return cls == "basic_string_view" ||
                       (!tu_has_replacement_global_new &&
                        has_std_string_default_traits_and_allocator(def));
            }
            if (name == "max_size" && md->getNumParams() == 0) {
                return cls == "basic_string_view" ||
                       has_std_container_default_allocator(def, cls);
            }
            if (name == "get_allocator" && md->getNumParams() == 0) {
                return cls != "basic_string_view" &&
                       has_std_container_default_allocator(def, cls);
            }
            if (name == "size" || name == "length" || name == "empty" || name == "capacity" ||
                name == "data" || name == "c_str" || name == "front" || name == "back" ||
                name == "at" || name == "begin" || name == "end" || name == "cbegin" ||
                name == "cend" || name == "rbegin" || name == "rend" || name == "crbegin" ||
                name == "crend") {
                return true;
            }
            if (name == "find" || name == "rfind" || name == "find_first_of" ||
                name == "find_last_of" || name == "find_first_not_of" ||
                name == "find_last_not_of" || name == "contains" || name == "starts_with" ||
                name == "ends_with" || name == "compare") {
                return has_std_string_default_traits(def);
            }
            return false;
        }

        if (cls == "vector" || cls == "array" || cls == "deque" || cls == "list" ||
            cls == "forward_list" || cls == "span") {
            if (!is_std_non_user_specialized(def)) return false;
            const bool has_allocator = (cls != "array" && cls != "span");
            if (has_allocator && !has_std_container_builtin_pointer_type(def, cls)) {
                return false;
            }
            if (md->getOverloadedOperator() == OO_Subscript) {
                if (has_allocator) return is_std_delegated_op_body_pure(md);
                return true;
            }
            if (!md->getIdentifier()) return false;
            const llvm::StringRef name = md->getName();
            if (name == "max_size" && md->getNumParams() == 0) {
                return !has_allocator || has_std_container_default_allocator(def, cls);
            }
            if (name == "get_allocator" && md->getNumParams() == 0) {
                return has_allocator && has_std_container_default_allocator(def, cls);
            }
            if (has_allocator && (name == "front" || name == "back" || name == "at")) {
                return is_std_delegated_op_body_pure(md);
            }
            return name == "size" || name == "empty" || name == "capacity" ||
                   name == "data" || name == "front" || name == "back" || name == "at" ||
                   name == "begin" || name == "end" || name == "cbegin" || name == "cend" ||
                   name == "rbegin" || name == "rend" || name == "crbegin" || name == "crend" ||
                   name == "subspan" || name == "first" || name == "last" || name == "size_bytes";
        }

        if (cls == "set" || cls == "multiset" || cls == "map" || cls == "multimap" ||
            cls == "unordered_set" || cls == "unordered_multiset" || cls == "unordered_map" ||
            cls == "unordered_multimap") {
            if (!md->getIdentifier()) return false;
            if (!has_std_container_builtin_pointer_type(def, cls)) return false;
            const bool is_ordered =
                (cls == "set" || cls == "multiset" || cls == "map" || cls == "multimap");
            const bool is_unordered = !is_ordered;
            const llvm::StringRef name = md->getName();
            if ((name == "max_size" || name == "get_allocator" ||
                 (is_unordered && name == "max_bucket_count")) &&
                md->getNumParams() == 0) {
                return has_std_container_default_allocator(def, cls);
            }
            if (md->getNumParams() == 0 &&
                (name == "size" || name == "empty" || name == "begin" || name == "end" ||
                 name == "cbegin" || name == "cend" ||
                 (is_ordered && (name == "rbegin" || name == "rend" || name == "crbegin" ||
                                 name == "crend")) ||
                 (is_unordered && (name == "bucket_count" || name == "load_factor" ||
                                   name == "max_load_factor")))) {
                return true;
            }
            if (is_unordered && md->getNumParams() > 0 &&
                (name == "begin" || name == "end" || name == "cbegin" || name == "cend")) {
                const unsigned hash_idx =
                    (cls == "unordered_map" || cls == "unordered_multimap") ? 2 : 1;
                const auto hash_ty = get_std_assoc_functor_type(def, hash_idx);
                return hash_ty && !type_ops_may_have_side_effects(*hash_ty);
            }
            if (is_unordered && md->getNumParams() == 0 && name == "hash_function") {
                const unsigned hash_idx =
                    (cls == "unordered_map" || cls == "unordered_multimap") ? 2 : 1;
                const auto hash_ty = get_std_assoc_functor_type(def, hash_idx);
                return hash_ty && !type_ops_may_have_side_effects(*hash_ty);
            }
            if (is_unordered && md->getNumParams() == 0 && name == "key_eq") {
                const unsigned eq_idx =
                    (cls == "unordered_map" || cls == "unordered_multimap") ? 3 : 2;
                const auto eq_ty = get_std_assoc_functor_type(def, eq_idx);
                return eq_ty && !type_ops_may_have_side_effects(*eq_ty);
            }
            if (is_ordered && md->getNumParams() == 0 &&
                (name == "key_comp" || name == "value_comp")) {
                const unsigned cmp_idx = (cls == "map" || cls == "multimap") ? 2 : 1;
                const auto cmp_ty = get_std_assoc_functor_type(def, cmp_idx);
                return cmp_ty && !type_ops_may_have_side_effects(*cmp_ty);
            }
            if (is_unordered && name == "bucket_size") {
                return has_std_unordered_assoc_pure_hash(def, cls, {});
            }
            if (is_unordered && name == "bucket") {
                return has_std_unordered_assoc_pure_hash(def, cls, args);
            }
            if (is_ordered &&
                (name == "find" || name == "contains" || name == "count" ||
                 name == "equal_range" || name == "lower_bound" || name == "upper_bound" ||
                 (cls == "map" && name == "at"))) {
                return has_std_ordered_assoc_pure_comparator(def, cls, args);
            }
            if (is_unordered &&
                (name == "find" || name == "contains" || name == "count" ||
                 name == "equal_range" || (cls == "unordered_map" && name == "at"))) {
                return has_std_unordered_assoc_pure_ops(def, cls, args);
            }
            return false;
        }

        if (cls == "stack" || cls == "queue" || cls == "priority_queue") {
            if (!md->getIdentifier()) return false;
            if (!has_std_adaptor_pure_container(def)) return false;
            const llvm::StringRef name = md->getName();
            if (((cls == "stack" || cls == "priority_queue") && name == "top") ||
                (cls == "queue" && (name == "front" || name == "back"))) {
                return is_std_delegated_op_body_pure(md);
            }
            return name == "size" || name == "empty";
        }

        if (cls == "bitset") {
            if (!is_std_non_user_specialized(def)) return false;
            if (md->getOverloadedOperator() == OO_Subscript) return true;
            if (!md->getIdentifier()) return false;
            const llvm::StringRef name = md->getName();
            return name == "size" || name == "count" || name == "all" || name == "any" ||
                   name == "none" || name == "test";
        }

        if (cls == "error_code" || cls == "error_condition") {
            if (isa<CXXConversionDecl>(md) && md->getReturnType()->isBooleanType() &&
                md->getNumParams() == 0) {
                return true;
            }
            if (!md->getIdentifier()) return false;
            const llvm::StringRef name = md->getName();
            return (name == "value" || name == "category") && md->getNumParams() == 0;
        }

        return false;
    }

    bool is_std_benign_scalar_container_mutator(const CXXRecordDecl* rd,
                                                const CXXMethodDecl* md,
                                                llvm::ArrayRef<const Expr*> args) const {
        if (!rd || !md || !md->getIdentifier()) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def) def = rd;
        if (!def->isInStdNamespace() || !def->getIdentifier()) return false;
        if (!is_std_non_user_specialized(def)) return false;
        const llvm::StringRef cls = def->getName();
        if (cls != "vector" && cls != "deque" && cls != "list" && cls != "forward_list" &&
            cls != "basic_string") {
            return false;
        }
        if (cls == "basic_string") {
            if (!has_std_string_default_traits_and_allocator(def)) return false;
        } else {
            if (!has_std_container_default_allocator(def, cls)) return false;
        }
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
        if (!spec) return false;
        const TemplateArgumentList& targs = spec->getTemplateArgs();
        if (targs.size() < 1 || targs[0].getKind() != TemplateArgument::Type) return false;
        const QualType elem_ty = targs[0].getAsType().getNonReferenceType().getCanonicalType();
        if (!is_trivial_non_ptr_scalar(elem_ty) || elem_ty->isBooleanType()) return false;

        const llvm::StringRef name = md->getName();
        if (name != "push_back" && name != "emplace_back" && name != "pop_back" &&
            name != "clear" && name != "reserve" && name != "shrink_to_fit" && name != "resize") {
            return false;
        }
        const bool may_allocate = (name == "push_back" || name == "emplace_back" ||
                                   name == "reserve" || name == "shrink_to_fit" ||
                                   name == "resize");
        const bool may_deallocate =
            (name == "reserve" || name == "shrink_to_fit" || name == "resize") ||
            ((name == "push_back" || name == "emplace_back") &&
             (cls == "vector" || cls == "deque" || cls == "basic_string")) ||
            ((name == "pop_back" || name == "clear") &&
             (cls == "deque" || cls == "list" || cls == "forward_list"));
        if ((may_allocate && tu_has_replacement_global_new) ||
            (may_deallocate && tu_has_replacement_global_delete)) {
            return false;
        }
        for (const Expr* arg : args) {
            if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
            if (!is_trivial_non_ptr_scalar(arg->getType())) return false;
        }
        return true;
    }

    static QualType get_optional_value_type(QualType opt_ty) {
        if (opt_ty.isNull()) return QualType();
        opt_ty = opt_ty.getNonReferenceType();
        const CXXRecordDecl* rd = opt_ty->getAsCXXRecordDecl();
        if (!rd) return QualType();
        if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
            const TemplateArgumentList& targs = spec->getTemplateArgs();
            if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                return targs[0].getAsType();
            }
        }
        return QualType();
    }

    static QualType get_optional_error_type(QualType opt_ty) {
        if (opt_ty.isNull()) return QualType();
        opt_ty = opt_ty.getNonReferenceType();
        const CXXRecordDecl* rd = opt_ty->getAsCXXRecordDecl();
        if (!rd) return QualType();
        if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd)) {
            const TemplateArgumentList& targs = spec->getTemplateArgs();
            if (targs.size() >= 2 && targs[1].getKind() == TemplateArgument::Type) {
                return targs[1].getAsType();
            }
        }
        return QualType();
    }

    bool optional_payload_ops_may_have_side_effects(QualType opt_ty, unsigned depth = 0) {
        if (opt_ty.isNull() || depth > 8) return true;
        opt_ty = opt_ty.getNonReferenceType();
        const CXXRecordDecl* rd = opt_ty->getAsCXXRecordDecl();
        if (!rd) return false;
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd);
        if (!spec) {
            return type_ops_may_have_side_effects(opt_ty, depth + 1);
        }
        for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
            if (targ.getKind() == TemplateArgument::Type) {
                if (type_ops_may_have_side_effects(targ.getAsType(), depth + 1)) {
                    return true;
                }
            } else if (targ.getKind() == TemplateArgument::Pack) {
                for (const TemplateArgument& pt : targ.pack_elements()) {
                    if (pt.getKind() == TemplateArgument::Type &&
                        type_ops_may_have_side_effects(pt.getAsType(), depth + 1)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    static bool is_std_namespace_context(const DeclContext* dc) {
        while (dc) {
            if (dc->isStdNamespace()) return true;
            if (const auto* nsd = dyn_cast<NamespaceDecl>(dc); nsd && nsd->isInline()) {
                dc = nsd->getParent() ? nsd->getParent()->getEnclosingNamespaceContext() : nullptr;
            } else {
                break;
            }
        }
        return false;
    }

    bool swap_decl_matches_record(const NamedDecl* nd, const CXXRecordDecl* def) const {
        if (!nd || !def) return false;
        const NamedDecl* target = unwrap_using_shadow(nd);
        if (!target) return false;

        auto fn_swaps_record = [&](const FunctionDecl* fd) -> bool {
            if (!fd || fd->isInvalidDecl() || fd->isDeleted() || isa<CXXMethodDecl>(fd)) {
                return false;
            }
            if (!fn_accepts_arity(fd, 2) || fd->getNumParams() < 2) return false;
            const QualType p0 = fd->getParamDecl(0)->getType();
            const QualType p1 = fd->getParamDecl(1)->getType();
            return record_concrete_param_can_accept(p0, def) &&
                   record_concrete_param_can_accept(p1, def);
        };

        auto ftd_swaps_record = [&](const FunctionTemplateDecl* ftd) -> bool {
            if (!ftd || ftd->isInvalidDecl()) return false;
            for (const FunctionDecl* spec : ftd->specializations()) {
                if (fn_swaps_record(spec)) return true;
            }
            const FunctionDecl* tfn = ftd->getTemplatedDecl();
            if (!tfn || tfn->isDeleted() || isa<CXXMethodDecl>(tfn) || !fn_accepts_arity(tfn, 2)) {
                return false;
            }
            if (tfn->getNumParams() == 0) return false;
            if (tfn->getNumParams() == 1) {
                return tfn->getParamDecl(0)->isParameterPack() && !is_template_constrained(ftd);
            }
            const QualType p0 = tfn->getParamDecl(0)->getType();
            const QualType p1 = tfn->getParamDecl(1)->getType();
            if (!record_template_param_can_accept(p0, def) ||
                !record_template_param_can_accept(p1, def)) {
                return false;
            }
            const QualType p0_nr = p0.getNonReferenceType();
            const QualType p1_nr = p1.getNonReferenceType();
            if (!p0_nr->isDependentType() || !p1_nr->isDependentType()) {
                return true;
            }
            return !is_template_constrained(ftd);
        };

        if (is_system_header_loc(target->getLocation())) {
            if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(target)) {
                for (const FunctionDecl* spec : ftd->specializations()) {
                    if (spec && !spec->isInvalidDecl() &&
                        spec->getTemplateSpecializationKind() == TSK_ExplicitSpecialization &&
                        !is_system_header_loc(spec->getLocation()) &&
                        fn_swaps_record(spec)) {
                        return true;
                    }
                }
            }
            return false;
        }

        if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(target)) {
            return ftd_swaps_record(ftd);
        }
        if (const auto* fd = dyn_cast<FunctionDecl>(target)) {
            return fn_swaps_record(fd);
        }
        return false;
    }

    bool swap_decl_matches_enum(const NamedDecl* nd, const EnumDecl* ed) const {
        if (!nd || !ed) return false;
        const EnumDecl* canon_ed = ed->getCanonicalDecl();
        const NamedDecl* target = unwrap_using_shadow(nd);
        if (!target) return false;

        auto fn_swaps_enum = [&](const FunctionDecl* fd) -> bool {
            if (!fd || fd->isInvalidDecl() || fd->isDeleted() || isa<CXXMethodDecl>(fd)) {
                return false;
            }
            if (!fn_accepts_arity(fd, 2) || fd->getNumParams() < 2) return false;
            const QualType p0 = fd->getParamDecl(0)->getType().getNonReferenceType();
            const EnumDecl* p0_ed = p0->getAsEnumDecl();
            if (!p0_ed || p0_ed->getCanonicalDecl() != canon_ed) return false;
            const QualType p1_full = fd->getParamDecl(1)->getType();
            const QualType p1 = p1_full.getNonReferenceType();
            const EnumDecl* p1_ed = p1->getAsEnumDecl();
            if (p1_ed && p1_ed->getCanonicalDecl() == canon_ed) return true;
            return !ed->isScoped() &&
                   !(p1_full->isLValueReferenceType() && !p1.isConstQualified()) &&
                   p1->isArithmeticType() && !p1->isEnumeralType();
        };

        auto ftd_swaps_enum = [&](const FunctionTemplateDecl* ftd) -> bool {
            if (!ftd || ftd->isInvalidDecl()) return false;
            for (const FunctionDecl* spec : ftd->specializations()) {
                if (fn_swaps_enum(spec)) return true;
            }
            const FunctionDecl* tfn = ftd->getTemplatedDecl();
            if (!tfn || tfn->isDeleted() || isa<CXXMethodDecl>(tfn) || !fn_accepts_arity(tfn, 2)) {
                return false;
            }
            if (tfn->getNumParams() == 0) return false;
            if (tfn->getNumParams() == 1) {
                return tfn->getParamDecl(0)->isParameterPack() && !is_template_constrained(ftd);
            }
            const QualType p0 = tfn->getParamDecl(0)->getType().getNonReferenceType();
            const QualType p1 = tfn->getParamDecl(1)->getType().getNonReferenceType();
            auto param_ok = [&](QualType qt) -> bool {
                if (!qt->isDependentType()) {
                    const EnumDecl* ped = qt->getAsEnumDecl();
                    return ped && ped->getCanonicalDecl() == canon_ed;
                }
                const Type* t = qt.getCanonicalType().getTypePtr();
                return !isa<PointerType, MemberPointerType, ArrayType, FunctionType, RecordType,
                            TemplateSpecializationType, InjectedClassNameType>(t);
            };
            if (!param_ok(p0) || !param_ok(p1)) return false;
            if ((!p0->isDependentType() && p0->isEnumeralType()) ||
                (!p1->isDependentType() && p1->isEnumeralType())) {
                return true;
            }
            return !is_template_constrained(ftd);
        };

        if (is_system_header_loc(target->getLocation())) {
            if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(target)) {
                for (const FunctionDecl* spec : ftd->specializations()) {
                    if (spec && !spec->isInvalidDecl() &&
                        spec->getTemplateSpecializationKind() == TSK_ExplicitSpecialization &&
                        !is_system_header_loc(spec->getLocation()) &&
                        fn_swaps_enum(spec)) {
                        return true;
                    }
                }
            }
            return false;
        }
        if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(target)) {
            return ftd_swaps_enum(ftd);
        }
        if (const auto* fd = dyn_cast<FunctionDecl>(target)) {
            return fn_swaps_enum(fd);
        }
        return false;
    }

    void scan_tu_std_custom_swaps() {
        if (scanned_tu_std_custom_swaps) return;
        scanned_tu_std_custom_swaps = true;
        const TranslationUnitDecl* tu = context.getTranslationUnitDecl();
        if (!tu) return;

        const IdentifierInfo& std_id = context.Idents.get("std");
        const IdentifierInfo& swap_id = context.Idents.get("swap");
        const DeclarationName std_name(&std_id);
        const DeclarationName swap_name(&swap_id);

        llvm::DenseSet<const Decl*> seen_decls;
        llvm::DenseSet<const DeclContext*> visited_ns;

        auto has_non_system_redecl = [&](const FunctionDecl* fd) -> bool {
            if (!fd) return false;
            if (!is_system_header_loc(fd->getLocation())) return true;
            for (const FunctionDecl* rd : fd->redecls()) {
                if (rd && !is_system_header_loc(rd->getLocation())) return true;
            }
            return false;
        };

        auto record_swap_candidate = [&](const NamedDecl* nd) {
            const NamedDecl* target = unwrap_using_shadow(nd);
            if (!target || target->isInvalidDecl()) return;
            if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(target)) {
                const FunctionTemplateDecl* canon_ftd = ftd->getCanonicalDecl();
                if (!seen_decls.insert(canon_ftd).second) return;
                bool ftd_is_user = !is_system_header_loc(canon_ftd->getLocation());
                if (!ftd_is_user) {
                    for (const RedeclarableTemplateDecl* rftd : canon_ftd->redecls()) {
                        if (rftd && !is_system_header_loc(rftd->getLocation())) {
                            ftd_is_user = true;
                            break;
                        }
                    }
                }
                if (ftd_is_user) {
                    tu_std_custom_swaps.push_back({nullptr, canon_ftd, false});
                }
                for (const FunctionDecl* spec : canon_ftd->specializations()) {
                    if (!spec || spec->isInvalidDecl() || spec->isDeleted() ||
                        isa<CXXMethodDecl>(spec)) {
                        continue;
                    }
                    if (const FunctionDecl* def_spec = spec->getDefinition();
                        def_spec && def_spec->isDeleted()) {
                        continue;
                    }
                    if (spec->getTemplateSpecializationKind() != TSK_ExplicitSpecialization) {
                        continue;
                    }
                    const FunctionDecl* canon_spec = spec->getCanonicalDecl();
                    if (!seen_decls.insert(canon_spec).second) continue;
                    if (has_non_system_redecl(canon_spec)) {
                        tu_std_custom_swaps.push_back({canon_spec, nullptr, true});
                    }
                }
                return;
            }
            if (const auto* fd = dyn_cast<FunctionDecl>(target)) {
                if (fd->isDeleted() || isa<CXXMethodDecl>(fd)) return;
                if (const FunctionDecl* def_fd = fd->getDefinition();
                    def_fd && def_fd->isDeleted()) {
                    return;
                }
                const FunctionDecl* canon_fd = fd->getCanonicalDecl();
                if (!seen_decls.insert(canon_fd).second) return;
                if (has_non_system_redecl(canon_fd)) {
                    const bool is_spec =
                        canon_fd->getTemplateSpecializationKind() == TSK_ExplicitSpecialization;
                    tu_std_custom_swaps.push_back({canon_fd, nullptr, is_spec});
                }
            }
        };

        auto scan_std_ns = [&](const NamespaceDecl* ns, auto&& self) -> void {
            if (!ns) return;
            const DeclContext* prim = ns->getPrimaryContext();
            if (!visited_ns.insert(prim).second) return;
            for (const NamedDecl* nd : prim->lookup(swap_name)) {
                record_swap_candidate(nd);
            }
            for (const NamespaceDecl* redecl : ns->redecls()) {
                if (!redecl || is_system_header_loc(redecl->getLocation())) continue;
                for (const Decl* d : redecl->decls()) {
                    if (const auto* child_ns = dyn_cast<NamespaceDecl>(d)) {
                        if (child_ns->isInline()) {
                            self(child_ns, self);
                        }
                    } else if (const auto* fd = dyn_cast<FunctionDecl>(d)) {
                        if (fd->getIdentifier() && fd->getName() == "swap") {
                            record_swap_candidate(fd);
                        }
                    } else if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(d)) {
                        if (ftd->getIdentifier() && ftd->getName() == "swap") {
                            record_swap_candidate(ftd);
                        }
                    }
                }
            }
        };

        for (const NamedDecl* nd : tu->lookup(std_name)) {
            if (const auto* std_ns = dyn_cast<NamespaceDecl>(unwrap_using_shadow(nd))) {
                scan_std_ns(std_ns, scan_std_ns);
            }
        }
    }

    bool std_namespace_has_custom_swap_for(QualType ty) {
        if (ty.isNull()) return false;
        scan_tu_std_custom_swaps();
        if (tu_std_custom_swaps.empty()) return false;

        auto normalize_ty = [&](QualType q) -> QualType {
            QualType nq = q.getNonReferenceType().getCanonicalType().getUnqualifiedType();
            if (!nq.isNull() && context.getAsArrayType(nq)) {
                Qualifiers quals;
                nq = context.getUnqualifiedArrayType(nq, quals).getCanonicalType();
            }
            return nq;
        };

        const QualType norm = normalize_ty(ty);
        if (norm.isNull()) return false;

        const CXXRecordDecl* rd = norm->getAsCXXRecordDecl();
        const CXXRecordDecl* def = rd ? (rd->getDefinition() ? rd->getDefinition() : rd) : nullptr;
        const EnumDecl* ed = norm->getAsEnumDecl();

        for (const StdCustomSwapDecl& entry : tu_std_custom_swaps) {
            if (entry.fn) {
                if (!fn_accepts_arity(entry.fn, 2) || entry.fn->getNumParams() < 2) continue;
                const QualType p0 = normalize_ty(entry.fn->getParamDecl(0)->getType());
                const QualType p1 = normalize_ty(entry.fn->getParamDecl(1)->getType());
                if (p0 == norm && p1 == norm) return true;
                if (!entry.is_explicit_spec) {
                    if (def && swap_decl_matches_record(entry.fn, def)) return true;
                    if (ed && swap_decl_matches_enum(entry.fn, ed)) return true;
                }
            } else if (entry.ftd) {
                if (def && swap_decl_matches_record(entry.ftd, def)) return true;
                if (ed && swap_decl_matches_enum(entry.ftd, ed)) return true;
                if (!def && !ed) {
                    for (const FunctionDecl* spec : entry.ftd->specializations()) {
                        if (!spec || spec->isInvalidDecl() || spec->isDeleted() ||
                            isa<CXXMethodDecl>(spec) || !fn_accepts_arity(spec, 2) ||
                            spec->getNumParams() < 2) {
                            continue;
                        }
                        if (normalize_ty(spec->getParamDecl(0)->getType()) == norm &&
                            normalize_ty(spec->getParamDecl(1)->getType()) == norm) {
                            return true;
                        }
                    }
                    const FunctionDecl* tfn = entry.ftd->getTemplatedDecl();
                    if (tfn && !tfn->isDeleted() && !isa<CXXMethodDecl>(tfn) &&
                        fn_accepts_arity(tfn, 2)) {
                        if (tfn->getNumParams() == 1 && tfn->getParamDecl(0)->isParameterPack() &&
                            !is_template_constrained(entry.ftd)) {
                            return true;
                        }
                        if (tfn->getNumParams() >= 2) {
                            const QualType tp0 = tfn->getParamDecl(0)->getType();
                            const QualType tp1 = tfn->getParamDecl(1)->getType();
                            if (qual_template_param_can_accept(tp0, norm) &&
                                qual_template_param_can_accept(tp1, norm)) {
                                if (!tp0.getNonReferenceType()->isDependentType() ||
                                    !tp1.getNonReferenceType()->isDependentType() ||
                                    !is_template_constrained(entry.ftd)) {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        return false;
    }

    bool record_has_custom_swap(const CXXRecordDecl* def) {
        if (!def || !def->isCompleteDefinition()) return true;
        if (std_namespace_has_custom_swap_for(context.getCanonicalTagType(def))) {
            return true;
        }
        llvm::SmallVector<const CXXRecordDecl*, 8> assoc_classes;
        llvm::SmallVector<const DeclContext*, 8> assoc_nss;
        llvm::DenseSet<const Decl*> visited_entities;
        collect_record_associated_entities(def, assoc_classes, assoc_nss, visited_entities);

        for (const CXXRecordDecl* canon_cls : assoc_classes) {
            const CXXRecordDecl* cls_def = canon_cls->getDefinition();
            if (!cls_def || !cls_def->isCompleteDefinition() || cls_def->isInvalidDecl()) continue;
            for (const FriendDecl* fr : cls_def->friends()) {
                const NamedDecl* fnd = fr->getFriendDecl();
                if (!fnd || !fnd->getIdentifier() || fnd->getName() != "swap") continue;
                if (swap_decl_matches_record(fnd, def)) {
                    return true;
                }
            }
        }

        const IdentifierInfo& swap_id = context.Idents.get("swap");
        const DeclarationName swap_name(&swap_id);
        for (const DeclContext* ans : assoc_nss) {
            if (!ans || is_std_namespace_context(ans)) continue;
            for (const NamedDecl* nd : ans->lookup(swap_name)) {
                if (swap_decl_matches_record(nd, def)) {
                    return true;
                }
            }
        }
        return false;
    }

    bool enum_has_custom_swap(const EnumDecl* ed) {
        if (!ed) return false;
        if (std_namespace_has_custom_swap_for(context.getCanonicalTagType(ed))) {
            return true;
        }

        for (const DeclContext* dc = ed->getDeclContext(); dc; dc = dc->getParent()) {
            const auto* rd = dyn_cast<CXXRecordDecl>(dc);
            if (!rd) break;
            const CXXRecordDecl* def = rd->getDefinition();
            if (!def) continue;
            for (const FriendDecl* fr : def->friends()) {
                const NamedDecl* fnd = fr->getFriendDecl();
                if (!fnd || !fnd->getIdentifier() || fnd->getName() != "swap") continue;
                if (swap_decl_matches_enum(fnd, ed)) return true;
            }
        }

        const IdentifierInfo& swap_id = context.Idents.get("swap");
        const DeclarationName swap_name(&swap_id);
        for (const DeclContext* cur = ed->getEnclosingNamespaceContext(); cur;) {
            if (is_std_namespace_context(cur)) break;
            for (const NamedDecl* nd : cur->lookup(swap_name)) {
                if (swap_decl_matches_enum(nd, ed)) return true;
            }
            if (const auto* nsd = dyn_cast<NamespaceDecl>(cur); nsd && nsd->isInline()) {
                cur = nsd->getParent() ? nsd->getParent()->getEnclosingNamespaceContext() : nullptr;
            } else {
                break;
            }
        }
        return false;
    }

    bool type_swap_may_have_side_effects(QualType qt, unsigned depth = 0) {
        if (qt.isNull() || depth > 8) return true;
        QualType cur = qt.getNonReferenceType();
        if (cur.isNull()) return false;
        while (!cur.isNull()) {
            if (std_namespace_has_custom_swap_for(cur)) return true;
            if (const auto* at = context.getAsArrayType(cur)) {
                cur = at->getElementType();
            } else {
                break;
            }
        }
        qt = context.getBaseElementType(qt.getNonReferenceType());
        if (qt.isNull()) return false;
        if (qt->isEnumeralType()) {
            return enum_has_custom_swap(qt->getAsEnumDecl());
        }
        if ((qt->isArithmeticType() && !qt->isEnumeralType()) || qt->isNullPtrType() ||
            qt->isPointerType() || qt->isMemberPointerType()) {
            return false;
        }
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return true;

        // Check user ADL/friend/explicit-specialization swaps before granting any
        // purity exemption for standard iterators, smart pointers, wrappers, or containers.
        if (record_has_custom_swap(def)) return true;

        if (is_std_iterator_record(def, depth + 1)) {
            if (dtor_may_mutate_record(def)) return true;
            const QualType base_it = get_std_iterator_adaptor_base_type(def);
            if (!base_it.isNull()) {
                return type_swap_may_have_side_effects(base_it, depth + 1);
            }
            return false;
        }
        if (is_std_cmp_cat_tag(def)) return false;

        if (def->isInStdNamespace() && def->getIdentifier()) {
            const llvm::StringRef name = def->getName();
            if (name == "unique_ptr") {
                if (is_std_non_user_specialized(def) &&
                    unique_ptr_has_builtin_pointer_type(def)) {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                        const TemplateArgumentList& targs = spec->getTemplateArgs();
                        if (targs.size() >= 2 && targs[1].getKind() == TemplateArgument::Type &&
                            !targs[1].getAsType()->isReferenceType() &&
                            is_std_default_delete_type(targs[1].getAsType()) &&
                            !type_swap_may_have_side_effects(targs[1].getAsType(), depth + 1)) {
                            return false;
                        }
                    }
                }
                return true;
            }
            if (name == "shared_ptr" || name == "weak_ptr") {
                return !is_std_non_user_specialized(def);
            }
            if (name == "optional" || name == "expected" || name == "unexpected" ||
                name == "variant" || name == "tuple" || name == "pair" || name == "array") {
                if (is_std_non_user_specialized(def)) {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                        for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                            if (targ.getKind() == TemplateArgument::Type) {
                                if (type_swap_may_have_side_effects(targ.getAsType(), depth + 1)) {
                                    return true;
                                }
                            } else if (targ.getKind() == TemplateArgument::Pack) {
                                for (const TemplateArgument& pt : targ.pack_elements()) {
                                    if (pt.getKind() == TemplateArgument::Type &&
                                        type_swap_may_have_side_effects(pt.getAsType(),
                                                                        depth + 1)) {
                                        return true;
                                    }
                                }
                            }
                        }
                        return false;
                    }
                }
                return true;
            }
            if (type_ops_may_have_side_effects(qt, depth)) return true;
            if (name == "span" || name == "reference_wrapper" || name == "bitset" ||
                name == "error_code" || name == "error_condition" || name == "monostate" ||
                name == "in_place_t" || name == "in_place_type_t" || name == "in_place_index_t" ||
                name == "nullopt_t" || name == "unexpect_t" || name == "initializer_list" ||
                name == "default_delete" || name == "allocator" || name == "strong_ordering" ||
                name == "weak_ordering" || name == "partial_ordering" ||
                name == "less" || name == "greater" || name == "equal_to" || name == "hash" ||
                name == "basic_string_view" || name == "basic_string" || name == "vector" ||
                name == "deque" || name == "list" || name == "forward_list") {
                if (is_std_non_user_specialized(def)) return false;
            }
            if (name == "set" || name == "multiset" || name == "map" || name == "multimap" ||
                name == "unordered_set" || name == "unordered_multiset" ||
                name == "unordered_map" || name == "unordered_multimap") {
                if (is_std_non_user_specialized(def)) {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                        const TemplateArgumentList& targs = spec->getTemplateArgs();
                        for (unsigned i = 0; i + 1 < targs.size(); ++i) {
                            if (targs[i].getKind() == TemplateArgument::Type &&
                                type_swap_may_have_side_effects(targs[i].getAsType(), depth + 1)) {
                                return true;
                            }
                        }
                        return false;
                    }
                }
            }
        } else if (type_ops_may_have_side_effects(qt, depth)) {
            return true;
        }

        for (const CXXBaseSpecifier& base : def->bases()) {
            if (type_swap_may_have_side_effects(base.getType(), depth + 1)) return true;
        }
        if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
            for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                if (targ.getKind() == TemplateArgument::Type) {
                    if (type_swap_may_have_side_effects(targ.getAsType(), depth + 1)) {
                        return true;
                    }
                } else if (targ.getKind() == TemplateArgument::Pack) {
                    for (const TemplateArgument& pt : targ.pack_elements()) {
                        if (pt.getKind() == TemplateArgument::Type &&
                            type_swap_may_have_side_effects(pt.getAsType(), depth + 1)) {
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    bool optional_payload_swap_may_have_side_effects(QualType opt_ty, unsigned depth = 0) {
        if (opt_ty.isNull() || depth > 8) return true;
        opt_ty = opt_ty.getNonReferenceType();
        const CXXRecordDecl* rd = opt_ty->getAsCXXRecordDecl();
        if (!rd) return false;
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rd);
        if (!spec) {
            return type_swap_may_have_side_effects(opt_ty, depth + 1);
        }
        for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
            if (targ.getKind() == TemplateArgument::Type) {
                if (type_swap_may_have_side_effects(targ.getAsType(), depth + 1)) {
                    return true;
                }
            } else if (targ.getKind() == TemplateArgument::Pack) {
                for (const TemplateArgument& pt : targ.pack_elements()) {
                    if (pt.getKind() == TemplateArgument::Type &&
                        type_swap_may_have_side_effects(pt.getAsType(), depth + 1)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    static bool is_trivial_non_ptr_scalar(QualType qt) {
        if (qt.isNull()) return false;
        qt = qt.getNonReferenceType().getCanonicalType();
        return qt->isArithmeticType() || qt->isEnumeralType() || qt->isNullPtrType();
    }

    static bool fn_accepts_arity(const FunctionDecl* fn, unsigned arity) {
        if (!fn) return false;
        unsigned min_required = 0;
        bool has_pack = false;
        for (const ParmVarDecl* param : fn->parameters()) {
            if (!param) continue;
            if (param->isParameterPack()) {
                has_pack = true;
            } else if (!param->hasDefaultArg()) {
                ++min_required;
            }
        }
        if (arity < min_required) return false;
        if (has_pack || fn->isVariadic()) return true;
        return arity <= fn->getNumParams();
    }

    static bool is_user_provided_type_op_method(const CXXMethodDecl* md) {
        if (!md || md->isInvalidDecl() || md->isImplicit() || !md->isUserProvided()) {
            return false;
        }
        return isa<CXXConstructorDecl>(md) || isa<CXXConversionDecl>(md) ||
               md->getOverloadedOperator() == OO_Equal;
    }

    static bool ftd_has_user_provided_type_op(const FunctionTemplateDecl* ftd) {
        if (!ftd || ftd->isInvalidDecl()) return false;
        const auto* tfn = dyn_cast_or_null<CXXMethodDecl>(ftd->getTemplatedDecl());
        if (!tfn) return false;
        if (!isa<CXXConstructorDecl>(tfn) && !isa<CXXConversionDecl>(tfn) &&
            tfn->getOverloadedOperator() != OO_Equal) {
            return false;
        }
        if (is_user_provided_type_op_method(tfn)) return true;
        for (const FunctionDecl* spec : ftd->specializations()) {
            if (const auto* smd = dyn_cast_or_null<CXXMethodDecl>(spec)) {
                if (is_user_provided_type_op_method(smd)) return true;
            }
        }
        return false;
    }

    static bool record_has_user_provided_type_op(const CXXRecordDecl* def) {
        if (!def) return false;
        auto check_decl = [&](const Decl* d) -> bool {
            if (!d) return false;
            if (const auto* md = dyn_cast<CXXMethodDecl>(d)) {
                return is_user_provided_type_op_method(md);
            }
            if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(d)) {
                return ftd_has_user_provided_type_op(ftd);
            }
            return false;
        };
        for (const Decl* d : def->decls()) {
            if (check_decl(d)) return true;
            if (const auto* usd = dyn_cast<UsingShadowDecl>(d)) {
                const NamedDecl* target = usd->getUnderlyingDecl();
                while (const auto* inner = dyn_cast_or_null<UsingShadowDecl>(target)) {
                    target = inner->getUnderlyingDecl();
                }
                if (check_decl(target)) return true;
            }
        }
        return false;
    }

    static bool record_has_user_provided_ctor_template(const CXXRecordDecl* def,
                                                       unsigned arity) {
        if (!def) return false;
        auto check_ftd = [&](const FunctionTemplateDecl* ftd) -> bool {
            if (!ftd || ftd->isInvalidDecl()) return false;
            const auto* tctor = dyn_cast_or_null<CXXConstructorDecl>(ftd->getTemplatedDecl());
            if (!tctor) return false;
            if (!tctor->isImplicit() && tctor->isUserProvided() &&
                fn_accepts_arity(tctor, arity)) {
                return true;
            }
            for (const FunctionDecl* spec : ftd->specializations()) {
                const auto* sctor = dyn_cast_or_null<CXXConstructorDecl>(spec);
                if (sctor && !sctor->isInvalidDecl() && !sctor->isImplicit() &&
                    sctor->isUserProvided() && fn_accepts_arity(sctor, arity)) {
                    return true;
                }
            }
            return false;
        };
        for (const Decl* d : def->decls()) {
            if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(d)) {
                if (check_ftd(ftd)) return true;
            } else if (const auto* usd = dyn_cast<UsingShadowDecl>(d)) {
                const NamedDecl* target = usd->getUnderlyingDecl();
                while (const auto* inner = dyn_cast_or_null<UsingShadowDecl>(target)) {
                    target = inner->getUnderlyingDecl();
                }
                if (const auto* ftd = dyn_cast_or_null<FunctionTemplateDecl>(target)) {
                    if (check_ftd(ftd)) return true;
                }
            }
        }
        return false;
    }

    bool type_ops_may_have_side_effects(QualType qt, unsigned depth = 0) {
        if (qt.isNull() || depth > 8) return true;
        qt = context.getBaseElementType(qt.getNonReferenceType());
        if (qt.isNull()) return false;
        if (is_trivial_non_ptr_scalar(qt) || qt->isPointerType() || qt->isMemberPointerType()) {
            return false;
        }
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return true;
        if (dtor_may_mutate_record(def)) return true;

        if (is_std_iterator_record(def, depth + 1) || is_std_cmp_cat_tag(def)) return false;

        if (def->isInStdNamespace() && def->getIdentifier()) {
            const llvm::StringRef name = def->getName();
            if (name == "span" || name == "reference_wrapper" || name == "bitset" ||
                name == "error_code" || name == "error_condition" || name == "monostate" ||
                name == "in_place_t" || name == "in_place_type_t" || name == "in_place_index_t" ||
                name == "nullopt_t" || name == "unexpect_t" || name == "initializer_list" ||
                name == "default_delete" ||
                name == "allocator" || name == "strong_ordering" || name == "weak_ordering" ||
                name == "partial_ordering") {
                if (is_std_non_user_specialized(def)) return false;
            }
            if (name == "less" || name == "greater" || name == "equal_to" || name == "hash") {
                if (is_std_non_user_specialized(def)) return false;
            }
            if (name == "basic_string_view") {
                return !has_std_string_view_default_traits(def);
            } else if (name == "basic_string") {
                if (tu_has_replacement_global_new || tu_has_replacement_global_delete) {
                    return true;
                }
                return !has_std_string_default_traits_and_allocator(def);
            } else if (name == "optional" || name == "expected" || name == "unexpected" ||
                       name == "variant" || name == "tuple" || name == "pair" || name == "array") {
                if (is_std_non_user_specialized(def)) {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                        for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                            if (targ.getKind() == TemplateArgument::Type) {
                                if (type_ops_may_have_side_effects(targ.getAsType(), depth + 1)) {
                                    return true;
                                }
                            } else if (targ.getKind() == TemplateArgument::Pack) {
                                for (const TemplateArgument& pt : targ.pack_elements()) {
                                    if (pt.getKind() == TemplateArgument::Type &&
                                        type_ops_may_have_side_effects(pt.getAsType(), depth + 1)) {
                                        return true;
                                    }
                                }
                            }
                        }
                        return false;
                    }
                }
            } else if (name == "vector" || name == "deque" || name == "list" ||
                       name == "forward_list" || name == "set" || name == "multiset" ||
                       name == "map" || name == "multimap" || name == "unordered_set" ||
                       name == "unordered_multiset" || name == "unordered_map" ||
                       name == "unordered_multimap") {
                if (tu_has_replacement_global_new || tu_has_replacement_global_delete) {
                    return true;
                }
                if (is_std_non_user_specialized(def)) {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                        const TemplateArgumentList& targs = spec->getTemplateArgs();
                        if (targs.size() >= 2 &&
                            targs[targs.size() - 1].getKind() == TemplateArgument::Type &&
                            is_std_allocator_type(targs[targs.size() - 1].getAsType())) {
                            for (unsigned i = 0; i + 1 < targs.size(); ++i) {
                                if (targs[i].getKind() == TemplateArgument::Type &&
                                    type_ops_may_have_side_effects(targs[i].getAsType(),
                                                                   depth + 1)) {
                                    return true;
                                }
                            }
                            return false;
                        }
                    }
                }
            }
        }

        if (record_has_user_provided_type_op(def)) return true;
        for (const CXXBaseSpecifier& base : def->bases()) {
            if (type_ops_may_have_side_effects(base.getType(), depth + 1)) return true;
        }
        for (const FieldDecl* fd : def->fields()) {
            if (fd->hasInClassInitializer() &&
                init_expr_may_have_side_effects(fd->getInClassInitializer(), depth + 1)) {
                return true;
            }
            if (fd->getType()->isReferenceType()) continue;
            if (type_ops_may_have_side_effects(fd->getType(), depth + 1)) return true;
        }
        return false;
    }

    bool init_expr_may_have_side_effects(const Expr* e, unsigned depth = 0) {
        if (!e) return false;
        if (depth > 8) return true;
        while (e) {
            if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                if (dtor_may_mutate_type(bte->getType(), depth + 1)) return true;
                e = bte->getSubExpr();
            } else if (const auto* p = dyn_cast<ParenExpr>(e)) {
                e = p->getSubExpr();
            } else if (const auto* c = dyn_cast<ExprWithCleanups>(e)) {
                e = c->getSubExpr();
            } else if (const auto* m = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = m->getSubExpr();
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
        if (!e) return false;
        if (const auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(e)) {
            if (!is_evaluated_vla_sizeof(uett)) return false;
            if (!uett->isArgumentType()) {
                return init_expr_may_have_side_effects(uett->getArgumentExpr(), depth + 1);
            }
            llvm::SmallVector<const Expr*, 4> vla_sizes;
            collect_syntactic_vla_size_exprs(uett->getArgumentTypeInfo(), vla_sizes);
            for (const Expr* sz : vla_sizes) {
                if (init_expr_may_have_side_effects(sz, depth + 1)) return true;
            }
            return false;
        }
        if (isa<IntegerLiteral, FloatingLiteral, CharacterLiteral, CXXBoolLiteralExpr,
                CXXNullPtrLiteralExpr, StringLiteral, ImplicitValueInitExpr, DeclRefExpr>(e)) {
            return false;
        }
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
            return init_expr_may_have_side_effects(die->getExpr(), depth + 1);
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            llvm::SmallVector<const Expr*, 4> cargs;
            for (const Expr* arg : ctor->arguments()) {
                if (init_expr_may_have_side_effects(arg, depth + 1)) return true;
                cargs.push_back(arg);
            }
            if (is_std_optional_or_expected_type(ctor->getType())) {
                const CXXConstructorDecl* cdecl = ctor->getConstructor();
                if (cdecl && cdecl->getInheritedConstructor() &&
                    ctor_decl_may_have_side_effects(cdecl, cdecl->getParent(), cargs, depth + 1)) {
                    return true;
                }
                if (optional_payload_ops_may_have_side_effects(ctor->getType(), depth + 1)) {
                    return true;
                }
                if (optional_forwarding_args_may_have_side_effects(ctor->getType(), cargs, 0)) {
                    return true;
                }
                for (const Expr* arg : cargs) {
                    if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                    const QualType aty = arg->getType().getNonReferenceType();
                    if (is_std_optional_or_expected_type(aty)) {
                        if (optional_payload_ops_may_have_side_effects(aty, depth + 1) ||
                            optional_preserving_conversion_may_have_side_effects(ctor->getType(),
                                                                                 aty)) {
                            return true;
                        }
                    } else if (!is_trivial_non_ptr_scalar(aty) && !is_std_nullopt_type(aty) &&
                               !is_std_unexpect_tag_type(aty) &&
                               type_ops_may_have_side_effects(aty, depth + 1)) {
                        return true;
                    }
                }
                return false;
            }
            const CXXConstructorDecl* cdecl = ctor->getConstructor();
            if (!cdecl) return true;
            return ctor_decl_may_have_side_effects(cdecl, cdecl->getParent(), cargs, depth + 1);
        }
        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) sem = ile;
            for (const Expr* init : sem->inits()) {
                if (init_expr_may_have_side_effects(init, depth + 1)) return true;
            }
            return false;
        }
        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(e)) {
            for (const Expr* init : plie->getInitExprs()) {
                if (init_expr_may_have_side_effects(init, depth + 1)) return true;
            }
            return false;
        }
        if (const auto* cast = dyn_cast<CastExpr>(e)) {
            return init_expr_may_have_side_effects(cast->getSubExpr(), depth + 1);
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->isIncrementDecrementOp()) return true;
            return init_expr_may_have_side_effects(uo->getSubExpr(), depth + 1);
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->isAssignmentOp()) return true;
            return init_expr_may_have_side_effects(bo->getLHS(), depth + 1) ||
                   init_expr_may_have_side_effects(bo->getRHS(), depth + 1);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            return init_expr_may_have_side_effects(cond->getCond(), depth + 1) ||
                   init_expr_may_have_side_effects(cond->getTrueExpr(), depth + 1) ||
                   init_expr_may_have_side_effects(cond->getFalseExpr(), depth + 1);
        }
        return true;
    }

    bool default_init_subobject_may_have_side_effects(QualType sub_ty, unsigned depth) {
        if (depth > 8) return true;
        sub_ty = context.getBaseElementType(sub_ty.getNonReferenceType());
        if (sub_ty.isNull()) return false;
        const CXXRecordDecl* sub_rd = sub_ty->getAsCXXRecordDecl();
        if (!sub_rd) return false;
        const CXXRecordDecl* sub_def = sub_rd->getDefinition();
        if (!sub_def || !sub_def->isCompleteDefinition() || sub_def->isInvalidDecl()) {
            return true;
        }
        if (!(sub_def->isInStdNamespace() && is_std_non_user_specialized(sub_def)) &&
            record_has_user_provided_ctor_template(sub_def, /*arity=*/0)) {
            return true;
        }
        if (sub_def->hasTrivialDefaultConstructor()) return false;
        bool found = false;
        for (const CXXConstructorDecl* sub_c : sub_def->ctors()) {
            if (!sub_c->isDefaultConstructor() || sub_c->isDeleted()) continue;
            found = true;
            if (ctor_decl_may_have_side_effects(sub_c, sub_def, {}, depth + 1)) {
                return true;
            }
        }
        return !found;
    }

    bool ctor_decl_may_have_side_effects(const CXXConstructorDecl* cdecl,
                                         const CXXRecordDecl* rd,
                                         llvm::ArrayRef<const Expr*> args,
                                         unsigned depth = 0) {
        if (depth > 8) return true;
        if (!cdecl) return true;
        if (cdecl->isTrivial()) return false;

        if (const auto inh = cdecl->getInheritedConstructor()) {
            const CXXConstructorDecl* base_ctor = inh.getConstructor();
            if (!base_ctor) return true;
            if (ctor_decl_may_have_side_effects(base_ctor, base_ctor->getParent(), args,
                                                depth + 1)) {
                return true;
            }
            const CXXRecordDecl* derived_rd = rd ? rd : cdecl->getParent();
            const CXXRecordDecl* derived_def =
                derived_rd ? derived_rd->getDefinition() : nullptr;
            if (!derived_def || !derived_def->isCompleteDefinition() ||
                derived_def->isInvalidDecl()) {
                return true;
            }

            llvm::SmallDenseSet<std::pair<const CXXRecordDecl*, unsigned>, 8> checked_bases;
            llvm::SmallDenseSet<const FieldDecl*, 8> checked_fields;

            const CXXRecordDecl* constructed_base_canon = nullptr;
            bool constructs_vbase = false;
            if (const ConstructorUsingShadowDecl* shadow = inh.getShadowDecl()) {
                constructs_vbase = shadow->constructsVirtualBase();
                if (const CXXRecordDecl* cb = shadow->getConstructedBaseClass()) {
                    constructed_base_canon = cb->getCanonicalDecl();
                }
            }
            if (!constructed_base_canon && base_ctor->getParent()) {
                constructed_base_canon = base_ctor->getParent()->getCanonicalDecl();
            }
            if (constructed_base_canon) {
                checked_bases.insert(
                    {constructed_base_canon, static_cast<unsigned>(constructs_vbase)});
            }

            for (const CXXCtorInitializer* init : cdecl->inits()) {
                if (!init) continue;
                if (init->isBaseInitializer()) {
                    if (const Type* bty = init->getBaseClass()) {
                        if (const CXXRecordDecl* brd = bty->getAsCXXRecordDecl()) {
                            checked_bases.insert(
                                {brd->getCanonicalDecl(),
                                 static_cast<unsigned>(init->isBaseVirtual())});
                        }
                    }
                } else if (init->isMemberInitializer()) {
                    if (const FieldDecl* fd = init->getMember()) {
                        checked_fields.insert(fd->getCanonicalDecl());
                    }
                } else if (init->isIndirectMemberInitializer()) {
                    if (const IndirectFieldDecl* ifd = init->getIndirectMember();
                        ifd && !ifd->chain().empty()) {
                        if (const auto* outer_fd = dyn_cast<FieldDecl>(ifd->chain().front())) {
                            checked_fields.insert(outer_fd->getCanonicalDecl());
                        }
                    }
                }
                const Expr* init_expr = init->getInit();
                if (!init_expr) continue;
                const Expr* stripped = strip_transparent(init_expr);
                if (const auto* inh_init = dyn_cast_or_null<CXXInheritedCtorInitExpr>(stripped)) {
                    const CXXConstructorDecl* init_ctor = inh_init->getConstructor();
                    if (!init_ctor) return true;
                    if (init_ctor->getCanonicalDecl() == base_ctor->getCanonicalDecl()) {
                        continue;
                    }
                    if (ctor_decl_may_have_side_effects(init_ctor, init_ctor->getParent(), args,
                                                        depth + 1)) {
                        return true;
                    }
                    continue;
                }
                if (init_expr_may_have_side_effects(init_expr, depth + 1)) {
                    return true;
                }
            }

            for (const CXXBaseSpecifier& base : derived_def->bases()) {
                const CXXRecordDecl* brd = base.getType()->getAsCXXRecordDecl();
                if (brd &&
                    checked_bases.count(
                        {brd->getCanonicalDecl(), static_cast<unsigned>(base.isVirtual())})) {
                    continue;
                }
                if (default_init_subobject_may_have_side_effects(base.getType(), depth)) {
                    return true;
                }
            }
            for (const CXXBaseSpecifier& vbase : derived_def->vbases()) {
                const CXXRecordDecl* vbrd = vbase.getType()->getAsCXXRecordDecl();
                if (vbrd && checked_bases.count({vbrd->getCanonicalDecl(), 1u})) {
                    continue;
                }
                if (default_init_subobject_may_have_side_effects(vbase.getType(), depth)) {
                    return true;
                }
            }
            for (const FieldDecl* fd : derived_def->fields()) {
                if (checked_fields.count(fd->getCanonicalDecl())) continue;
                if (fd->hasInClassInitializer()) {
                    if (init_expr_may_have_side_effects(fd->getInClassInitializer(), depth + 1)) {
                        return true;
                    }
                    continue;
                }
                if (fd->getType()->isReferenceType()) continue;
                if (default_init_subobject_may_have_side_effects(fd->getType(), depth)) {
                    return true;
                }
            }
            return false;
        }

        const CXXRecordDecl* def = rd ? rd->getDefinition() : nullptr;
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return true;

        auto any_arg_ops_may_have_side_effects = [&]() -> bool {
            for (const Expr* arg : args) {
                if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                if (type_ops_may_have_side_effects(arg->getType(), depth + 1)) return true;
            }
            return false;
        };

        if (is_std_iterator_record(def, depth + 1) || is_std_cmp_cat_tag(def)) {
            return any_arg_ops_may_have_side_effects();
        }

        if (def->isInStdNamespace() && def->getIdentifier()) {
            const llvm::StringRef name = def->getName();
            if (name == "span") {
                if (!is_std_non_user_specialized(def)) return true;
                if (cdecl->isDefaultConstructor() || cdecl->isCopyOrMoveConstructor()) {
                    return false;
                }
                llvm::SmallVector<const Expr*, 4> explicit_args;
                for (const Expr* arg : args) {
                    if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                    explicit_args.push_back(arg);
                }
                return !is_pure_span_ctor_args(explicit_args, cdecl);
            }
            if (name == "bitset") {
                if (!is_std_non_user_specialized(def)) return true;
                if (cdecl->isDefaultConstructor() || cdecl->isCopyOrMoveConstructor()) {
                    return false;
                }
                llvm::SmallVector<const Expr*, 6> explicit_args;
                for (const Expr* arg : args) {
                    if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                    explicit_args.push_back(arg);
                }
                return !is_pure_bitset_ctor_args(explicit_args, cdecl) ||
                       any_arg_ops_may_have_side_effects();
            }
            if (name == "reference_wrapper" ||
                name == "monostate" ||
                name == "in_place_t" || name == "in_place_type_t" || name == "in_place_index_t" ||
                name == "nullopt_t" || name == "unexpect_t" || name == "initializer_list" ||
                name == "default_delete" ||
                name == "allocator" || name == "strong_ordering" || name == "weak_ordering" ||
                name == "partial_ordering") {
                if (is_std_non_user_specialized(def)) {
                    return any_arg_ops_may_have_side_effects();
                }
            }
            if (name == "error_code" || name == "error_condition") {
                if (cdecl->isDefaultConstructor() || cdecl->isCopyOrMoveConstructor()) {
                    return false;
                }
                if (name == "error_condition" && args.size() == 1 && args[0] &&
                    !isa<CXXDefaultArgExpr>(args[0]) && is_std_errc_enum(args[0]->getType())) {
                    return false;
                }
                if (cdecl->getNumParams() == 2 &&
                    cdecl->getParamDecl(0)->getType()->isIntegerType() &&
                    cdecl->getParamDecl(1)->getType()->isLValueReferenceType()) {
                    return args.size() >= 1 && args[0] && !isa<CXXDefaultArgExpr>(args[0]) &&
                           type_ops_may_have_side_effects(args[0]->getType(), depth + 1);
                }
                // 1-arg ErrorCodeEnum/ErrorConditionEnum template constructors call ADL
                // make_error_code / make_error_condition, which may have side effects.
                return true;
            }
            if (name == "less" || name == "greater" || name == "equal_to" || name == "hash") {
                if (is_std_non_user_specialized(def)) {
                    return any_arg_ops_may_have_side_effects();
                }
            }
            if (name == "basic_string_view") {
                if (!has_std_string_view_default_traits(def)) return true;
                if (cdecl->isDefaultConstructor() || cdecl->isCopyOrMoveConstructor()) {
                    return false;
                }
                llvm::SmallVector<const Expr*, 4> explicit_args;
                for (const Expr* arg : args) {
                    if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                    explicit_args.push_back(arg);
                }
                return !is_pure_string_view_ctor_args(explicit_args, cdecl);
            } else if (name == "basic_string") {
                if (!has_std_string_default_traits_and_allocator(def)) return true;
                if (cdecl->isDefaultConstructor() || cdecl->isMoveConstructor()) {
                    return false;
                }
                if (cdecl->isCopyConstructor()) {
                    return tu_has_replacement_global_new;
                }
                if (tu_has_replacement_global_new || tu_has_replacement_global_delete) {
                    return true;
                }
                llvm::SmallVector<const Expr*, 4> explicit_args;
                for (const Expr* arg : args) {
                    if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                    explicit_args.push_back(arg);
                }
                if (cdecl->getNumParams() >= 2 &&
                    is_std_from_range_t(cdecl->getParamDecl(0)->getType())) {
                    if (explicit_args.size() < 2 ||
                        !is_std_pure_container_range_type(explicit_args[1]->getType())) {
                        return true;
                    }
                    return any_arg_ops_may_have_side_effects();
                }
                for (const Expr* arg : explicit_args) {
                    const QualType aty = arg->getType().getNonReferenceType().getCanonicalType();
                    if (aty->isIntegerType() || aty->isPointerType() ||
                        is_std_allocator_type(aty) || is_std_initializer_list_type(aty)) {
                        continue;
                    }
                    if (is_std_iterator_type(aty, /*check_increment=*/true)) {
                        if (std_iterator_type_ops_may_have_side_effects(aty, depth + 1)) {
                            return true;
                        }
                        if (const QualType elem_ty = get_std_iterator_pointee_type(aty);
                            !elem_ty.isNull() &&
                            type_ops_may_have_side_effects(elem_ty, depth + 1)) {
                            return true;
                        }
                        continue;
                    }
                    const CXXRecordDecl* ard = aty->getAsCXXRecordDecl();
                    const CXXRecordDecl* adef = ard ? ard->getDefinition() : nullptr;
                    if (!adef) adef = ard;
                    if (adef && adef->isInStdNamespace() && adef->getIdentifier()) {
                        const llvm::StringRef aname = adef->getName();
                        if (aname == "basic_string" &&
                            has_std_string_default_traits_and_allocator(adef)) {
                            continue;
                        }
                        if (aname == "basic_string_view" &&
                            has_std_string_view_default_traits(adef)) {
                            continue;
                        }
                    }
                    return true;
                }
                return any_arg_ops_may_have_side_effects();
            } else if (name == "unique_ptr") {
                if (is_std_non_user_specialized(def)) {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                        const TemplateArgumentList& targs = spec->getTemplateArgs();
                        if (targs.size() >= 2 && targs[1].getKind() == TemplateArgument::Type &&
                            unique_ptr_has_builtin_pointer_type(def) &&
                            (is_std_default_delete_type(targs[1].getAsType()) ||
                             !type_ops_may_have_side_effects(targs[1].getAsType(), depth + 1))) {
                            if (cdecl->isDefaultConstructor() || cdecl->isMoveConstructor()) {
                                return false;
                            }
                            return any_arg_ops_may_have_side_effects();
                        }
                    }
                    return true;
                }
            } else if (name == "shared_ptr" || name == "weak_ptr") {
                if (is_std_non_user_specialized(def)) {
                    if (cdecl->isDefaultConstructor() || cdecl->isCopyOrMoveConstructor()) {
                        return false;
                    }
                    if (args.size() == 1 && args[0] &&
                        args[0]->getType().getNonReferenceType()->isNullPtrType()) {
                        return false;
                    }
                }
            } else if (name == "function" || name == "move_only_function" ||
                       name == "copyable_function") {
                if (is_std_non_user_specialized(def)) {
                    if (cdecl->isDefaultConstructor()) {
                        return false;
                    }
                    if (cdecl->isCopyOrMoveConstructor()) {
                        return true;
                    }
                    if (args.size() == 1 && args[0] && !isa<CXXDefaultArgExpr>(args[0])) {
                        const QualType aty = args[0]->getType().getNonReferenceType();
                        if (aty->isNullPtrType()) return false;
                        if (tu_has_replacement_global_new) return true;
                        const CXXRecordDecl* arg_rd = aty->getAsCXXRecordDecl();
                        const bool is_in_place_tag =
                            arg_rd && arg_rd->isInStdNamespace() && arg_rd->getIdentifier() &&
                            (arg_rd->getName() == "in_place_type_t" ||
                             arg_rd->getName() == "in_place_t" ||
                             arg_rd->getName() == "in_place_index_t");
                        if (!is_in_place_tag && !type_ops_may_have_side_effects(aty, depth + 1)) {
                            return false;
                        }
                    }
                    return true;
                }
            } else if (name == "optional" || name == "expected" || name == "unexpected" ||
                       name == "variant" || name == "tuple" || name == "pair" || name == "array") {
                if (is_std_non_user_specialized(def)) {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                        llvm::SmallVector<QualType, 4> elem_tys;
                        for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                            if (targ.getKind() == TemplateArgument::Type) {
                                elem_tys.push_back(targ.getAsType());
                                if (type_ops_may_have_side_effects(targ.getAsType(), depth + 1)) {
                                    return true;
                                }
                            } else if (targ.getKind() == TemplateArgument::Pack) {
                                for (const TemplateArgument& pt : targ.pack_elements()) {
                                    if (pt.getKind() == TemplateArgument::Type) {
                                        elem_tys.push_back(pt.getAsType());
                                        if (type_ops_may_have_side_effects(pt.getAsType(),
                                                                           depth + 1)) {
                                            return true;
                                        }
                                    }
                                }
                            }
                        }
                        if (!cdecl->isDefaultConstructor() && !cdecl->isCopyOrMoveConstructor()) {
                            llvm::SmallVector<const Expr*, 4> explicit_args;
                            for (const Expr* arg : args) {
                                if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                                explicit_args.push_back(arg);
                            }
                            if (name == "unexpected") {
                                llvm::SmallVector<const Expr*, 4> fwd_args;
                                for (const Expr* arg : explicit_args) {
                                    const CXXRecordDecl* ard =
                                        arg->getType().getNonReferenceType()->getAsCXXRecordDecl();
                                    if (fwd_args.empty() && ard && ard->isInStdNamespace() &&
                                        ard->getIdentifier() && ard->getName() == "in_place_t") {
                                        continue;
                                    }
                                    fwd_args.push_back(arg);
                                }
                                if (!elem_tys.empty() &&
                                    std_view_target_ctor_args_may_have_side_effects(elem_tys[0],
                                                                                    fwd_args)) {
                                    return true;
                                }
                            } else if ((name == "pair" || name == "tuple") &&
                                       explicit_args.size() == 1 &&
                                       explicit_args[0]->getType().getNonReferenceType()->getAsCXXRecordDecl() &&
                                       explicit_args[0]->getType().getNonReferenceType()->getAsCXXRecordDecl()->isInStdNamespace() &&
                                       explicit_args[0]->getType().getNonReferenceType()->getAsCXXRecordDecl()->getIdentifier() &&
                                       (explicit_args[0]->getType().getNonReferenceType()->getAsCXXRecordDecl()->getName() == "pair" ||
                                        explicit_args[0]->getType().getNonReferenceType()->getAsCXXRecordDecl()->getName() == "tuple")) {
                                llvm::SmallVector<QualType, 4> src_tys;
                                if (!collect_std_template_elem_types(
                                        explicit_args[0]->getType().getNonReferenceType()->getAsCXXRecordDecl(),
                                        src_tys) ||
                                    src_tys.size() != elem_tys.size()) {
                                    for (QualType et : elem_tys) {
                                        if (type_has_std_converting_target(et)) return true;
                                    }
                                } else {
                                    for (size_t i = 0; i < elem_tys.size(); ++i) {
                                        if (std_view_conversion_may_have_side_effects(
                                                elem_tys[i], src_tys[i])) {
                                            return true;
                                        }
                                    }
                                }
                            } else if ((name == "pair" || name == "tuple") &&
                                       explicit_args.size() == elem_tys.size()) {
                                for (size_t i = 0; i < elem_tys.size(); ++i) {
                                    if (std_view_target_ctor_args_may_have_side_effects(
                                            elem_tys[i],
                                            llvm::ArrayRef<const Expr*>(&explicit_args[i], 1))) {
                                        return true;
                                    }
                                }
                            } else if (name != "array") {
                                for (QualType et : elem_tys) {
                                    if (type_has_std_converting_target(et)) {
                                        return true;
                                    }
                                }
                            }
                        }
                        return any_arg_ops_may_have_side_effects();
                    }
                }
            } else if (name == "vector" || name == "deque" || name == "list" ||
                       name == "forward_list" || name == "set" || name == "multiset" ||
                       name == "map" || name == "multimap" || name == "unordered_set" ||
                       name == "unordered_multiset" || name == "unordered_map" ||
                       name == "unordered_multimap") {
                if (is_std_non_user_specialized(def)) {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                        const TemplateArgumentList& targs = spec->getTemplateArgs();
                        if (targs.size() >= 2 &&
                            targs[targs.size() - 1].getKind() == TemplateArgument::Type &&
                            is_std_allocator_type(targs[targs.size() - 1].getAsType())) {
                            for (unsigned i = 0; i + 1 < targs.size(); ++i) {
                                if (targs[i].getKind() == TemplateArgument::Type &&
                                    type_ops_may_have_side_effects(targs[i].getAsType(),
                                                                   depth + 1)) {
                                    return true;
                                }
                            }
                            const bool guaranteed_non_alloc_default_or_move =
                                (name == "vector" || name == "forward_list") &&
                                (cdecl->isDefaultConstructor() || cdecl->isMoveConstructor());
                            if (guaranteed_non_alloc_default_or_move) {
                                return false;
                            }
                            if (tu_has_replacement_global_new) {
                                return true;
                            }
                            if (cdecl->isDefaultConstructor() || cdecl->isCopyOrMoveConstructor()) {
                                return false;
                            }
                            if (tu_has_replacement_global_delete) {
                                return true;
                            }
                            const bool is_ordered_assoc =
                                (name == "set" || name == "multiset" || name == "map" ||
                                 name == "multimap");
                            const bool is_unordered_assoc =
                                (name == "unordered_set" || name == "unordered_multiset" ||
                                 name == "unordered_map" || name == "unordered_multimap");
                            if (is_ordered_assoc &&
                                !has_std_ordered_assoc_pure_comparator(def, name, {})) {
                                return true;
                            }
                            if (is_unordered_assoc &&
                                !has_std_unordered_assoc_pure_ops(def, name, {})) {
                                return true;
                            }
                            llvm::SmallVector<const Expr*, 4> explicit_args;
                            for (const Expr* arg : args) {
                                if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                                explicit_args.push_back(arg);
                            }
                            if (cdecl->getNumParams() >= 2 &&
                                is_std_from_range_t(cdecl->getParamDecl(0)->getType())) {
                                if (explicit_args.size() < 2 ||
                                    !is_std_pure_container_range_type(
                                        explicit_args[1]->getType())) {
                                    return true;
                                }
                                return any_arg_ops_may_have_side_effects();
                            }
                            if (cdecl->getNumParams() >= 2) {
                                const QualType p0 = cdecl->getParamDecl(0)
                                                        ->getType()
                                                        .getNonReferenceType()
                                                        .getCanonicalType();
                                const CXXRecordDecl* p0_rd = p0->getAsCXXRecordDecl();
                                const bool p0_is_self =
                                    p0_rd &&
                                    p0_rd->getCanonicalDecl() == def->getCanonicalDecl();
                                if (!p0->isIntegerType() && !is_std_allocator_type(p0) &&
                                    !is_std_initializer_list_type(p0) && !p0_is_self) {
                                    const QualType p1 = cdecl->getParamDecl(1)
                                                            ->getType()
                                                            .getNonReferenceType()
                                                            .getCanonicalType();
                                    if (p0.getUnqualifiedType() == p1.getUnqualifiedType()) {
                                        if (!is_std_iterator_type(p0, /*check_increment=*/true) ||
                                            std_iterator_type_ops_may_have_side_effects(p0,
                                                                                        depth + 1)) {
                                            return true;
                                        }
                                        if (const QualType elem_ty =
                                                get_std_iterator_pointee_type(p0);
                                            !elem_ty.isNull()) {
                                            if (type_ops_may_have_side_effects(elem_ty,
                                                                               depth + 1)) {
                                                return true;
                                            }
                                            if ((name == "vector" || name == "deque" ||
                                                 name == "list" || name == "forward_list") &&
                                                targs[0].getKind() == TemplateArgument::Type &&
                                                std_view_conversion_may_have_side_effects(
                                                    targs[0].getAsType(), elem_ty)) {
                                                return true;
                                            }
                                        }
                                    }
                                }
                            }
                            return any_arg_ops_may_have_side_effects();
                        }
                    }
                }
            }
        }

        if (cdecl->isUserProvided()) return true;

        auto subobject_ctor_may_have_side_effects = [&](QualType sub_ty) -> bool {
            if (cdecl->isDefaultConstructor()) {
                return default_init_subobject_may_have_side_effects(sub_ty, depth);
            }
            sub_ty = context.getBaseElementType(sub_ty.getNonReferenceType());
            if (sub_ty.isNull()) return false;
            const CXXRecordDecl* sub_rd = sub_ty->getAsCXXRecordDecl();
            if (!sub_rd) return false;
            const CXXRecordDecl* sub_def = sub_rd->getDefinition();
            if (!sub_def || !sub_def->isCompleteDefinition() || sub_def->isInvalidDecl()) {
                return true;
            }
            const bool is_std_pure_sub =
                sub_def->isInStdNamespace() && is_std_non_user_specialized(sub_def);
            if (cdecl->isCopyConstructor()) {
                if (!is_std_pure_sub &&
                    record_has_user_provided_ctor_template(sub_def, /*arity=*/1)) {
                    return true;
                }
                if (sub_def->hasTrivialCopyConstructor()) return false;
                bool found = false;
                for (const CXXConstructorDecl* sub_c : sub_def->ctors()) {
                    if (!sub_c->isCopyConstructor()) continue;
                    found = true;
                    if (ctor_decl_may_have_side_effects(sub_c, sub_def, {}, depth + 1)) {
                        return true;
                    }
                }
                return !found;
            }
            if (cdecl->isMoveConstructor()) {
                if (!is_std_pure_sub &&
                    record_has_user_provided_ctor_template(sub_def, /*arity=*/1)) {
                    return true;
                }
                if (sub_def->hasTrivialMoveConstructor()) return false;
                bool found = false;
                for (const CXXConstructorDecl* sub_c : sub_def->ctors()) {
                    if (!sub_c->isMoveConstructor() && !sub_c->isCopyConstructor()) continue;
                    found = true;
                    if (ctor_decl_may_have_side_effects(sub_c, sub_def, {}, depth + 1)) {
                        return true;
                    }
                }
                return !found;
            }
            return type_ops_may_have_side_effects(sub_ty, depth + 1);
        };

        for (const CXXBaseSpecifier& base : def->bases()) {
            if (subobject_ctor_may_have_side_effects(base.getType())) return true;
        }
        for (const FieldDecl* fd : def->fields()) {
            if (cdecl->isDefaultConstructor() && fd->hasInClassInitializer()) {
                if (init_expr_may_have_side_effects(fd->getInClassInitializer(), depth + 1)) {
                    return true;
                }
                continue;
            }
            if (fd->getType()->isReferenceType()) continue;
            if (subobject_ctor_may_have_side_effects(fd->getType())) return true;
        }
        return false;
    }

    bool ctor_may_have_side_effects(const CXXConstructExpr* ctor,
                                    llvm::ArrayRef<const Expr*> args) {
        if (!ctor) return false;
        const CXXConstructorDecl* cdecl = ctor->getConstructor();
        if (!cdecl) return true;
        return ctor_decl_may_have_side_effects(cdecl, cdecl->getParent(), args);
    }

    void apply_opt_forwarding_arg_effects(const FunctionDecl* callee,
                                          llvm::ArrayRef<const Expr*> args,
                                          unsigned arg_offset,
                                          QualType target_opt_ty,
                                          OptCfgState& st,
                                          bool record_escapes,
                                          bool check_error_type = true) {
        const QualType val_ty = get_optional_value_type(target_opt_ty);
        const QualType err_ty =
            check_error_type ? get_optional_error_type(target_opt_ty) : QualType();
        const bool payload_is_plain_scalar =
            is_trivial_non_ptr_scalar(val_ty) &&
            (err_ty.isNull() || is_trivial_non_ptr_scalar(err_ty));
        bool all_args_plain_scalar = true;
        bool any_arg_ops_may_mutate = false;
        auto is_std_error_code_or_cond_type = [](QualType qt) -> bool {
            if (qt.isNull()) return false;
            const CXXRecordDecl* rd = qt.getNonReferenceType()->getAsCXXRecordDecl();
            const CXXRecordDecl* def = rd ? rd->getDefinition() : nullptr;
            if (!def) def = rd;
            return def && def->isInStdNamespace() && def->getIdentifier() &&
                   (def->getName() == "error_code" || def->getName() == "error_condition");
        };
        const bool payload_is_error_code_or_cond =
            is_std_error_code_or_cond_type(val_ty) || is_std_error_code_or_cond_type(err_ty);
        for (unsigned i = arg_offset; i < args.size(); ++i) {
            const Expr* arg = args[i];
            if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
            const QualType aty = arg->getType().getNonReferenceType();
            if (!is_trivial_non_ptr_scalar(aty) && !is_std_nullopt_type(aty) &&
                !is_std_unexpect_tag_type(aty)) {
                all_args_plain_scalar = false;
                if (payload_is_error_code_or_cond && arg->isLValue() &&
                    is_std_error_category_or_derived(aty)) {
                    continue;
                }
                if (type_ops_may_have_side_effects(aty)) {
                    any_arg_ops_may_mutate = true;
                }
            }
        }
        if (payload_is_plain_scalar && all_args_plain_scalar) {
            return;
        }

        apply_opt_arg_escapes(callee, nullptr, args, arg_offset, st, record_escapes);

        const bool payload_may_mutate =
            check_error_type
                ? optional_payload_ops_may_have_side_effects(target_opt_ty)
                : (val_ty.isNull() ? true : type_ops_may_have_side_effects(val_ty));
        const bool forwarding_view_may_mutate =
            optional_forwarding_args_may_have_side_effects(target_opt_ty, args, arg_offset,
                                                           check_error_type);
        if (payload_may_mutate || any_arg_ops_may_mutate || forwarding_view_may_mutate) {
            st.invalidate_escaped_bools();
            st.invalidate_escaped_places();
            st.invalidate_globals();
        }
    }

    void invalidate_placement_target(const Expr* raw_ptr, OptCfgState& st, unsigned depth = 0) {
        if (!raw_ptr || depth > 8) {
            st.invalidate_escaped_bools();
            st.invalidate_escaped_places();
            st.invalidate_untracked_refs();
            st.invalidate_globals();
            return;
        }

        const Expr* cur = raw_ptr;
        for (unsigned i = 0; cur && i < 16; ++i) {
            const Expr* next = strip_ptr_arith_base(cur);
            if (!next) {
                cur = nullptr;
                break;
            }
            if (const auto* cast = dyn_cast<CastExpr>(next)) {
                const CastKind ck = cast->getCastKind();
                if (ck == CK_BitCast || ck == CK_NoOp || ck == CK_DerivedToBase ||
                    ck == CK_UncheckedDerivedToBase || ck == CK_BaseToDerived ||
                    ck == CK_AddressSpaceConversion || ck == CK_ArrayToPointerDecay) {
                    cur = cast->getSubExpr();
                    continue;
                }
            }
            cur = next;
            break;
        }

        if (!cur) {
            st.invalidate_escaped_bools();
            st.invalidate_escaped_places();
            st.invalidate_untracked_refs();
            st.invalidate_globals();
            return;
        }

        if (const auto* cond_op = dyn_cast<ConditionalOperator>(cur)) {
            invalidate_placement_target(cond_op->getTrueExpr(), st, depth + 1);
            invalidate_placement_target(cond_op->getFalseExpr(), st, depth + 1);
            return;
        }
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(cur)) {
            invalidate_placement_target(bco->getCommon(), st, depth + 1);
            invalidate_placement_target(bco->getFalseExpr(), st, depth + 1);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(cur); bo && bo->getOpcode() == BO_Comma) {
            invalidate_placement_target(bo->getRHS(), st, depth + 1);
            return;
        }

        if (const Expr* target = unwrap_addr_of_expr(cur)) {
            target = unwrap_place_identity(target);
            if (!target) {
                st.invalidate_escaped_bools();
                st.invalidate_escaped_places();
                st.invalidate_untracked_refs();
                st.invalidate_globals();
                return;
            }
            invalidate_or_escape_enclosing_custom_opts(target, st, /*invalidate_now=*/true,
                                                       /*mark_escaped=*/false);
            if (is_this_object_expr(target)) {
                st.invalidate_fields_of(nullptr);
            } else if (target->getType()->isBooleanType()) {
                invalidate_escaped_bools_in_expr(target, st);
            } else if (is_optional_like_type(target->getType())) {
                if (auto pk = extract_opt_place(target, true, st)) {
                    st.set_place(*pk, EngageState::MaybeEmpty);
                } else {
                    invalidate_receiver_object(target, st);
                    st.invalidate_escaped_places();
                }
            } else if (target->getType()->isPointerType()) {
                invalidate_pointer_rebind(target, st);
                if (const auto* dre = dyn_cast<DeclRefExpr>(target)) {
                    if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                        st.invalidate_fields_of(vd);
                        st.detach_ref_aliases_to_base(vd);
                    }
                }
            } else {
                invalidate_receiver_object(target, st);
                if (isa<UnaryOperator, ArraySubscriptExpr>(target)) {
                    st.invalidate_escaped_bools();
                    st.invalidate_untracked_refs();
                }
            }
            return;
        }

        if (is_this_object_expr(cur)) {
            st.invalidate_fields_of(nullptr);
            return;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                if (vd->getType()->isArrayType() && !vd->getType()->isPointerType()) {
                    st.invalidate_fields_of(vd);
                    return;
                }
                if (auto pk = extract_opt_place(cur, false, st)) {
                    if (!pk->has_steps() && pk->base) {
                        st.invalidate_fields_of(pk->base);
                    } else {
                        st.invalidate_place_tree(*pk);
                    }
                } else {
                    st.invalidate_fields_of(vd);
                }
            }
        } else if (auto pk = extract_opt_place(cur, false, st)) {
            st.invalidate_place_tree(*pk);
        } else {
            invalidate_receiver_object(cur, st);
        }

        st.invalidate_escaped_bools();
        st.invalidate_escaped_places();
        st.invalidate_untracked_refs();
        st.invalidate_globals();
    }

    bool is_user_declared_or_defined_global_alloc(const FunctionDecl* fn) const {
        if (!fn) return false;
        const SourceManager& sm = context.getSourceManager();
        for (const FunctionDecl* redecl : fn->redecls()) {
            if (!redecl || redecl->isImplicit()) continue;
            if (redecl->getFriendObjectKind() != Decl::FOK_None &&
                !redecl->isThisDeclarationADefinition()) {
                continue;
            }
            const SourceLocation loc = redecl->getLocation();
            if (loc.isInvalid()) continue;
            if (!sm.isInSystemHeader(sm.getExpansionLoc(loc))) {
                return true;
            }
        }
        return false;
    }

    void scan_tu_replacement_global_allocators() {
        const TranslationUnitDecl* tu = context.getTranslationUnitDecl();
        if (!tu) return;
        constexpr OverloadedOperatorKind kOps[] = {
            OO_New, OO_Array_New, OO_Delete, OO_Array_Delete};
        for (const OverloadedOperatorKind ook : kOps) {
            const DeclarationName dn = context.DeclarationNames.getCXXOperatorName(ook);
            for (const NamedDecl* nd : tu->lookup(dn)) {
                const auto* fn = dyn_cast<FunctionDecl>(nd);
                if (!fn || isa<CXXMethodDecl>(fn)) continue;
                if (!fn->isReplaceableGlobalAllocationFunction()) continue;
                if (!is_user_declared_or_defined_global_alloc(fn)) continue;
                switch (ook) {
                    case OO_New:
                        tu_has_replacement_global_new = true;
                        break;
                    case OO_Array_New:
                        tu_has_replacement_global_array_new = true;
                        break;
                    case OO_Delete:
                        tu_has_replacement_global_delete = true;
                        break;
                    case OO_Array_Delete:
                        tu_has_replacement_global_array_delete = true;
                        break;
                    default:
                        break;
                }
            }
        }
    }

    bool is_standard_global_operator_new(const FunctionDecl* op_new) const {
        if (!op_new || isa<CXXMethodDecl>(op_new)) return false;
        if (!op_new->getDeclContext()->getRedeclContext()->isTranslationUnit()) return false;
        if (is_user_declared_or_defined_global_alloc(op_new)) {
            return false;
        }
        if (op_new->isReplaceableGlobalAllocationFunction()) {
            const OverloadedOperatorKind ook = op_new->getOverloadedOperator();
            if (ook == OO_New && tu_has_replacement_global_new) return false;
            if (ook == OO_Array_New &&
                (tu_has_replacement_global_new || tu_has_replacement_global_array_new)) {
                return false;
            }
        }
        if (op_new->isImplicit()) return true;
        if (!context.getSourceManager().isInSystemHeader(
                context.getSourceManager().getExpansionLoc(op_new->getLocation()))) {
            return false;
        }
        const unsigned nparams = op_new->getNumParams();
        if (nparams == 1) return true;
        if (nparams == 2) {
            const QualType p1 = op_new->getParamDecl(1)->getType().getCanonicalType();
            if (p1->isVoidPointerType()) return true;
            const QualType nr = p1.getNonReferenceType();
            if (const auto* ed = nr->getAsEnumDecl();
                ed && ed->isInStdNamespace() && ed->getIdentifier() &&
                ed->getName() == "align_val_t") {
                return true;
            }
            if (const auto* rd = nr->getAsCXXRecordDecl();
                rd && rd->isInStdNamespace() && rd->getIdentifier() &&
                rd->getName() == "nothrow_t") {
                return true;
            }
            return false;
        }
        if (nparams == 3) {
            const QualType p1 = op_new->getParamDecl(1)->getType().getNonReferenceType();
            const QualType p2 = op_new->getParamDecl(2)->getType().getNonReferenceType();
            const auto* ed1 = p1->getAsEnumDecl();
            const auto* rd2 = p2->getAsCXXRecordDecl();
            return ed1 && ed1->isInStdNamespace() && ed1->getIdentifier() &&
                   ed1->getName() == "align_val_t" && rd2 && rd2->isInStdNamespace() &&
                   rd2->getIdentifier() && rd2->getName() == "nothrow_t";
        }
        return false;
    }

    bool is_standard_global_operator_delete(const FunctionDecl* op_del) const {
        if (!op_del || isa<CXXMethodDecl>(op_del)) return false;
        if (!op_del->getDeclContext()->getRedeclContext()->isTranslationUnit()) return false;
        if (is_user_declared_or_defined_global_alloc(op_del)) {
            return false;
        }
        if (op_del->isReplaceableGlobalAllocationFunction()) {
            const OverloadedOperatorKind ook = op_del->getOverloadedOperator();
            if (ook == OO_Delete && tu_has_replacement_global_delete) return false;
            if (ook == OO_Array_Delete &&
                (tu_has_replacement_global_delete || tu_has_replacement_global_array_delete)) {
                return false;
            }
        }
        if (op_del->isImplicit()) return true;
        if (!context.getSourceManager().isInSystemHeader(
                context.getSourceManager().getExpansionLoc(op_del->getLocation()))) {
            return false;
        }
        const unsigned nparams = op_del->getNumParams();
        if (nparams == 0) return false;
        const QualType p0 = op_del->getParamDecl(0)->getType().getCanonicalType();
        if (!p0->isVoidPointerType()) return false;
        if (nparams == 1) return true;

        auto is_size_t_param = [&](QualType qt) -> bool {
            return qt.getCanonicalType().getUnqualifiedType() ==
                   context.getSizeType().getCanonicalType().getUnqualifiedType();
        };
        auto is_align_val_param = [](QualType qt) -> bool {
            const QualType nr = qt.getNonReferenceType();
            const auto* ed = nr->getAsEnumDecl();
            return ed && ed->isInStdNamespace() && ed->getIdentifier() &&
                   ed->getName() == "align_val_t";
        };
        auto is_nothrow_param = [](QualType qt) -> bool {
            const QualType nr = qt.getNonReferenceType();
            const auto* rd = nr->getAsCXXRecordDecl();
            return rd && rd->isInStdNamespace() && rd->getIdentifier() &&
                   rd->getName() == "nothrow_t";
        };

        if (nparams == 2) {
            const QualType p1 = op_del->getParamDecl(1)->getType();
            return is_size_t_param(p1) || is_align_val_param(p1) || is_nothrow_param(p1) ||
                   p1.getCanonicalType()->isVoidPointerType();
        }
        if (nparams == 3) {
            const QualType p1 = op_del->getParamDecl(1)->getType();
            const QualType p2 = op_del->getParamDecl(2)->getType();
            return (is_size_t_param(p1) && is_align_val_param(p2)) ||
                   (is_align_val_param(p1) && is_nothrow_param(p2));
        }
        return false;
    }

    std::optional<OptPlaceKey> extract_custom_opt_receiver_place(const Expr* raw_obj,
                                                                 const OptCfgState& st) {
        const Expr* obj = unwrap_place_identity(raw_obj);
        if (!obj) return std::nullopt;
        if (obj->getType()->isPointerType()) {
            if (auto pk = extract_deref_place(obj, 0, /*allow_ptr_deref=*/true, st, 0)) {
                return pk;
            }
        }
        if (const Expr* addr_target = unwrap_addr_of_expr(obj)) {
            obj = unwrap_place_identity(addr_target);
            if (!obj) return std::nullopt;
        }
        if (is_this_object_expr(obj)) {
            return OptPlaceKey(nullptr);
        }
        if (auto pk = extract_opt_place(obj, true, st)) {
            return pk;
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(obj)) {
            if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                return st.resolve_place(OptPlaceKey(vd));
            }
        }
        return std::nullopt;
    }

    void mark_custom_opt_external_backed_place(const Expr* raw_obj, OptCfgState& st) {
        if (auto pk = extract_custom_opt_receiver_place(raw_obj, st)) {
            st.escaped_places.insert(*pk);
            st.external_backed_places.insert(*pk);
        }
    }

    static bool is_plain_local_non_ref_write_target(const Expr* lhs, const OptCfgState& st) {
        lhs = unwrap_place_identity(lhs);
        if (!lhs) return false;
        if (const auto* dre = dyn_cast<DeclRefExpr>(lhs)) {
            const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
            if (!vd || !vd->hasLocalStorage() || vd->isStaticLocal() ||
                vd->getTLSKind() != VarDecl::TLS_None) {
                return false;
            }
            if (vd->getType()->isReferenceType()) return false;
            const ValueDecl* canon = canonical_value_decl(vd);
            if (canon && st.is_by_ref_capture_base(canon)) return false;
            return true;
        }
        return false;
    }

    static void maybe_invalidate_external_backed_for_write(const Expr* lhs, OptCfgState& st) {
        if (st.external_backed_places.empty()) return;
        if (!is_plain_local_non_ref_write_target(lhs, st)) {
            st.invalidate_external_backed_places();
        }
    }

    void maybe_invalidate_external_backed_for_mutated_obj(const Expr* raw_obj, OptCfgState& st) {
        if (st.external_backed_places.empty()) return;
        if (!is_plain_local_non_ref_write_target(raw_obj, st)) {
            st.invalidate_external_backed_places();
            return;
        }
        if (auto pk = extract_opt_place(raw_obj, true, st)) {
            if (st.escaped_places.count(*pk)) {
                st.invalidate_external_backed_places();
            }
        }
    }

    bool invalidate_custom_opt_observer_receiver(const Expr* raw_obj,
                                                 const CXXMethodDecl* md,
                                                 QualType eff_obj_ty,
                                                 OptCfgState& st,
                                                 bool track_external_read = false) {
        bool reads_external = false;
        const CustomOptObserverMutation mut = classify_custom_opt_observer_mutation(
            md, eff_obj_ty, track_external_read ? &reads_external : nullptr);
        if (mut == CustomOptObserverMutation::None) {
            if (track_external_read && reads_external) {
                mark_custom_opt_external_backed_place(raw_obj, st);
            }
            return false;
        }
        if (mut == CustomOptObserverMutation::FullReceiver) {
            invalidate_receiver_object(raw_obj, st);
            record_escaped_receiver(raw_obj, st, /*mutable_only=*/false);
            return true;
        }
        // ConstMutable or ExternalState: const observer may mutate the
        // receiver's own engagement (via mutable/non-const pointer/reference
        // members or external state backing a proxy) without invalidating
        // non-mutable sibling subfields.
        std::optional<OptPlaceKey> root_pk = extract_custom_opt_receiver_place(raw_obj, st);
        if (root_pk) {
            st.set_place(*root_pk, EngageState::MaybeEmpty);
            st.escaped_places.insert(*root_pk);
            if (mut == CustomOptObserverMutation::ConstMutable) {
                invalidate_mutable_receiver_fields(raw_obj, st);
                record_escaped_receiver(raw_obj, st, /*mutable_only=*/true);
            }
        } else {
            invalidate_receiver_object(raw_obj, st);
            if (mut == CustomOptObserverMutation::ConstMutable) {
                record_escaped_receiver(raw_obj, st, /*mutable_only=*/true);
            }
        }
        return true;
    }

    void invalidate_custom_opt_receiver_subfields(const Expr* raw_obj,
                                                  bool const_only,
                                                  OptCfgState& st) {
        if (const_only) {
            invalidate_mutable_receiver_fields(raw_obj, st);
            record_escaped_receiver(raw_obj, st, /*mutable_only=*/true);
            return;
        }
        const Expr* obj = unwrap_place_identity(raw_obj);
        if (!obj) return;
        std::optional<OptPlaceKey> root_pk = extract_custom_opt_receiver_place(raw_obj, st);
        if (!root_pk) return;
        llvm::SmallVector<OptPlaceKey, 4> to_invalidate;
        for (const auto& entry : st.places) {
            const OptPlaceKey& pk = entry.first;
            if (root_pk->is_strict_prefix_of(pk)) {
                to_invalidate.push_back(pk);
            }
        }
        for (const OptPlaceKey& pk : to_invalidate) {
            st.set_place(pk, EngageState::MaybeEmpty);
        }
        QualType obj_ty = obj->getType().getNonReferenceType();
        if (obj_ty->isPointerType()) obj_ty = obj_ty->getPointeeType();
        if (const RecordDecl* rd = obj_ty->getAsRecordDecl()) {
            record_escaped_opt_fields_of_record(*root_pk, rd, st, 0,
                                                /*mutable_only=*/false,
                                                /*include_root=*/false);
        }
    }

    void apply_opt_call_side_effects(const CallExpr* call, OptCfgState& st) {
        if (const auto* pde = dyn_cast_or_null<CXXPseudoDestructorExpr>(
                strip_transparent(call->getCallee()))) {
            const Expr* base = pde->getBase();
            if (pde->isArrow()) {
                invalidate_placement_target(base, st);
            } else {
                invalidate_or_escape_enclosing_custom_opts(base, st, /*invalidate_now=*/true,
                                                           /*mark_escaped=*/false);
                invalidate_receiver_object(base, st);
                invalidate_escaped_bools_in_expr(base, st);
                if (base && base->getType()->isPointerType()) {
                    invalidate_pointer_rebind(base, st);
                }
            }
            return;
        }

        if (is_std_array_get_call(call)) {
            return;
        }

        const FunctionDecl* callee = call->getDirectCallee();

        if (callee && callee->isInStdNamespace() && callee->getIdentifier()) {
            const llvm::StringRef name = callee->getName();
            if (name == "move" || name == "forward" || name == "addressof" ||
                name == "as_const") {
                return;
            }
            if ((name == "destroy_at" || name == "construct_at") && call->getNumArgs() >= 1) {
                invalidate_placement_target(call->getArg(0), st);
            }
            if (name == "cref") {
                if (call->getNumArgs() == 1) {
                    const Expr* a0 = call->getArg(0);
                    record_escaped_const_ref_mutable_fields(
                        a0, a0->getType().getNonReferenceType(), st);
                }
                return;
            }
            if (name == "ref") {
                if (call->getNumArgs() == 1 && callee->getNumParams() >= 1) {
                    const QualType param_ty = callee->getParamDecl(0)->getType();
                    if (param_ty->isLValueReferenceType()) {
                        record_escaped_ref_escape(call->getArg(0),
                                                  param_ty.getNonReferenceType(), st);
                    }
                }
                return;
            }
            if (name == "bind" || name == "bind_front" || name == "bind_back") {
                bool bind_args_may_have_side_effects = false;
                for (const Expr* arg : call->arguments()) {
                    if (arg && !isa<CXXDefaultArgExpr>(arg) &&
                        type_ops_may_have_side_effects(arg->getType())) {
                        bind_args_may_have_side_effects = true;
                        break;
                    }
                }
                if (!bind_args_may_have_side_effects) {
                    for (const Expr* arg : call->arguments()) {
                        if (const Expr* target = unwrap_addr_of_expr(arg)) {
                            handle_ptr_escape(
                                arg, target->getType().getNonReferenceType().isConstQualified(),
                                st);
                        } else if (const Expr* clean_arg = unwrap_place_identity(arg);
                                   clean_arg && clean_arg->getType()->isPointerType()) {
                            handle_ptr_escape(
                                clean_arg,
                                clean_arg->getType()->getPointeeType().isConstQualified(), st);
                        } else {
                            record_escaped_indirect_opt_fields_from_expr(arg, st);
                        }
                    }
                    return;
                }
            }
        }

        if (is_pure_const_observer_op(call, callee)) {
            return;
        }

        llvm::SmallVector<const Expr*, 8> args;
        for (const Expr* arg : call->arguments()) args.push_back(arg);

        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
            const CXXRecordDecl* rd = mcall->getRecordDecl();
            const CXXMethodDecl* md = mcall->getMethodDecl();
            const QualType recv_ty = unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
            const QualType eff_obj_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
            if (md && ((rd && is_optional_like_record(rd)) || is_optional_like_type(eff_obj_ty))) {
                const bool is_std_opt = is_std_optional_method_on_receiver(eff_obj_ty, md);
                const OverloadedOperatorKind ook = md->getOverloadedOperator();
                if ((ook == OO_Star || ook == OO_Arrow || ook == OO_Exclaim) &&
                    call->getNumArgs() == 0) {
                    if (!is_std_opt) {
                        if (invalidate_custom_opt_observer_receiver(
                                mcall->getImplicitObjectArgument(), md, eff_obj_ty, st,
                                /*track_external_read=*/(ook == OO_Exclaim))) {
                            st.invalidate_escaped_bools();
                            st.invalidate_escaped_places();
                            st.invalidate_globals();
                        }
                    }
                    return;
                }
                if (isa<CXXConversionDecl>(md) && md->getReturnType()->isBooleanType() &&
                    call->getNumArgs() == 0) {
                    if (!is_std_opt) {
                        if (invalidate_custom_opt_observer_receiver(
                                mcall->getImplicitObjectArgument(), md, eff_obj_ty, st,
                                /*track_external_read=*/true)) {
                            st.invalidate_escaped_bools();
                            st.invalidate_escaped_places();
                            st.invalidate_globals();
                        }
                    }
                    return;
                }
                if (md->getIdentifier()) {
                    const llvm::StringRef name = md->getName();
                    if ((name == "has_value" || name == "value" || name == "error") &&
                        call->getNumArgs() == 0) {
                        if (!is_std_opt) {
                            if (invalidate_custom_opt_observer_receiver(
                                    mcall->getImplicitObjectArgument(), md, eff_obj_ty, st,
                                    /*track_external_read=*/(name == "has_value"))) {
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                            }
                        }
                        return;
                    }
                    if (name == "value_or") {
                        apply_opt_forwarding_arg_effects(md, args, 0, eff_obj_ty, st,
                                                         /*record_escapes=*/true,
                                                         /*check_error_type=*/false);
                        if (!is_std_opt) {
                            if (invalidate_custom_opt_observer_receiver(
                                    mcall->getImplicitObjectArgument(), md, eff_obj_ty, st)) {
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                            }
                        }
                        return;
                    }
                }
                if (ook == OO_Equal && mcall->getNumArgs() == 1) {
                    const Expr* rhs = mcall->getArg(0);
                    const QualType lhs_ty = eff_obj_ty;
                    const QualType rhs_unwrapped = unwrap_derived_to_base_type(rhs);
                    const QualType rhs_ty =
                        !rhs_unwrapped.isNull() ? rhs_unwrapped : rhs->getType();
                    const bool is_std_opt_assign = is_std_opt;
                    maybe_invalidate_external_backed_for_mutated_obj(
                        mcall->getImplicitObjectArgument(), st);
                    invalidate_or_escape_enclosing_custom_opts(mcall->getImplicitObjectArgument(),
                                                               st, /*invalidate_now=*/true,
                                                               /*mark_escaped=*/!is_std_opt_assign);
                    if (auto pk = extract_optional_member_receiver(mcall, st)) {
                        EngageState rhs_state = EngageState::MaybeEmpty;
                        bool is_preserving_assign = false;
                        if (is_std_opt_assign) {
                            const QualType rhs_param_ty = rhs->getType();
                            if (is_std_empty_ctor_or_assign_arg(lhs_ty, rhs_param_ty)) {
                                rhs_state = EngageState::Empty;
                            } else if (is_optional_like_type(rhs_param_ty) &&
                                       is_engagement_preserving_optional_op(lhs_ty, rhs_param_ty,
                                                                            md)) {
                                rhs_state = eval_engagement(rhs, st);
                                is_preserving_assign = true;
                            } else {
                                rhs_state = EngageState::Engaged;
                            }
                        }
                        if (!is_std_opt_assign) {
                            apply_opt_arg_escapes(md, nullptr, args, /*arg_offset=*/0, st,
                                                  /*record_escapes=*/true);
                            invalidate_custom_opt_receiver_subfields(
                                mcall->getImplicitObjectArgument(), /*const_only=*/false, st);
                            st.invalidate_escaped_bools();
                            st.invalidate_escaped_places();
                            st.invalidate_globals();
                        } else if (is_preserving_assign) {
                            if (dtor_may_mutate_type(lhs_ty) ||
                                optional_payload_ops_may_have_side_effects(lhs_ty) ||
                                optional_payload_ops_may_have_side_effects(rhs_ty) ||
                                optional_preserving_conversion_may_have_side_effects(lhs_ty,
                                                                                     rhs_ty)) {
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                            }
                        } else {
                            apply_opt_forwarding_arg_effects(md, args, /*arg_offset=*/0, lhs_ty, st,
                                                             /*record_escapes=*/true);
                            if (dtor_may_mutate_type(lhs_ty)) {
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                            }
                        }
                        st.set_place(*pk, rhs_state);
                        return;
                    } else {
                        invalidate_receiver_object(mcall->getImplicitObjectArgument(), st);
                        st.invalidate_escaped_places();
                    }
                }
                if (auto pk = extract_optional_member_receiver(mcall, st)) {
                    if (md->getIdentifier()) {
                        const llvm::StringRef name = md->getName();
                        if (name == "reset") {
                            maybe_invalidate_external_backed_for_mutated_obj(
                                mcall->getImplicitObjectArgument(), st);
                            invalidate_or_escape_enclosing_custom_opts(
                                mcall->getImplicitObjectArgument(), st, /*invalidate_now=*/true,
                                /*mark_escaped=*/!is_std_opt);
                            if (!is_std_opt) {
                                apply_opt_arg_escapes(md, nullptr, args, 0, st,
                                                      /*record_escapes=*/true);
                                invalidate_custom_opt_receiver_subfields(
                                    mcall->getImplicitObjectArgument(), md->isConst(), st);
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                                st.set_place(*pk, EngageState::MaybeEmpty);
                                return;
                            }
                            if (dtor_may_mutate_type(eff_obj_ty)) {
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                            }
                            st.set_place(*pk, EngageState::Empty);
                            return;
                        }
                        if (name == "emplace") {
                            maybe_invalidate_external_backed_for_mutated_obj(
                                mcall->getImplicitObjectArgument(), st);
                            invalidate_or_escape_enclosing_custom_opts(
                                mcall->getImplicitObjectArgument(), st, /*invalidate_now=*/true,
                                /*mark_escaped=*/!is_std_opt);
                            if (!is_std_opt) {
                                apply_opt_arg_escapes(md, nullptr, args, 0, st,
                                                      /*record_escapes=*/true);
                                invalidate_custom_opt_receiver_subfields(
                                    mcall->getImplicitObjectArgument(), md->isConst(), st);
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                                st.set_place(*pk, EngageState::MaybeEmpty);
                                return;
                            }
                            apply_opt_forwarding_arg_effects(md, args, 0, eff_obj_ty, st,
                                                             /*record_escapes=*/true);
                            if (dtor_may_mutate_type(eff_obj_ty)) {
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                            }
                            st.set_place(*pk, EngageState::Engaged);
                            return;
                        }
                        if (name == "swap") {
                            maybe_invalidate_external_backed_for_mutated_obj(
                                mcall->getImplicitObjectArgument(), st);
                            if (call->getNumArgs() == 1) {
                                maybe_invalidate_external_backed_for_mutated_obj(call->getArg(0),
                                                                                 st);
                            }
                            invalidate_or_escape_enclosing_custom_opts(
                                mcall->getImplicitObjectArgument(), st, /*invalidate_now=*/true,
                                /*mark_escaped=*/!is_std_opt);
                            apply_opt_arg_escapes(md, nullptr, args, 0, st,
                                                  /*record_escapes=*/!is_std_opt);
                            if (!is_std_opt) {
                                invalidate_custom_opt_receiver_subfields(
                                    mcall->getImplicitObjectArgument(), md->isConst(), st);
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                            } else if (optional_payload_swap_may_have_side_effects(eff_obj_ty)) {
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                            }
                            st.set_place(*pk, EngageState::MaybeEmpty);
                            if (call->getNumArgs() == 1) {
                                if (auto other = extract_opt_place(call->getArg(0), true, st)) {
                                    st.set_place(*other, EngageState::MaybeEmpty);
                                }
                            }
                            return;
                        }
                    }
                } else if (is_std_opt && md->getIdentifier() && md->getName() == "reset" &&
                           mcall->getNumArgs() == 0) {
                    const Expr* recv = mcall->getImplicitObjectArgument();
                    maybe_invalidate_external_backed_for_mutated_obj(recv, st);
                    invalidate_or_escape_enclosing_custom_opts(recv, st, /*invalidate_now=*/true,
                                                               /*mark_escaped=*/false);
                    if (invalidate_receiver_object(recv, st)) {
                        if (dtor_may_mutate_type(eff_obj_ty)) {
                            st.invalidate_escaped_bools();
                            st.invalidate_escaped_places();
                            st.invalidate_globals();
                        }
                        return;
                    }
                }
            }
            if (rd && md && is_std_pure_const_observer(rd, md, args)) {
                if (is_std_container_mutable_handle_call(mcall)) {
                    const Expr* recv = mcall->getImplicitObjectArgument();
                    invalidate_or_escape_enclosing_custom_opts(recv, st, /*invalidate_now=*/false,
                                                               /*mark_escaped=*/true);
                    if (is_std_array_type(eff_obj_ty)) {
                        const QualType elem_ty = get_std_array_elem_type(eff_obj_ty);
                        if (elem_ty.isNull() || !elem_ty.isConstQualified() ||
                            record_has_const_mutable_state(elem_ty)) {
                            if (auto pk = extract_optional_member_receiver(mcall, st)) {
                                st.escaped_places.insert(*pk);
                            } else {
                                record_escaped_opt_places(recv, st);
                            }
                        }
                    }
                }
                return;
            }
            if (rd && md && is_std_benign_scalar_container_mutator(rd, md, args)) {
                maybe_invalidate_external_backed_for_mutated_obj(
                    mcall->getImplicitObjectArgument(), st);
                invalidate_or_escape_enclosing_custom_opts(mcall->getImplicitObjectArgument(), st,
                                                           /*invalidate_now=*/true,
                                                           /*mark_escaped=*/false);
                invalidate_receiver_object(mcall->getImplicitObjectArgument(), st);
                return;
            }
            if (md) {
                const Expr* recv = mcall->getImplicitObjectArgument();
                if (isa<CXXDestructorDecl>(md) && recv && recv->getType()->isPointerType()) {
                    invalidate_placement_target(recv, st);
                } else if (!md->isConst()) {
                    const bool is_benign_default_assign =
                        (md->isCopyAssignmentOperator() || md->isMoveAssignmentOperator()) &&
                        !md->isUserProvided() && !type_ops_may_have_side_effects(eff_obj_ty);
                    const bool is_std_opt_method =
                        is_std_optional_method_on_receiver(eff_obj_ty, md);
                    invalidate_or_escape_enclosing_custom_opts(
                        recv, st, /*invalidate_now=*/true,
                        /*mark_escaped=*/!is_benign_default_assign && !is_std_opt_method);
                    invalidate_receiver_object(recv, st);
                    if (!is_benign_default_assign && !is_std_opt_method) {
                        record_escaped_receiver(recv, st, /*mutable_only=*/false);
                    }
                } else {
                    invalidate_or_escape_enclosing_custom_opts(recv, st, /*invalidate_now=*/true,
                                                               /*mark_escaped=*/true,
                                                               /*mutable_only=*/true);
                    if (is_optional_like_type(eff_obj_ty) &&
                        !is_std_optional_method_on_receiver(eff_obj_ty, md)) {
                        invalidate_custom_opt_observer_receiver(recv, md, eff_obj_ty, st);
                    }
                    invalidate_mutable_receiver_fields(recv, st);
                    record_escaped_receiver(recv, st, /*mutable_only=*/true);
                }
            }
        }

        if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(call)) {
            const OverloadedOperatorKind ook = ocall->getOperator();
            if ((ook == OO_Star || ook == OO_Arrow || ook == OO_Exclaim) &&
                ocall->getNumArgs() == 1) {
                const QualType recv_ty = unwrap_call_receiver_type(ocall->getArg(0));
                const QualType eff_recv_ty =
                    !recv_ty.isNull() ? recv_ty : ocall->getArg(0)->getType();
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                    md && (is_optional_like_record(md->getParent()) ||
                           is_optional_like_type(eff_recv_ty))) {
                    const bool is_std_opt_op = is_std_optional_method_on_receiver(eff_recv_ty, md);
                    if (!is_std_opt_op) {
                        if (invalidate_custom_opt_observer_receiver(
                                ocall->getArg(0), md, eff_recv_ty, st,
                                /*track_external_read=*/(ook == OO_Exclaim))) {
                            st.invalidate_escaped_bools();
                            st.invalidate_escaped_places();
                            st.invalidate_globals();
                        }
                    }
                    return;
                }
                if (callee && !isa<CXXMethodDecl>(callee) &&
                    is_optional_like_type(eff_recv_ty) &&
                    !is_std_optional_or_expected_type(eff_recv_ty)) {
                    const FunctionDecl* def_fn = nullptr;
                    bool readonly_free = false;
                    if (callee->hasBody(def_fn) && def_fn && def_fn->getBody()) {
                        llvm::SmallPtrSet<const FunctionDecl*, 8> visited;
                        visited.insert(def_fn->getCanonicalDecl());
                        readonly_free = is_strictly_readonly_custom_opt_observer_body(
                            def_fn->getBody(), 0, 0, visited);
                    }
                    if (!readonly_free) {
                        const bool param_non_const_ref =
                            callee->getNumParams() >= 1 &&
                            callee->getParamDecl(0)->getType()->isReferenceType() &&
                            !callee->getParamDecl(0)
                                 ->getType()
                                 .getNonReferenceType()
                                 .isConstQualified();
                        if (param_non_const_ref) {
                            invalidate_receiver_object(ocall->getArg(0), st);
                            record_escaped_receiver(ocall->getArg(0), st, /*mutable_only=*/false);
                        } else {
                            if (auto pk = extract_opt_place(ocall->getArg(0), true, st)) {
                                st.set_place(*pk, EngageState::MaybeEmpty);
                                st.escaped_places.insert(*pk);
                            } else {
                                invalidate_receiver_object(ocall->getArg(0), st);
                            }
                            invalidate_mutable_receiver_fields(ocall->getArg(0), st);
                            record_escaped_receiver(ocall->getArg(0), st, /*mutable_only=*/true);
                        }
                        st.invalidate_escaped_bools();
                        st.invalidate_escaped_places();
                        st.invalidate_globals();
                    }
                    return;
                }
            }
            if (ook == OO_Equal && ocall->getNumArgs() == 2) {
                const Expr* lhs = ocall->getArg(0);
                const Expr* rhs = ocall->getArg(1);
                const QualType lhs_recv_ty = unwrap_call_receiver_type(lhs);
                const QualType lhs_ty = !lhs_recv_ty.isNull() ? lhs_recv_ty : lhs->getType();
                const QualType rhs_unwrapped = unwrap_derived_to_base_type(rhs);
                const QualType rhs_ty = !rhs_unwrapped.isNull() ? rhs_unwrapped : rhs->getType();
                if (is_optional_like_type(lhs_ty)) {
                    const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                    const bool is_std_opt_assign = is_std_optional_method_on_receiver(lhs_ty, md);
                    maybe_invalidate_external_backed_for_mutated_obj(lhs, st);
                    invalidate_or_escape_enclosing_custom_opts(lhs, st, /*invalidate_now=*/true,
                                                               /*mark_escaped=*/!is_std_opt_assign);
                    if (auto pk = extract_opt_place(lhs, true, st)) {
                        EngageState rhs_state = EngageState::MaybeEmpty;
                        bool is_preserving_assign = false;
                        if (is_std_opt_assign) {
                            const QualType rhs_param_ty = rhs->getType();
                            if (is_std_empty_ctor_or_assign_arg(lhs_ty, rhs_param_ty)) {
                                rhs_state = EngageState::Empty;
                            } else if (is_optional_like_type(rhs_param_ty) &&
                                       is_engagement_preserving_optional_op(lhs_ty, rhs_param_ty,
                                                                            md)) {
                                rhs_state = eval_engagement(rhs, st);
                                is_preserving_assign = true;
                            } else {
                                rhs_state = EngageState::Engaged;
                            }
                        }
                        if (!is_std_opt_assign) {
                            apply_opt_arg_escapes(callee, nullptr, args, /*arg_offset=*/1, st,
                                                  /*record_escapes=*/true);
                            invalidate_custom_opt_receiver_subfields(lhs, /*const_only=*/false, st);
                            st.invalidate_escaped_bools();
                            st.invalidate_escaped_places();
                            st.invalidate_globals();
                        } else if (is_preserving_assign) {
                            if (dtor_may_mutate_type(lhs_ty) ||
                                optional_payload_ops_may_have_side_effects(lhs_ty) ||
                                optional_payload_ops_may_have_side_effects(rhs_ty) ||
                                optional_preserving_conversion_may_have_side_effects(lhs_ty,
                                                                                     rhs_ty)) {
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                            }
                        } else {
                            apply_opt_forwarding_arg_effects(callee, args, /*arg_offset=*/1, lhs_ty,
                                                             st, /*record_escapes=*/true);
                            if (dtor_may_mutate_type(lhs_ty)) {
                                st.invalidate_escaped_bools();
                                st.invalidate_escaped_places();
                                st.invalidate_globals();
                            }
                        }
                        st.set_place(*pk, rhs_state);
                        return;
                    } else {
                        invalidate_receiver_object(lhs, st);
                    }
                }
            }
            if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                md && ocall->getNumArgs() >= 1) {
                const Expr* recv = ocall->getArg(0);
                const QualType recv_ty = unwrap_call_receiver_type(recv);
                const QualType eff_recv_ty = !recv_ty.isNull() ? recv_ty : recv->getType();
                if (!is_std_optional_method_on_receiver(eff_recv_ty, md)) {
                    if (!md->isConst()) {
                        const bool is_benign_default_assign =
                            (md->isCopyAssignmentOperator() || md->isMoveAssignmentOperator()) &&
                            !md->isUserProvided() &&
                            !type_ops_may_have_side_effects(recv->getType());
                        invalidate_or_escape_enclosing_custom_opts(
                            recv, st, /*invalidate_now=*/true,
                            /*mark_escaped=*/!is_benign_default_assign);
                        invalidate_receiver_object(recv, st);
                        if (!is_benign_default_assign) {
                            record_escaped_receiver(recv, st, /*mutable_only=*/false);
                        }
                        if ((md->isCopyAssignmentOperator() || md->isMoveAssignmentOperator()) &&
                            ocall->getNumArgs() >= 2) {
                            record_escaped_indirect_opt_fields_from_expr(ocall->getArg(1), st);
                        }
                    } else {
                        invalidate_or_escape_enclosing_custom_opts(recv, st,
                                                                   /*invalidate_now=*/true,
                                                                   /*mark_escaped=*/true,
                                                                   /*mutable_only=*/true);
                        if (is_optional_like_type(eff_recv_ty)) {
                            invalidate_custom_opt_observer_receiver(recv, md, eff_recv_ty, st);
                        }
                        invalidate_mutable_receiver_fields(recv, st);
                        record_escaped_receiver(recv, st, /*mutable_only=*/true);
                    }
                }
            }
        }

        unsigned arg_offset = 0;
        if (isa<CXXOperatorCallExpr>(call) && callee && isa<CXXMethodDecl>(callee)) {
            arg_offset = 1;
        }
        const FunctionProtoType* proto = nullptr;
        if (!callee && call->getCallee()) {
            QualType ct = call->getCallee()->getType().getCanonicalType();
            if (ct->isPointerType()) ct = ct->getPointeeType().getCanonicalType();
            proto = dyn_cast<FunctionProtoType>(ct.getTypePtr());
        }
        auto is_trusted_std_swap_callee = [&](const FunctionDecl* fn) -> bool {
            if (!fn || !fn->isInStdNamespace() || !fn->getIdentifier() ||
                fn->getName() != "swap") {
                return false;
            }
            if (!is_system_header_loc(fn->getLocation())) return false;
            for (const FunctionDecl* rd : fn->redecls()) {
                if (rd && !is_system_header_loc(rd->getLocation())) return false;
            }
            if (const FunctionTemplateDecl* ftd = fn->getPrimaryTemplate();
                ftd && !is_system_header_loc(ftd->getLocation())) {
                return false;
            }
            const FunctionDecl* def_fn = nullptr;
            if (fn->hasBody(def_fn) && def_fn && !is_system_header_loc(def_fn->getLocation())) {
                return false;
            }
            return true;
        };
        const bool is_benign_std_swap =
            is_trusted_std_swap_callee(callee) && args.size() == 2 &&
            !type_swap_may_have_side_effects(args[0]->getType()) &&
            !type_swap_may_have_side_effects(args[1]->getType());
        apply_opt_arg_escapes(callee, proto, args, arg_offset, st,
                              /*record_escapes=*/!is_benign_std_swap);

        // Non-exempt calls (including user-defined const member functions) can still mutate
        // previously escaped objects/bools and globals through stored references or pointers.
        if (!is_benign_std_swap) {
            st.invalidate_escaped_bools();
            st.invalidate_escaped_places();
            st.invalidate_globals();
        } else {
            maybe_invalidate_external_backed_for_mutated_obj(args[0], st);
            maybe_invalidate_external_backed_for_mutated_obj(args[1], st);
        }
    }

    void invalidate_pointer_rebind(const Expr* e, OptCfgState& st) {
        if (!e) return;
        std::optional<OptPlaceKey> pk = extract_opt_place(e, false, st);
        if (pk) {
            st.rebind_pointer_place(*pk);
        }
        const Expr* clean = unwrap_place_identity(e);
        if (!clean || !clean->getType()->isPointerType()) return;
        bool is_indirect_ptr_write = false;
        if (const auto* uo = dyn_cast<UnaryOperator>(clean);
            uo && uo->getOpcode() == UO_Deref) {
            is_indirect_ptr_write = true;
        } else if (const auto* ase = dyn_cast<ArraySubscriptExpr>(clean)) {
            const Expr* raw_base = strip_place_casts(ase->getBase());
            const Expr* decayed = unwrap_array_decay(raw_base);
            if (!decayed && !(raw_base && raw_base->getType().getNonReferenceType()->isArrayType())) {
                is_indirect_ptr_write = true;
            } else if (pk && (st.is_external_place(*pk) || st.is_place_escaped(*pk))) {
                is_indirect_ptr_write = true;
            }
        } else if ((isa<CXXOperatorCallExpr>(clean) &&
                    is_std_array_subscript_call(cast<CXXOperatorCallExpr>(clean))) ||
                   (isa<CXXMemberCallExpr>(clean) &&
                    is_std_array_elem_member_call(cast<CXXMemberCallExpr>(clean))) ||
                   (isa<CallExpr>(clean) && is_std_array_get_call(cast<CallExpr>(clean)))) {
            if (!pk || st.is_external_place(*pk) || st.is_place_escaped(*pk)) {
                is_indirect_ptr_write = true;
            }
        }
        if (is_indirect_ptr_write) {
            const QualType pty = clean->getType()->getPointeeType();
            if (is_optional_like_type(pty) || pty->getAsRecordDecl()) {
                st.invalidate_escaped_places();
                st.invalidate_untracked_refs();
            }
        }
    }

    bool dtor_may_mutate_type(QualType qt, unsigned depth = 0) {
        if (qt.isNull() || depth > 8) return true;
        qt = context.getBaseElementType(qt.getNonReferenceType());
        if (qt.isNull()) return false;
        const CXXRecordDecl* rd = qt->getAsCXXRecordDecl();
        if (!rd) return false;
        return dtor_may_mutate_record(rd, depth + 1);
    }

    bool dtor_may_mutate_record(const CXXRecordDecl* rd, unsigned depth = 0) {
        if (!rd) return false;
        const CXXRecordDecl* def = rd->getDefinition();
        if (!def || !def->isCompleteDefinition() || def->isInvalidDecl()) return true;
        if (def->hasTrivialDestructor()) return false;
        if (depth == 0) {
            const auto it = mutating_dtor_cache.find(def);
            if (it != mutating_dtor_cache.end()) return it->second;
        }
        if (depth > 8) return true;

        auto finish = [&](bool result) {
            if (depth == 0) mutating_dtor_cache[def] = result;
            return result;
        };

        const CXXDestructorDecl* dtor = def->getDestructor();
        if (dtor && dtor->isVirtual()) return finish(true);

        if (is_in_std_subnamespace(def, "__detail") && def->getIdentifier()) {
            const llvm::StringRef dname = def->getName();
            if (dname == "_Local_iterator" || dname == "_Local_const_iterator" ||
                dname == "_Local_iterator_base") {
                const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def);
                const unsigned cache_idx = (dname == "_Local_iterator_base") ? 6 : 7;
                if (spec) {
                    const TemplateArgumentList& targs = spec->getTemplateArgs();
                    if (targs.size() > cache_idx &&
                        targs[3].getKind() == TemplateArgument::Type &&
                        targs[cache_idx].getKind() == TemplateArgument::Integral) {
                        if (targs[cache_idx].getAsIntegral().getBoolValue()) {
                            return finish(false);
                        }
                        return finish(dtor_may_mutate_type(targs[3].getAsType(), depth + 1));
                    }
                }
                return finish(true);
            }
        }

        if (def->isInStdNamespace() && def->getIdentifier()) {
            const llvm::StringRef name = def->getName();
            if (name == "function" || name == "move_only_function" ||
                name == "copyable_function") {
                return finish(true);
            }
            if (name == "allocator" || name == "default_delete" || name == "basic_string_view" ||
                name == "span" || name == "reference_wrapper" || name == "bitset" ||
                name == "error_code" || name == "error_condition" || name == "initializer_list") {
                if (is_std_non_user_specialized(def)) {
                    return finish(false);
                }
            }
            if (name == "basic_string") {
                if (tu_has_replacement_global_delete) return finish(true);
                return finish(!has_std_string_default_traits_and_allocator(def));
            } else if (name == "optional" || name == "expected" || name == "unexpected" ||
                       name == "variant" || name == "tuple" || name == "pair" || name == "array") {
                if (is_std_non_user_specialized(def)) {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                        for (const TemplateArgument& targ : spec->getTemplateArgs().asArray()) {
                            if (targ.getKind() == TemplateArgument::Type) {
                                if (dtor_may_mutate_type(targ.getAsType(), depth + 1)) {
                                    return finish(true);
                                }
                            } else if (targ.getKind() == TemplateArgument::Pack) {
                                for (const TemplateArgument& pt : targ.pack_elements()) {
                                    if (pt.getKind() == TemplateArgument::Type &&
                                        dtor_may_mutate_type(pt.getAsType(), depth + 1)) {
                                        return finish(true);
                                    }
                                }
                            }
                        }
                        return finish(false);
                    }
                }
            } else if (name == "vector" || name == "deque" || name == "list" ||
                       name == "forward_list" || name == "set" || name == "multiset" ||
                       name == "map" || name == "multimap" || name == "unordered_set" ||
                       name == "unordered_multiset" || name == "unordered_map" ||
                       name == "unordered_multimap") {
                if (tu_has_replacement_global_delete) return finish(true);
                if (is_std_non_user_specialized(def)) {
                    if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(def)) {
                        const TemplateArgumentList& targs = spec->getTemplateArgs();
                        if (targs.size() >= 2) {
                            const TemplateArgument& last = targs[targs.size() - 1];
                            if (last.getKind() == TemplateArgument::Type &&
                                is_std_allocator_type(last.getAsType())) {
                                for (unsigned i = 0; i + 1 < targs.size(); ++i) {
                                    if (targs[i].getKind() == TemplateArgument::Type &&
                                        dtor_may_mutate_type(targs[i].getAsType(), depth + 1)) {
                                        return finish(true);
                                    }
                                }
                                return finish(false);
                            }
                        }
                    }
                }
            }
        }

        if (dtor && dtor->isUserProvided()) return finish(true);

        for (const CXXBaseSpecifier& base : def->bases()) {
            if (dtor_may_mutate_type(base.getType(), depth + 1)) return finish(true);
        }
        for (const FieldDecl* fd : def->fields()) {
            if (fd->getType()->isReferenceType()) continue;
            if (dtor_may_mutate_type(fd->getType(), depth + 1)) return finish(true);
        }
        return finish(false);
    }

    const CXXRecordDecl* get_destroyed_record(const CFGImplicitDtor& dtor_elem) {
        QualType ty;
        if (const auto auto_dtor = dtor_elem.getAs<CFGAutomaticObjDtor>()) {
            if (const VarDecl* vd = auto_dtor->getVarDecl()) {
                ty = vd->getType();
            }
        } else if (const auto temp_dtor = dtor_elem.getAs<CFGTemporaryDtor>()) {
            if (const CXXBindTemporaryExpr* bte = temp_dtor->getBindTemporaryExpr()) {
                ty = bte->getType();
            }
        } else if (const auto del_dtor = dtor_elem.getAs<CFGDeleteDtor>()) {
            return del_dtor->getCXXRecordDecl();
        } else if (const auto base_dtor = dtor_elem.getAs<CFGBaseDtor>()) {
            if (const CXXBaseSpecifier* bs = base_dtor->getBaseSpecifier()) {
                ty = bs->getType();
            }
        } else if (const auto mem_dtor = dtor_elem.getAs<CFGMemberDtor>()) {
            if (const FieldDecl* fd = mem_dtor->getFieldDecl()) {
                ty = fd->getType();
            }
        }
        if (ty.isNull()) return nullptr;
        ty = context.getBaseElementType(ty.getNonReferenceType());
        if (ty.isNull()) return nullptr;
        return ty->getAsCXXRecordDecl();
    }

    void handle_opt_implicit_dtor(const CFGImplicitDtor& dtor_elem,
                                  OptCfgState& st,
                                  bool allow_when_throwing = false) {
        if (st.terminated && !allow_when_throwing) return;
        const CXXRecordDecl* rd = get_destroyed_record(dtor_elem);
        if (!rd) return;
        if (const CXXRecordDecl* def = rd->getDefinition()) {
            if (const CXXDestructorDecl* dtor = def->getDestructor(); dtor && dtor->isNoReturn()) {
                st.terminated = true;
                if (!func_decl_is_nothrow(dtor)) {
                    st.terminated_by_throw = true;
                }
                return;
            }
        }
        if (!dtor_may_mutate_record(rd)) return;
        st.invalidate_escaped_bools();
        st.invalidate_escaped_places();
        st.invalidate_globals();
    }

    void record_init_list_slot_escape(QualType slot_ty,
                                      const Expr* init,
                                      OptCfgState& st,
                                      unsigned depth) {
        if (!init || slot_ty.isNull() || depth > 16) return;
        const Expr* clean = strip_transparent(init);
        if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(clean)) {
            clean = strip_transparent(die->getExpr());
        }
        if (slot_ty->isReferenceType()) {
            record_escaped_ref_escape(clean ? clean : init, slot_ty.getNonReferenceType(), st);
        } else if (slot_ty->isPointerType()) {
            handle_ptr_escape(clean ? clean : init, slot_ty->getPointeeType().isConstQualified(),
                              st);
        } else if (const auto* sub_ile = dyn_cast_or_null<InitListExpr>(clean)) {
            record_init_list_escapes(sub_ile, st, depth + 1);
        } else if (const auto* sub_plie = dyn_cast_or_null<CXXParenListInitExpr>(clean)) {
            record_aggregate_init_escapes(sub_plie->getType(), sub_plie->getInitExprs(),
                                          sub_plie->getInitializedFieldInUnion(), st, depth + 1);
        } else {
            record_escaped_indirect_opt_fields_from_expr(clean ? clean : init, st);
        }
    }

    template <typename InitRange>
    void record_aggregate_init_escapes(QualType ty,
                                       const InitRange& inits,
                                       const FieldDecl* union_field,
                                       OptCfgState& st,
                                       unsigned depth = 0) {
        if (ty.isNull() || depth > 16 || is_std_optional_or_expected_type(ty)) return;

        if (const RecordDecl* rd = ty->getAsRecordDecl()) {
            if (!rd->isCompleteDefinition()) return;
            if (rd->isUnion()) {
                if (union_field && !inits.empty()) {
                    record_init_list_slot_escape(union_field->getType(), inits[0], st, depth + 1);
                }
                return;
            }
            unsigned idx = 0;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                for (const CXXBaseSpecifier& base : cxx_rd->bases()) {
                    if (idx >= inits.size()) break;
                    record_init_list_slot_escape(base.getType(), inits[idx++], st, depth + 1);
                }
            }
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isUnnamedBitField()) continue;
                if (idx >= inits.size()) break;
                record_init_list_slot_escape(fd->getType(), inits[idx++], st, depth + 1);
            }
        } else if (const ArrayType* at = context.getAsArrayType(ty)) {
            const QualType ety = at->getElementType();
            for (const Expr* init : inits) {
                record_init_list_slot_escape(ety, init, st, depth + 1);
            }
        }
    }

    const Type* canonical_array_elem_key(QualType qt) const {
        if (qt.isNull()) return nullptr;
        qt = qt.getNonReferenceType();
        if (qt.isNull()) return nullptr;
        Qualifiers quals;
        QualType unq = context.getUnqualifiedArrayType(qt.getCanonicalType(), quals);
        return unq.getUnqualifiedType().getTypePtr();
    }

    const llvm::SmallVector<uint64_t, 8>* get_accessed_const_indices(QualType elem_ty) const {
        if (!current_opt_accessed_indices) return nullptr;
        const Type* key = canonical_array_elem_key(elem_ty);
        if (!key) return nullptr;
        const auto it = current_opt_accessed_indices->find(key);
        if (it == current_opt_accessed_indices->end()) return nullptr;
        return &it->second;
    }

    void collect_accessed_const_indices(
        const FunctionDecl* fn,
        Stmt* body,
        const llvm::DenseSet<const Stmt*>& unevaluated_stmts,
        llvm::DenseMap<const Type*, llvm::SmallVector<uint64_t, 8>>& out) {
        llvm::DenseMap<const Type*, llvm::SmallDenseSet<uint64_t, 8>> seen;
        auto record_index = [&](QualType elem_ty, uint64_t idx) {
            if (const Type* key = canonical_array_elem_key(elem_ty)) {
                if (seen[key].insert(idx).second) {
                    out[key].push_back(idx);
                }
            }
        };

        OptCfgState seed_st;
        if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(fn)) {
            if (md->isInstance() && md->getParent()) {
                seed_st.current_this_type = context.getCanonicalTagType(md->getParent());
            }
        }

        auto record_place_indices = [&](const OptPlaceKey& pk) {
            QualType ty = pk.base ? pk.base->getType() : seed_st.current_this_type;
            const unsigned d = pk.depth();
            for (unsigned i = 0; i < d; ++i) {
                const OptPlaceStep& step = pk.steps[i];
                const QualType next_ty = step_place_type(ty, step);
                if (next_ty.isNull()) break;
                if (step.is_index() && step.index >= 0) {
                    record_index(next_ty, static_cast<uint64_t>(step.index));
                }
                ty = next_ty;
            }
        };

        auto record_deref_indices = [&](const Expr* ptr_expr, int64_t initial_offset) {
            if (!ptr_expr) return;
            if (auto pk = extract_deref_place(ptr_expr, initial_offset, /*allow_ptr_deref=*/true,
                                              seed_st, 0)) {
                record_place_indices(*pk);
                return;
            }
            const PtrOffsetSplit split = peel_ptr_offset(ptr_expr, initial_offset);
            if (!split.valid || !split.base || split.offset < 0) return;
            const Expr* raw_base =
                (split.offset == 0) ? strip_place_casts(split.base) : split.base;
            if (!raw_base) return;
            QualType elem_ty;
            if (const Expr* decayed = unwrap_array_decay(raw_base)) {
                if (const auto* at =
                        context.getAsArrayType(decayed->getType().getNonReferenceType())) {
                    elem_ty = at->getElementType();
                }
            } else if (const auto* at =
                           context.getAsArrayType(raw_base->getType().getNonReferenceType())) {
                elem_ty = at->getElementType();
            } else if (const auto* dmcall = dyn_cast<CXXMemberCallExpr>(raw_base);
                       dmcall && is_std_array_data_call(dmcall)) {
                const QualType recv_ty =
                    unwrap_call_receiver_type(dmcall->getImplicitObjectArgument());
                const QualType eff_ty = !recv_ty.isNull() ? recv_ty : dmcall->getObjectType();
                elem_ty = get_std_array_elem_type(eff_ty);
            } else {
                const QualType rty = raw_base->getType().getNonReferenceType();
                if (rty->isPointerType()) {
                    elem_ty = rty->getPointeeType();
                }
            }
            if (!elem_ty.isNull()) {
                record_index(elem_ty, static_cast<uint64_t>(split.offset));
            }
        };

        llvm::SmallVector<const Stmt*, 64> worklist;
        llvm::DenseSet<const Stmt*> visited_stmts;
        llvm::DenseSet<const BindingDecl*> visited_bindings;
        if (body) worklist.push_back(body);
        if (const auto* ctor = dyn_cast_or_null<CXXConstructorDecl>(fn)) {
            llvm::SmallVector<const Expr*, 8> ctor_inits;
            for (const CXXCtorInitializer* init : ctor->inits()) {
                if (init && init->getInit()) {
                    ctor_inits.push_back(init->getInit());
                }
            }
            for (auto it = ctor_inits.rbegin(); it != ctor_inits.rend(); ++it) {
                worklist.push_back(*it);
            }
        }

        while (!worklist.empty()) {
            const Stmt* cur = worklist.pop_back_val();
            if (!cur || unevaluated_stmts.count(cur)) continue;
            if (!visited_stmts.insert(cur).second) continue;

            if (const auto* lam = dyn_cast<LambdaExpr>(cur)) {
                llvm::SmallVector<const Expr*, 8> cap_inits;
                for (const Expr* ci : lam->capture_inits()) {
                    if (ci) cap_inits.push_back(ci);
                }
                for (auto it = cap_inits.rbegin(); it != cap_inits.rend(); ++it) {
                    worklist.push_back(*it);
                }
                continue;
            }
            if (const auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(cur)) {
                if (!is_evaluated_vla_sizeof(uett)) continue;
                if (uett->isArgumentType()) {
                    llvm::SmallVector<const Expr*, 4> vla_sizes;
                    collect_syntactic_vla_size_exprs(uett->getArgumentTypeInfo(), vla_sizes);
                    for (auto it = vla_sizes.rbegin(); it != vla_sizes.rend(); ++it) {
                        if (*it) worklist.push_back(*it);
                    }
                    continue;
                }
            } else if (isa<CXXNoexceptExpr, RequiresExpr, ExpressionTraitExpr>(cur)) {
                continue;
            }

            if (const auto* ds = dyn_cast<DeclStmt>(cur)) {
                for (const Decl* d : ds->decls()) {
                    const auto* vd = dyn_cast<VarDecl>(d);
                    if (!vd || !vd->hasInit()) continue;
                    const QualType raw_ty = vd->getType();
                    if (raw_ty->isReferenceType() && !is_materialized_temp_expr(vd->getInit())) {
                        const QualType vty = raw_ty.getNonReferenceType();
                        if (vty->isRecordType() && is_this_object_expr(vd->getInit())) {
                            seed_st.ref_aliases[canonical_value_decl(vd)] = OptPlaceKey(nullptr);
                        } else if (auto pk = extract_opt_place(vd->getInit(),
                                                               /*allow_deref=*/true, seed_st)) {
                            seed_st.ref_aliases[canonical_value_decl(vd)] = *pk;
                        }
                    }
                }
            } else if (const auto* uo = dyn_cast<UnaryOperator>(cur);
                       uo && uo->getOpcode() == UO_Deref) {
                record_deref_indices(uo->getSubExpr(), 0);
            } else if (const auto* me = dyn_cast<MemberExpr>(cur); me && me->isArrow()) {
                record_deref_indices(me->getBase(), 0);
            } else if (const auto* ase = dyn_cast<ArraySubscriptExpr>(cur)) {
                if (auto idx = extract_const_array_index(ase->getIdx())) {
                    record_deref_indices(ase->getBase(), *idx);
                }
            } else if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(cur);
                       ocall && is_std_array_subscript_call(ocall)) {
                if (auto idx = extract_const_array_index(ocall->getArg(1)); idx && *idx >= 0) {
                    const QualType elem_ty = get_std_array_elem_type(ocall->getArg(0)->getType());
                    record_index(!elem_ty.isNull() ? elem_ty : ocall->getType(),
                                 static_cast<uint64_t>(*idx));
                }
            } else if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(cur);
                       mcall && is_std_array_elem_member_call(mcall)) {
                const CXXMethodDecl* md = mcall->getMethodDecl();
                const llvm::StringRef name = md->getName();
                const QualType recv_ty =
                    unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
                const QualType eff_ty = !recv_ty.isNull() ? recv_ty : mcall->getObjectType();
                const QualType elem_ty = get_std_array_elem_type(eff_ty);
                const QualType key_ty = !elem_ty.isNull() ? elem_ty : mcall->getType();
                if (name == "at") {
                    if (auto idx = extract_const_array_index(mcall->getArg(0)); idx && *idx >= 0) {
                        record_index(key_ty, static_cast<uint64_t>(*idx));
                    }
                } else if (name == "front") {
                    record_index(key_ty, 0);
                } else if (name == "back") {
                    if (auto sz = get_std_array_size(eff_ty); sz && *sz > 0) {
                        record_index(key_ty, *sz - 1);
                    }
                }
            } else if (const auto* call = dyn_cast<CallExpr>(cur)) {
                int64_t get_idx = 0;
                if (is_std_array_get_call(call, &get_idx) && get_idx >= 0) {
                    const QualType elem_ty = get_std_array_elem_type(call->getArg(0)->getType());
                    record_index(!elem_ty.isNull() ? elem_ty : call->getType(),
                                 static_cast<uint64_t>(get_idx));
                }
            } else if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
                if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl())) {
                    if (visited_bindings.insert(bd).second) {
                        if (const Expr* binding = bd->getBinding()) {
                            worklist.push_back(binding);
                        }
                        if (const VarDecl* hv = bd->getHoldingVar()) {
                            if (const Expr* hinit = hv->getInit()) {
                                worklist.push_back(hinit);
                            }
                        }
                    }
                }
            } else if (const auto* ile = dyn_cast<InitListExpr>(cur)) {
                const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                if (sem && sem != ile) worklist.push_back(sem);
            } else if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(cur)) {
                if (dae->getExpr()) worklist.push_back(dae->getExpr());
            } else if (const auto* die = dyn_cast<CXXDefaultInitExpr>(cur)) {
                if (die->getExpr()) worklist.push_back(die->getExpr());
            } else if (const auto* ove = dyn_cast<OpaqueValueExpr>(cur)) {
                if (ove->getSourceExpr()) worklist.push_back(ove->getSourceExpr());
            }

            llvm::SmallVector<const Stmt*, 8> children;
            for (const Stmt* child : cur->children()) {
                if (child) children.push_back(child);
            }
            for (auto it = children.rbegin(); it != children.rend(); ++it) {
                worklist.push_back(*it);
            }
        }

        for (auto& entry : out) {
            std::sort(entry.second.begin(), entry.second.end());
        }
    }

    bool expr_references_var(const Expr* root, const ValueDecl* target_vd) const {
        if (!root || !target_vd) return false;
        llvm::SmallVector<const Stmt*, 32> worklist;
        llvm::DenseSet<const Stmt*> visited;
        worklist.push_back(root);
        while (!worklist.empty()) {
            const Stmt* cur = worklist.pop_back_val();
            if (!cur || !visited.insert(cur).second) continue;
            if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
                if (canonical_value_decl(dre->getDecl()) == target_vd) return true;
            } else if (const auto* ile = dyn_cast<InitListExpr>(cur)) {
                const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                if (sem && sem != ile) worklist.push_back(sem);
            } else if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(cur)) {
                if (dae->getExpr()) worklist.push_back(dae->getExpr());
            } else if (const auto* die = dyn_cast<CXXDefaultInitExpr>(cur)) {
                if (die->getExpr()) worklist.push_back(die->getExpr());
            } else if (const auto* ove = dyn_cast<OpaqueValueExpr>(cur)) {
                if (ove->getSourceExpr()) worklist.push_back(ove->getSourceExpr());
            }
            for (const Stmt* child : cur->children()) {
                if (child) worklist.push_back(child);
            }
        }
        return false;
    }

    bool is_default_element_construct_expr(const CXXConstructExpr* ctor, QualType elem_ty) const {
        if (!ctor) return false;
        const CXXConstructorDecl* cdecl = ctor->getConstructor();
        if (!cdecl || !cdecl->isDefaultConstructor()) return false;
        for (const Expr* arg : ctor->arguments()) {
            if (arg && !isa<CXXDefaultArgExpr>(arg)) return false;
        }
        const QualType base_elem = context.getBaseElementType(elem_ty.getNonReferenceType());
        if (is_std_optional_or_expected_type(base_elem)) return true;
        return !cdecl->isUserProvided();
    }

    struct AggregateInitContext {
        const ValueDecl* root_var = nullptr;
        const Expr* root_init = nullptr;
        bool is_member_init = false;
        mutable std::optional<bool> root_self_referenced;

        bool may_mutate_self(const ExtraSafetyGateVisitor& v) const {
            if (!root_self_referenced.has_value()) {
                if (is_member_init) {
                    root_self_referenced = root_init && v.expr_uses_cxx_this(root_init);
                } else {
                    root_self_referenced =
                        root_var && root_init && v.expr_references_var(root_init, root_var);
                }
            }
            return *root_self_referenced;
        }
    };

    void seed_array_elements(const OptPlaceKey& base_pk,
                             QualType elem_ty,
                             uint64_t arr_n,
                             llvm::ArrayRef<Expr*> inits,
                             const Expr* filler,
                             bool is_default_init,
                             OptCfgState& st,
                             const AggregateInitContext& init_ctx,
                             bool later_side_effect,
                             bool self_mutated_later,
                             bool only_seed_engaged,
                             unsigned depth) {
        if (arr_n == 0 || elem_ty.isNull() || base_pk.depth() >= OptPlaceKey::kMaxSteps) return;
        const auto* indices = get_accessed_const_indices(elem_ty);
        if (!indices || indices->empty()) return;

        bool any_in_bounds = false;
        for (uint64_t idx : *indices) {
            if (idx < arr_n) {
                any_in_bounds = true;
                break;
            }
        }
        if (!any_in_bounds) return;

        uint64_t highest_se_idx = 0;
        if (!later_side_effect) {
            if (is_default_init) {
                if (default_init_subobject_may_have_side_effects(elem_ty, 0)) {
                    highest_se_idx = arr_n - 1;
                }
            } else {
                if (inits.size() < arr_n) {
                    if ((filler && init_expr_may_have_side_effects(filler)) ||
                        (!filler && default_init_subobject_may_have_side_effects(elem_ty, 0))) {
                        highest_se_idx = arr_n - 1;
                    }
                }
                if (highest_se_idx == 0) {
                    for (size_t j = inits.size(); j > 0; --j) {
                        if (init_expr_may_have_side_effects(inits[j - 1])) {
                            highest_se_idx = j - 1;
                            break;
                        }
                    }
                }
            }
        }

        for (uint64_t idx : *indices) {
            if (idx >= arr_n) continue;
            auto elem_pk = base_pk.append(OptPlaceStep::make_index(static_cast<int64_t>(idx)));
            if (!elem_pk) continue;
            const bool elem_later_se = later_side_effect || (idx < highest_se_idx);
            const Expr* elem_init =
                is_default_init ? nullptr : ((idx < inits.size()) ? inits[idx] : filler);
            seed_aggregate_init_places(*elem_pk, elem_ty, elem_init, st, init_ctx, elem_later_se,
                                       self_mutated_later, only_seed_engaged, depth + 1);
        }
    }

    void seed_record_slots(const OptPlaceKey& base_pk,
                           const RecordDecl* rd,
                           llvm::ArrayRef<Expr*> inits,
                           const FieldDecl* union_field,
                           bool is_default_init,
                           OptCfgState& st,
                           const AggregateInitContext& init_ctx,
                           bool later_side_effect,
                           bool self_mutated_later,
                           bool only_seed_engaged,
                           unsigned depth) {
        if (!rd) return;
        rd = rd->getDefinition();
        if (!rd || !rd->isCompleteDefinition() || rd->isInvalidDecl()) return;
        if (rd->isUnion()) {
            if (!is_default_init && union_field && !inits.empty() &&
                !union_field->getType()->isReferenceType() &&
                base_pk.depth() < OptPlaceKey::kMaxSteps) {
                if (auto fpk = base_pk.append(
                        OptPlaceStep::make_field(canonical_field_decl(union_field)))) {
                    seed_aggregate_init_places(*fpk, union_field->getType(), inits[0], st, init_ctx,
                                               later_side_effect, self_mutated_later,
                                               only_seed_engaged, depth + 1);
                }
            }
            return;
        }

        struct Slot {
            bool is_base = false;
            QualType ty;
            const FieldDecl* fd = nullptr;
        };
        llvm::SmallVector<Slot, 8> slots;
        if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
            for (const CXXBaseSpecifier& base : cxx_rd->bases()) {
                if (base.isVirtual()) return;
                slots.push_back(Slot{true, base.getType(), nullptr});
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            if (fd->isUnnamedBitField()) continue;
            slots.push_back(Slot{false, fd->getType(), fd});
        }
        if (slots.empty()) return;

        size_t highest_se_slot = 0;
        size_t highest_self_mut_slot = 0;
        for (size_t j = slots.size(); j > 0; --j) {
            const size_t idx = j - 1;
            const Slot& slot = slots[idx];
            const Expr* sinit = (!is_default_init && idx < inits.size()) ? inits[idx] : nullptr;
            bool slot_se = false;
            bool slot_uses_this = false;
            if (sinit) {
                slot_se = init_expr_may_have_side_effects(sinit);
                if (slot_se) {
                    if (const auto* die =
                            dyn_cast_or_null<CXXDefaultInitExpr>(strip_transparent(sinit))) {
                        slot_uses_this = die->getExpr() && expr_uses_cxx_this(die->getExpr());
                    }
                }
            } else if (!slot.is_base && slot.fd && slot.fd->hasInClassInitializer()) {
                const Expr* ici = slot.fd->getInClassInitializer();
                slot_se = init_expr_may_have_side_effects(ici);
                slot_uses_this = slot_se && expr_uses_cxx_this(ici);
            } else {
                slot_se = default_init_subobject_may_have_side_effects(slot.ty, 0);
            }
            if (slot_se && highest_se_slot == 0) {
                highest_se_slot = idx;
            }
            if (slot_uses_this && highest_self_mut_slot == 0) {
                highest_self_mut_slot = idx;
            }
        }

        for (size_t i = 0; i < slots.size(); ++i) {
            const Slot& slot = slots[i];
            const bool slot_later_se = later_side_effect || (i < highest_se_slot);
            const bool slot_self_mut = self_mutated_later || (i < highest_self_mut_slot);
            const Expr* sinit = (!is_default_init && i < inits.size()) ? inits[i] : nullptr;
            if (slot.is_base) {
                seed_aggregate_init_places(base_pk, slot.ty, sinit, st, init_ctx, slot_later_se,
                                           slot_self_mut, only_seed_engaged, depth + 1);
                continue;
            }
            if (!slot.fd || slot.ty->isReferenceType()) continue;
            auto fpk = base_pk.append(OptPlaceStep::make_field(canonical_field_decl(slot.fd)));
            if (!fpk) continue;
            if (sinit) {
                seed_aggregate_init_places(*fpk, slot.ty, sinit, st, init_ctx, slot_later_se,
                                           slot_self_mut, only_seed_engaged, depth + 1);
            } else if (slot.fd->hasInClassInitializer()) {
                const Expr* ici = slot.fd->getInClassInitializer();
                if (ici && !expr_uses_cxx_this(ici)) {
                    seed_aggregate_init_places(*fpk, slot.ty, ici, st, init_ctx, slot_later_se,
                                               slot_self_mut, only_seed_engaged, depth + 1);
                }
            } else {
                seed_aggregate_init_places(*fpk, slot.ty, nullptr, st, init_ctx, slot_later_se,
                                           slot_self_mut, only_seed_engaged, depth + 1);
            }
        }
    }

    void seed_aggregate_init_places(const OptPlaceKey& base_pk,
                                    QualType ty,
                                    const Expr* init,
                                    OptCfgState& st,
                                    const AggregateInitContext& init_ctx,
                                    bool later_side_effect = false,
                                    bool self_mutated_later = false,
                                    bool only_seed_engaged = false,
                                    unsigned depth = 0) {
        if (ty.isNull() || depth > 8) return;
        ty = ty.getNonReferenceType();
        if (ty.isNull()) return;
        const Expr* clean_init = init ? strip_transparent(init) : nullptr;
        if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(clean_init)) {
            const Expr* sub = die->getExpr();
            if (!sub) return;
            const auto* cur_ctor = dyn_cast_or_null<CXXConstructorDecl>(current_opt_fn);
            const FieldDecl* fd = die->getField();
            const bool in_owning_ctor =
                cur_ctor && fd && cur_ctor->getParent() &&
                cur_ctor->getParent()->getCanonicalDecl() == fd->getParent()->getCanonicalDecl();
            if (!in_owning_ctor && expr_uses_cxx_this(sub)) {
                return;
            }
            clean_init = strip_transparent(sub);
        }

        if (is_optional_like_type(ty)) {
            EngageState elem_es = EngageState::MaybeEmpty;
            if (self_mutated_later || (later_side_effect && init_ctx.may_mutate_self(*this))) {
                elem_es = EngageState::MaybeEmpty;
            } else if (!clean_init || isa<ImplicitValueInitExpr>(clean_init)) {
                elem_es = default_construct_engagement(ty);
            } else if (later_side_effect) {
                const OptCfgState empty_state;
                elem_es = eval_engagement(clean_init, empty_state);
            } else {
                elem_es = eval_engagement(clean_init, st);
            }
            if (only_seed_engaged && elem_es != EngageState::Engaged) {
                return;
            }
            st.set_place(base_pk, elem_es, /*is_mutation=*/false);
            return;
        }

        if (const auto* cat = context.getAsConstantArrayType(ty)) {
            const QualType elem_ty = cat->getElementType();
            const uint64_t arr_n = cat->getSize().getZExtValue();
            if (!clean_init || isa<ImplicitValueInitExpr>(clean_init)) {
                seed_array_elements(base_pk, elem_ty, arr_n, {}, nullptr, /*is_default_init=*/true,
                                    st, init_ctx, later_side_effect, self_mutated_later,
                                    only_seed_engaged, depth);
            } else if (const auto* ile = dyn_cast<InitListExpr>(clean_init)) {
                const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                if (!sem) sem = ile;
                seed_array_elements(base_pk, elem_ty, arr_n, sem->inits(), sem->getArrayFiller(),
                                    /*is_default_init=*/false, st, init_ctx, later_side_effect,
                                    self_mutated_later, only_seed_engaged, depth);
            } else if (const auto* plie = dyn_cast<CXXParenListInitExpr>(clean_init)) {
                seed_array_elements(base_pk, elem_ty, arr_n, plie->getInitExprs(), nullptr,
                                    /*is_default_init=*/false, st, init_ctx, later_side_effect,
                                    self_mutated_later, only_seed_engaged, depth);
            } else if (const auto* ctor = dyn_cast<CXXConstructExpr>(clean_init)) {
                if (is_default_element_construct_expr(ctor, elem_ty)) {
                    seed_array_elements(base_pk, elem_ty, arr_n, {}, nullptr,
                                        /*is_default_init=*/true, st, init_ctx, later_side_effect,
                                        self_mutated_later, /*only_seed_engaged=*/true, depth);
                }
            }
            return;
        }

        if (is_std_array_type(ty)) {
            const QualType elem_ty = get_std_array_elem_type(ty);
            const uint64_t arr_n = get_std_array_size(ty).value_or(0);
            if (!clean_init || isa<ImplicitValueInitExpr>(clean_init)) {
                seed_array_elements(base_pk, elem_ty, arr_n, {}, nullptr, /*is_default_init=*/true,
                                    st, init_ctx, later_side_effect, self_mutated_later,
                                    only_seed_engaged, depth);
                return;
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(clean_init)) {
                const CXXConstructorDecl* cdecl = ctor->getConstructor();
                if (cdecl && cdecl->isDefaultConstructor() && !cdecl->isUserProvided()) {
                    seed_array_elements(base_pk, elem_ty, arr_n, {}, nullptr,
                                        /*is_default_init=*/true, st, init_ctx, later_side_effect,
                                        self_mutated_later, /*only_seed_engaged=*/true, depth);
                }
                return;
            }
            const Expr* inner_e = nullptr;
            if (const auto* ile = dyn_cast<InitListExpr>(clean_init)) {
                const InitListExpr* outer = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                if (!outer) outer = ile;
                if (outer->getNumInits() == 0) {
                    seed_array_elements(base_pk, elem_ty, arr_n, {}, nullptr,
                                        /*is_default_init=*/true, st, init_ctx, later_side_effect,
                                        self_mutated_later, only_seed_engaged, depth);
                    return;
                }
                if (outer->getNumInits() == 1) {
                    inner_e = strip_transparent(outer->getInit(0));
                }
            } else if (const auto* plie = dyn_cast<CXXParenListInitExpr>(clean_init)) {
                if (plie->getInitExprs().empty()) {
                    seed_array_elements(base_pk, elem_ty, arr_n, {}, nullptr,
                                        /*is_default_init=*/true, st, init_ctx, later_side_effect,
                                        self_mutated_later, only_seed_engaged, depth);
                    return;
                }
                if (plie->getInitExprs().size() == 1) {
                    inner_e = strip_transparent(plie->getInitExprs()[0]);
                }
            }
            if (!inner_e) return;
            if (const auto* inner_ile = dyn_cast<InitListExpr>(inner_e)) {
                const InitListExpr* elem_sem =
                    inner_ile->isSemanticForm() ? inner_ile : inner_ile->getSemanticForm();
                if (!elem_sem) elem_sem = inner_ile;
                seed_array_elements(base_pk, elem_ty, arr_n, elem_sem->inits(),
                                    elem_sem->getArrayFiller(), /*is_default_init=*/false, st,
                                    init_ctx, later_side_effect, self_mutated_later,
                                    only_seed_engaged, depth);
            } else if (const auto* inner_plie = dyn_cast<CXXParenListInitExpr>(inner_e)) {
                seed_array_elements(base_pk, elem_ty, arr_n, inner_plie->getInitExprs(), nullptr,
                                    /*is_default_init=*/false, st, init_ctx, later_side_effect,
                                    self_mutated_later, only_seed_engaged, depth);
            } else if (isa<ImplicitValueInitExpr>(inner_e)) {
                seed_array_elements(base_pk, elem_ty, arr_n, {}, nullptr, /*is_default_init=*/true,
                                    st, init_ctx, later_side_effect, self_mutated_later,
                                    only_seed_engaged, depth);
            } else if (const auto* inner_ctor = dyn_cast<CXXConstructExpr>(inner_e)) {
                if (is_default_element_construct_expr(inner_ctor, elem_ty)) {
                    seed_array_elements(base_pk, elem_ty, arr_n, {}, nullptr,
                                        /*is_default_init=*/true, st, init_ctx, later_side_effect,
                                        self_mutated_later, /*only_seed_engaged=*/true, depth);
                }
            }
            return;
        }

        if (const RecordDecl* rd = ty->getAsRecordDecl()) {
            if (!clean_init || isa<ImplicitValueInitExpr>(clean_init)) {
                seed_record_slots(base_pk, rd, {}, nullptr, /*is_default_init=*/true, st, init_ctx,
                                  later_side_effect, self_mutated_later, only_seed_engaged, depth);
            } else if (const auto* ile = dyn_cast<InitListExpr>(clean_init)) {
                const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                if (!sem) sem = ile;
                seed_record_slots(base_pk, rd, sem->inits(), sem->getInitializedFieldInUnion(),
                                  /*is_default_init=*/false, st, init_ctx, later_side_effect,
                                  self_mutated_later, only_seed_engaged, depth);
            } else if (const auto* plie = dyn_cast<CXXParenListInitExpr>(clean_init)) {
                seed_record_slots(base_pk, rd, plie->getInitExprs(),
                                  plie->getInitializedFieldInUnion(), /*is_default_init=*/false, st,
                                  init_ctx, later_side_effect, self_mutated_later,
                                  only_seed_engaged, depth);
            } else if (const auto* ctor = dyn_cast<CXXConstructExpr>(clean_init)) {
                const CXXConstructorDecl* cdecl = ctor->getConstructor();
                if (cdecl && cdecl->isDefaultConstructor() && !cdecl->isUserProvided()) {
                    bool all_default_args = true;
                    for (const Expr* arg : ctor->arguments()) {
                        if (arg && !isa<CXXDefaultArgExpr>(arg)) {
                            all_default_args = false;
                            break;
                        }
                    }
                    if (all_default_args) {
                        seed_record_slots(base_pk, rd, {}, nullptr, /*is_default_init=*/true, st,
                                          init_ctx, later_side_effect, self_mutated_later,
                                          /*only_seed_engaged=*/true, depth);
                    }
                }
            }
        }
    }

    void process_opt_var_decl(const VarDecl* vd,
                              OptCfgState& st,
                              bool emit_diags,
                              const llvm::DenseSet<const Stmt*>& cfg_stmts,
                              const llvm::DenseSet<const Stmt*>& unevaluated_stmts) {
        if (!vd) return;
        const Expr* init = vd->getInit();
        if (init) {
            check_and_transfer_opt(init, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
            if (st.terminated) return;
        }
        const ValueDecl* cvd = canonical_value_decl(vd);
        const QualType raw_ty = vd->getType();
        const QualType vty = raw_ty.getNonReferenceType();

        if (raw_ty->isReferenceType()) {
            if (init && !is_materialized_temp_expr(init)) {
                invalidate_or_escape_enclosing_custom_opts(
                    init, st, /*invalidate_now=*/false, /*mark_escaped=*/true,
                    /*mutable_only=*/vty.isConstQualified());
            }
            if (is_optional_like_type(vty)) {
                if (!init) {
                    st.ref_aliases.erase(cvd);
                } else if (is_materialized_temp_expr(init)) {
                    st.ref_aliases.erase(cvd);
                    st.set_place(OptPlaceKey(cvd), eval_engagement(init, st),
                                 /*is_mutation=*/false);
                } else if (auto pk = extract_opt_place(init, true, st)) {
                    st.ref_aliases[cvd] = *pk;
                    st.places.erase(OptPlaceKey(cvd));
                } else {
                    st.ref_aliases.erase(cvd);
                    record_escaped_opt_places(init, st);
                    st.set_place(OptPlaceKey(cvd), eval_engagement(init, st),
                                 /*is_mutation=*/false);
                }
            } else if (vty->isBooleanType()) {
                st.ref_aliases.erase(cvd);
                if (init && !vty.isConstQualified() && !is_materialized_temp_expr(init)) {
                    if (auto pk = extract_opt_place(init, true, st);
                        pk && !pk->has_steps() && pk->base) {
                        st.ref_aliases[cvd] = *pk;
                    } else {
                        invalidate_escaped_bools_in_expr(init, st, /*mark_escaped=*/true);
                    }
                }
            } else if ((vty->isRecordType() || vty->isPointerType() || vty->isArrayType()) &&
                       init && !is_materialized_temp_expr(init)) {
                if (vty->isRecordType() && is_this_object_expr(init)) {
                    st.ref_aliases[cvd] = OptPlaceKey(nullptr);
                } else if (auto pk = extract_opt_place(init, true, st)) {
                    st.ref_aliases[cvd] = *pk;
                } else {
                    st.ref_aliases.erase(cvd);
                    if (vty.isConstQualified()) {
                        record_escaped_const_ref_mutable_fields(init, vty, st);
                    } else if (vty->isRecordType() || vty->isArrayType()) {
                        record_escaped_opt_places(init, st);
                    } else if (vty->isPointerType()) {
                        handle_ptr_escape(init, vty->getPointeeType().isConstQualified(), st);
                    }
                }
            } else {
                st.ref_aliases.erase(cvd);
            }
        } else {
            st.ref_aliases.erase(cvd);
            if (is_optional_like_type(vty)) {
                const EngageState init_es =
                    vd->isExceptionVariable()
                        ? EngageState::MaybeEmpty
                        : (init ? eval_engagement(init, st) : default_construct_engagement(vty));
                st.set_place(OptPlaceKey(cvd), init_es, /*is_mutation=*/false);
            } else if (vty->isBooleanType()) {
                if (init) {
                    if (auto pred = extract_opt_bool_predicate(init, st)) {
                        st.bool_facts[cvd] = *pred;
                    } else {
                        st.bool_facts.erase(cvd);
                    }
                } else {
                    st.bool_facts.erase(cvd);
                }
            } else if (vty->isPointerType()) {
                st.rebind_pointer_place(OptPlaceKey(cvd));
                if (init) {
                    handle_ptr_escape(init, vty->getPointeeType().isConstQualified(), st);
                }
            } else if (context.getAsConstantArrayType(vty) || is_std_array_type(vty) ||
                       vty->isRecordType()) {
                llvm::SmallVector<OptPlaceKey, 8> stale_places;
                for (const auto& entry : st.places) {
                    if (entry.first.base == cvd) {
                        stale_places.push_back(entry.first);
                    }
                }
                for (const OptPlaceKey& pk : stale_places) {
                    st.places.erase(pk);
                }
                llvm::SmallVector<const ValueDecl*, 4> stale_bools;
                for (const auto& entry : st.bool_facts) {
                    if (entry.second.target.base == cvd) {
                        stale_bools.push_back(entry.first);
                    }
                }
                for (const ValueDecl* bv : stale_bools) {
                    st.bool_facts.erase(bv);
                }
                st.erase_expr_fact_places([&](const OptPlaceKey& t) { return t.base == cvd; });
                AggregateInitContext init_ctx{cvd, init, /*is_member_init=*/false, std::nullopt};
                seed_aggregate_init_places(OptPlaceKey(cvd), vty, init, st, init_ctx);
            }
        }

        if (const auto* dd = dyn_cast<DecompositionDecl>(vd)) {
            for (const BindingDecl* bd : dd->bindings()) {
                if (!bd) continue;
                if (const VarDecl* hv = bd->getHoldingVar()) {
                    process_opt_var_decl(hv, st, emit_diags, cfg_stmts, unevaluated_stmts);
                    if (st.terminated) return;
                }
            }
        }
    }

    void record_init_list_escapes(const InitListExpr* ile,
                                  OptCfgState& st,
                                  unsigned depth = 0) {
        if (!ile || depth > 16) return;
        const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
        if (!sem) sem = ile;
        record_aggregate_init_escapes(sem->getType(), sem->inits(),
                                      sem->getInitializedFieldInUnion(), st, depth);
    }

    void check_and_transfer_opt(const Stmt* s,
                                OptCfgState& st,
                                bool emit_diags,
                                const llvm::DenseSet<const Stmt*>& cfg_stmts,
                                const llvm::DenseSet<const Stmt*>& unevaluated_stmts,
                                bool is_root) {
        if (!s || st.terminated) return;
        if (unevaluated_stmts.count(s)) return;
        if (!is_root && cfg_stmts.count(s)) return;

        if (const auto* lam = dyn_cast<LambdaExpr>(s)) {
            for (const Expr* ci : lam->capture_inits()) {
                check_and_transfer_opt(ci, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
                if (st.terminated) return;
            }
            for (const LambdaCapture& cap : lam->captures()) {
                if (cap.capturesThis()) {
                    if (const auto* cur_md = dyn_cast_or_null<CXXMethodDecl>(current_opt_fn)) {
                        if (const CXXRecordDecl* parent = cur_md->getParent()) {
                            if (cap.getCaptureKind() == LCK_This) {
                                record_escaped_opt_fields_of_record(
                                    OptPlaceKey(nullptr), parent, st, 0,
                                    /*mutable_only=*/cur_md->isConst());
                            } else if (cap.getCaptureKind() == LCK_StarThis) {
                                record_escaped_indirect_opt_fields_of_record(
                                    OptPlaceKey(nullptr), parent, st);
                            }
                        }
                    }
                    continue;
                }
                if (!cap.capturesVariable()) continue;
                const ValueDecl* cv = cap.getCapturedVar();
                if (!cv) continue;
                if (const auto* cap_vd = dyn_cast<VarDecl>(cv);
                    cap_vd && cap_vd->isInitCapture()) {
                    const Expr* ci = cap_vd->getInit();
                    if (!ci) continue;
                    const QualType cap_ty = cap_vd->getType();
                    if (cap_ty->isLValueReferenceType()) {
                        record_escaped_ref_escape(ci, cap_ty.getNonReferenceType(), st);
                    } else if (cap_ty->isPointerType()) {
                        handle_ptr_escape(ci, cap_ty->getPointeeType().isConstQualified(), st);
                    } else if (!is_std_optional_or_expected_type(cap_ty)) {
                        record_escaped_indirect_opt_fields_from_expr(ci, st);
                    }
                    continue;
                }
                if (cap.getCaptureKind() == LCK_ByCopy) {
                    const QualType cv_ty = cv->getType().getNonReferenceType();
                    if (cv_ty->isPointerType()) {
                        const QualType pty = cv_ty->getPointeeType();
                        const ValueDecl* can_cv = canonical_value_decl(cv);
                        const OptPlaceKey resolved = st.resolve_place(OptPlaceKey(can_cv));
                        if (!pty.isConstQualified()) {
                            if (is_optional_like_type(pty)) {
                                st.escaped_places.insert(resolved);
                            } else if (const RecordDecl* rd = pty->getAsRecordDecl()) {
                                record_escaped_opt_fields_of_record(resolved, rd, st);
                            }
                        } else if (!is_std_optional_or_expected_type(pty)) {
                            if (const RecordDecl* rd = pty->getAsRecordDecl()) {
                                record_escaped_opt_fields_of_record(resolved, rd, st, 0,
                                                                    /*mutable_only=*/true);
                            }
                        }
                    } else if (!is_std_optional_or_expected_type(cv_ty)) {
                        const QualType elem_ty = context.getBaseElementType(cv_ty);
                        if (!elem_ty.isNull()) {
                            if (elem_ty->isPointerType()) {
                                const QualType pty = elem_ty->getPointeeType();
                                record_deep_indirect_opt_types(
                                    pty, st, /*seen_indirection=*/true,
                                    /*mutable_only=*/pty.isConstQualified());
                            } else if (const RecordDecl* rd = elem_ty->getAsRecordDecl()) {
                                const ValueDecl* can_cv = canonical_value_decl(cv);
                                const OptPlaceKey resolved = st.resolve_place(OptPlaceKey(can_cv));
                                record_escaped_indirect_opt_fields_of_record(resolved, rd, st);
                            }
                        }
                    }
                    continue;
                }
                if (cap.getCaptureKind() == LCK_ByRef) {
                    const QualType cv_ty = cv->getType().getNonReferenceType();
                    const ValueDecl* can_cv = canonical_value_decl(cv);
                    const OptPlaceKey resolved = st.resolve_place(OptPlaceKey(can_cv));
                    if (cv_ty.isConstQualified()) {
                        if (!is_std_optional_or_expected_type(cv_ty)) {
                            if (cv_ty->isArrayType() || is_std_array_type(cv_ty)) {
                                const QualType elem_ty = cv_ty->isArrayType()
                                                             ? context.getBaseElementType(cv_ty)
                                                             : get_std_array_elem_type(cv_ty);
                                if (!elem_ty.isNull() && record_has_const_mutable_state(elem_ty)) {
                                    st.escaped_places.insert(resolved);
                                }
                            } else if (const RecordDecl* rd = cv_ty->getAsRecordDecl()) {
                                record_escaped_opt_fields_of_record(resolved, rd, st, 0,
                                                                    /*mutable_only=*/true);
                            }
                        }
                        continue;
                    }
                    if (cv_ty->isBooleanType()) {
                        const ValueDecl* target_vd =
                            (!resolved.has_steps() && resolved.base) ? resolved.base : can_cv;
                        st.bool_facts.erase(can_cv);
                        st.bool_facts.erase(target_vd);
                        st.escaped_bools.insert(target_vd);
                    } else if (is_optional_like_type(cv_ty)) {
                        st.escaped_places.insert(resolved);
                    } else if (cv_ty->isArrayType() || is_std_array_type(cv_ty)) {
                        const QualType elem_ty = cv_ty->isArrayType()
                                                     ? context.getBaseElementType(cv_ty)
                                                     : get_std_array_elem_type(cv_ty);
                        if (elem_ty.isNull() || !elem_ty.isConstQualified() ||
                            record_has_const_mutable_state(elem_ty)) {
                            st.escaped_places.insert(resolved);
                        }
                    } else if (const RecordDecl* rd = cv_ty->getAsRecordDecl()) {
                        record_escaped_opt_fields_of_record(resolved, rd, st);
                    } else if (cv_ty->isPointerType()) {
                        const QualType pty = cv_ty->getPointeeType();
                        if (!pty.isConstQualified()) {
                            if (is_optional_like_type(pty)) {
                                st.escaped_places.insert(resolved);
                            } else if (const RecordDecl* rd = pty->getAsRecordDecl()) {
                                record_escaped_opt_fields_of_record(resolved, rd, st);
                            }
                        } else if (!is_std_optional_or_expected_type(pty)) {
                            if (const RecordDecl* rd = pty->getAsRecordDecl()) {
                                record_escaped_opt_fields_of_record(resolved, rd, st, 0,
                                                                    /*mutable_only=*/true);
                            }
                        }
                    }
                }
            }
            return;
        }

        if (const auto* thr = dyn_cast<CXXThrowExpr>(s)) {
            if (const Expr* sub = thr->getSubExpr()) {
                check_and_transfer_opt(sub, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
            }
            st.terminated = true;
            st.terminated_by_throw = true;
            return;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(s)) {
            if (uo->isIncrementDecrementOp()) {
                const Expr* sub = uo->getSubExpr();
                check_and_transfer_opt(sub, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
                if (st.terminated) return;
                maybe_invalidate_external_backed_for_write(sub, st);
                invalidate_or_escape_enclosing_custom_opts(sub, st, /*invalidate_now=*/true,
                                                           /*mark_escaped=*/false);
                if (sub->getType()->isPointerType()) {
                    invalidate_pointer_rebind(sub, st);
                } else if (sub->getType()->isBooleanType()) {
                    invalidate_escaped_bools_in_expr(sub, st);
                }
                return;
            }
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(s)) {
            if (bo->getOpcode() == BO_Comma) {
                check_and_transfer_opt(bo->getLHS(), st, emit_diags, cfg_stmts, unevaluated_stmts,
                                       false);
                if (st.terminated) return;
                check_and_transfer_opt(bo->getRHS(), st, emit_diags, cfg_stmts, unevaluated_stmts,
                                       false);
                return;
            }
            if (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr) {
                check_and_transfer_opt(bo->getLHS(), st, emit_diags, cfg_stmts, unevaluated_stmts,
                                       false);
                if (st.terminated) return;
                if (opt_default_expr_depth > 0) {
                    const bool is_and = (bo->getOpcode() == BO_LAnd);
                    const bool rhs_truth = is_and;
                    OptCfgState st_rhs = st;
                    OptCfgState st_short = st;
                    const bool can_rhs = refine_opt_condition(bo->getLHS(), rhs_truth, st_rhs);
                    const bool can_short = refine_opt_condition(bo->getLHS(), !rhs_truth, st_short);
                    if (can_rhs) {
                        check_and_transfer_opt(bo->getRHS(), st_rhs, emit_diags, cfg_stmts,
                                               unevaluated_stmts, false);
                    }
                    const bool rhs_live = can_rhs && !st_rhs.terminated;
                    LogicalExprFact fact;
                    if (can_short) {
                        fact.add_outcome(!is_and, st_short.places);
                    }
                    if (rhs_live) {
                        OptCfgState st_rhs_t = st_rhs;
                        if (refine_opt_condition(bo->getRHS(), true, st_rhs_t)) {
                            fact.add_outcome(true, st_rhs_t.places);
                        }
                        OptCfgState st_rhs_f = st_rhs;
                        if (refine_opt_condition(bo->getRHS(), false, st_rhs_f)) {
                            fact.add_outcome(false, st_rhs_f.places);
                        }
                    }
                    if (can_short && rhs_live) {
                        st = st_short;
                        st.join_from(st_rhs);
                    } else if (can_short) {
                        st = st_short;
                    } else if (rhs_live) {
                        st = st_rhs;
                    } else if (can_rhs && st_rhs.terminated) {
                        st = st_rhs;
                    }
                    if (!st.terminated) {
                        st.expr_facts[bo] = std::move(fact);
                    }
                    return;
                }
                check_and_transfer_opt(bo->getRHS(), st, emit_diags, cfg_stmts, unevaluated_stmts,
                                       false);
                return;
            }
            if (bo->getOpcode() == BO_Assign || bo->isCompoundAssignmentOp()) {
                check_and_transfer_opt(bo->getLHS(), st, emit_diags, cfg_stmts, unevaluated_stmts,
                                       false);
                check_and_transfer_opt(bo->getRHS(), st, emit_diags, cfg_stmts, unevaluated_stmts,
                                       false);
                if (st.terminated) return;
                const Expr* lhs = bo->getLHS();
                const Expr* rhs = bo->getRHS();
                maybe_invalidate_external_backed_for_write(lhs, st);
                invalidate_or_escape_enclosing_custom_opts(lhs, st, /*invalidate_now=*/true,
                                                           /*mark_escaped=*/false);
                if (bo->getOpcode() == BO_Assign && is_optional_like_type(lhs->getType())) {
                    const EngageState rhs_es = is_std_optional_or_expected_type(lhs->getType())
                                                   ? eval_engagement(rhs, st)
                                                   : EngageState::MaybeEmpty;
                    if (auto pk = extract_opt_place(lhs, true, st)) {
                        st.set_place(*pk, rhs_es);
                    } else {
                        invalidate_receiver_object(lhs, st);
                        st.invalidate_escaped_places();
                        st.invalidate_untracked_refs();
                    }
                } else if (lhs->getType()->isPointerType()) {
                    invalidate_pointer_rebind(lhs, st);
                    if (bo->getOpcode() == BO_Assign) {
                        handle_ptr_escape(rhs, lhs->getType()->getPointeeType().isConstQualified(),
                                          st);
                    }
                } else if (lhs->getType()->isBooleanType()) {
                    const Expr* lhs_clean = unwrap_place_identity(lhs);
                    if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(lhs_clean)) {
                        if (const ValueDecl* vd = canonical_value_decl(dre->getDecl())) {
                            const OptPlaceKey resolved = st.resolve_place(OptPlaceKey(vd));
                            const ValueDecl* target_vd =
                                (!resolved.has_steps() && resolved.base) ? resolved.base : vd;
                            if (st.is_untracked_ref_or_ptr_base(target_vd) ||
                                st.is_by_ref_capture_base(target_vd)) {
                                st.invalidate_aliasing_bools_for_indirect_write(target_vd);
                            } else if (OptCfgState::is_global_var(target_vd) ||
                                       st.escaped_bools.count(target_vd)) {
                                st.invalidate_untracked_bool_refs(target_vd);
                            }
                            if (bo->getOpcode() == BO_Assign) {
                                if (auto pred = extract_opt_bool_predicate(rhs, st)) {
                                    st.bool_facts[target_vd] = *pred;
                                } else {
                                    st.bool_facts.erase(target_vd);
                                }
                            } else {
                                st.bool_facts.erase(target_vd);
                            }
                        }
                    } else if (const auto* uo = dyn_cast_or_null<UnaryOperator>(lhs_clean);
                               uo && uo->getOpcode() == UO_Deref) {
                        invalidate_indirect_bool_write_target(uo->getSubExpr(), st);
                    } else if (const auto* ase = dyn_cast_or_null<ArraySubscriptExpr>(lhs_clean)) {
                        invalidate_indirect_bool_write_target(ase->getBase(), st);
                    } else if (const auto* me = dyn_cast_or_null<MemberExpr>(lhs_clean)) {
                        const auto* fd = dyn_cast_or_null<FieldDecl>(me->getMemberDecl());
                        if ((fd && fd->getType()->isReferenceType()) || me->isArrow()) {
                            st.invalidate_aliasing_bools_for_indirect_write();
                        } else {
                            const auto pk = extract_opt_place(me, true, st);
                            if (!pk || st.is_external_place(*pk)) {
                                st.invalidate_untracked_bool_refs();
                            }
                        }
                    } else {
                        invalidate_escaped_bools_in_expr(lhs_clean ? lhs_clean : lhs, st);
                        st.invalidate_aliasing_bools_for_indirect_write();
                    }
                }
                return;
            }
        }

        if (const auto* cond_op = dyn_cast<ConditionalOperator>(s)) {
            check_and_transfer_opt(cond_op->getCond(), st, emit_diags, cfg_stmts,
                                   unevaluated_stmts, false);
            if (st.terminated) return;
            if (opt_default_expr_depth > 0) {
                OptCfgState st_t = st;
                OptCfgState st_f = st;
                const bool can_t = refine_opt_condition(cond_op->getCond(), true, st_t);
                const bool can_f = refine_opt_condition(cond_op->getCond(), false, st_f);
                if (can_t) {
                    check_and_transfer_opt(cond_op->getTrueExpr(), st_t, emit_diags, cfg_stmts,
                                           unevaluated_stmts, false);
                }
                if (can_f) {
                    check_and_transfer_opt(cond_op->getFalseExpr(), st_f, emit_diags, cfg_stmts,
                                           unevaluated_stmts, false);
                }
                const bool t_live = can_t && !st_t.terminated;
                const bool f_live = can_f && !st_f.terminated;
                const bool track_ternary = is_optional_like_type(cond_op->getType());
                EngageState ternary_es = EngageState::Unknown;
                if (track_ternary) {
                    if (t_live && f_live) {
                        ternary_es = join_engage(eval_engagement(cond_op->getTrueExpr(), st_t),
                                                 eval_engagement(cond_op->getFalseExpr(), st_f));
                    } else if (t_live) {
                        ternary_es = eval_engagement(cond_op->getTrueExpr(), st_t);
                    } else if (f_live) {
                        ternary_es = eval_engagement(cond_op->getFalseExpr(), st_f);
                    }
                }
                if (t_live && f_live) {
                    st = st_t;
                    st.join_from(st_f);
                } else if (t_live) {
                    st = st_t;
                } else if (f_live) {
                    st = st_f;
                } else if (can_t && st_t.terminated) {
                    st = st_t;
                } else if (can_f && st_f.terminated) {
                    st = st_f;
                }
                if (track_ternary && !st.terminated) {
                    st.ternary_facts[cond_op] =
                        TernaryEngageFact{ternary_es, cond_op->isGLValue()};
                }
                return;
            }
            check_and_transfer_opt(cond_op->getTrueExpr(), st, emit_diags, cfg_stmts,
                                   unevaluated_stmts, false);
            check_and_transfer_opt(cond_op->getFalseExpr(), st, emit_diags, cfg_stmts,
                                   unevaluated_stmts, false);
            return;
        }

        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(s)) {
            check_and_transfer_opt(bco->getCommon(), st, emit_diags, cfg_stmts, unevaluated_stmts,
                                   false);
            if (st.terminated) return;
            if (opt_default_expr_depth > 0) {
                if (bco->getCond()) {
                    check_and_transfer_opt(bco->getCond(), st, emit_diags, cfg_stmts,
                                           unevaluated_stmts, false);
                    if (st.terminated) return;
                }
                OptCfgState st_t = st;
                OptCfgState st_f = st;
                const Expr* bco_cond = bco->getCond() ? bco->getCond() : bco->getCommon();
                const bool can_t = refine_opt_condition(bco_cond, true, st_t);
                const bool can_f = refine_opt_condition(bco_cond, false, st_f);
                if (can_f) {
                    check_and_transfer_opt(bco->getFalseExpr(), st_f, emit_diags, cfg_stmts,
                                           unevaluated_stmts, false);
                }
                const bool f_live = can_f && !st_f.terminated;
                const bool track_ternary = is_optional_like_type(bco->getType());
                EngageState ternary_es = EngageState::Unknown;
                if (track_ternary) {
                    if (can_t && f_live) {
                        ternary_es = join_engage(eval_bco_true_engagement(bco, st_t),
                                                 eval_engagement(bco->getFalseExpr(), st_f));
                    } else if (can_t) {
                        ternary_es = eval_bco_true_engagement(bco, st_t);
                    } else if (f_live) {
                        ternary_es = eval_engagement(bco->getFalseExpr(), st_f);
                    }
                }
                if (can_t && f_live) {
                    st = st_t;
                    st.join_from(st_f);
                } else if (can_t) {
                    st = st_t;
                } else if (f_live) {
                    st = st_f;
                } else if (can_f && st_f.terminated) {
                    st = st_f;
                }
                if (track_ternary && !st.terminated) {
                    st.ternary_facts[bco] = TernaryEngageFact{ternary_es, bco->isGLValue()};
                }
                return;
            }
            check_and_transfer_opt(bco->getFalseExpr(), st, emit_diags, cfg_stmts,
                                   unevaluated_stmts, false);
            return;
        }

        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            if (opt_default_expr_depth < 16) {
                if (const Expr* sub = dae->getExpr()) {
                    const unsigned prev_depth = opt_default_expr_depth;
                    const SourceLocation prev_loc = opt_diag_loc_override;
                    const SourceRange prev_range = opt_diag_range_override;
                    ++opt_default_expr_depth;
                    if (opt_diag_loc_override.isInvalid()) {
                        SourceLocation use_loc = dae->getUsedLocation();
                        if (use_loc.isInvalid()) use_loc = dae->getExprLoc();
                        opt_diag_loc_override = use_loc;
                        opt_diag_range_override = dae->getSourceRange();
                    }
                    llvm::DenseSet<const Stmt*> sub_uneval;
                    UnevaluatedStmtCollector(context, sub_uneval)
                        .TraverseStmt(const_cast<Expr*>(sub));
                    check_and_transfer_opt(sub, st, emit_diags, cfg_stmts, sub_uneval, false);
                    opt_default_expr_depth = prev_depth;
                    opt_diag_loc_override = prev_loc;
                    opt_diag_range_override = prev_range;
                }
            }
            return;
        }

        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
            if (opt_default_expr_depth < 16) {
                if (const Expr* sub = die->getExpr()) {
                    const auto* cur_ctor = dyn_cast_or_null<CXXConstructorDecl>(current_opt_fn);
                    const FieldDecl* fd = die->getField();
                    const bool in_owning_ctor =
                        cur_ctor && fd && cur_ctor->getParent() &&
                        cur_ctor->getParent()->getCanonicalDecl() ==
                            fd->getParent()->getCanonicalDecl();
                    const bool sub_emit_diags =
                        emit_diags && (in_owning_ctor || !expr_uses_cxx_this(sub));
                    const unsigned prev_depth = opt_default_expr_depth;
                    const SourceLocation prev_loc = opt_diag_loc_override;
                    const SourceRange prev_range = opt_diag_range_override;
                    ++opt_default_expr_depth;
                    if (opt_diag_loc_override.isInvalid()) {
                        SourceLocation use_loc = die->getUsedLocation();
                        if (use_loc.isInvalid()) use_loc = die->getExprLoc();
                        opt_diag_loc_override = use_loc;
                        opt_diag_range_override = die->getSourceRange();
                    }
                    llvm::DenseSet<const Stmt*> sub_uneval;
                    UnevaluatedStmtCollector(context, sub_uneval)
                        .TraverseStmt(const_cast<Expr*>(sub));
                    check_and_transfer_opt(sub, st, sub_emit_diags, cfg_stmts, sub_uneval, false);
                    opt_default_expr_depth = prev_depth;
                    opt_diag_loc_override = prev_loc;
                    opt_diag_range_override = prev_range;
                }
            }
            return;
        }

        if (const auto* ne = dyn_cast<CXXNewExpr>(s)) {
            for (const Expr* parg : ne->placement_arguments()) {
                if (parg) {
                    check_and_transfer_opt(parg, st, emit_diags, cfg_stmts, unevaluated_stmts,
                                           false);
                    if (st.terminated) return;
                }
            }
            if (const auto arr_sz = ne->getArraySize(); arr_sz && *arr_sz) {
                check_and_transfer_opt(*arr_sz, st, emit_diags, cfg_stmts, unevaluated_stmts,
                                       false);
                if (st.terminated) return;
            }
            const FunctionDecl* op_new = ne->getOperatorNew();
            if (!is_standard_global_operator_new(op_new)) {
                llvm::SmallVector<const Expr*, 4> op_new_args;
                op_new_args.push_back(nullptr);  // size_t parameter slot
                if (ne->passAlignment()) {
                    op_new_args.push_back(nullptr);  // std::align_val_t parameter slot
                }
                for (const Expr* parg : ne->placement_arguments()) {
                    op_new_args.push_back(parg);
                }
                if (op_new_args.size() > (ne->passAlignment() ? 2u : 1u)) {
                    apply_opt_arg_escapes(op_new, nullptr, op_new_args, 0, st,
                                          /*record_escapes=*/true);
                }
                st.invalidate_escaped_bools();
                st.invalidate_escaped_places();
                st.invalidate_globals();
            }
            if (const Expr* init = ne->getInitializer()) {
                check_and_transfer_opt(init, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
                if (st.terminated) return;
            }
            for (const Expr* parg : ne->placement_arguments()) {
                if (parg && parg->getType()->isPointerType()) {
                    invalidate_placement_target(parg, st);
                }
            }
            return;
        }

        if (const auto* de = dyn_cast<CXXDeleteExpr>(s)) {
            for (const Stmt* child : de->children()) {
                if (child) {
                    check_and_transfer_opt(child, st, emit_diags, cfg_stmts, unevaluated_stmts,
                                           false);
                    if (st.terminated) return;
                }
            }
            const FunctionDecl* op_del = de->getOperatorDelete();
            const QualType destroyed_ty = de->getDestroyedType();
            const bool dtor_mutates =
                destroyed_ty.isNull() || dtor_may_mutate_type(destroyed_ty);
            if (dtor_mutates || !is_standard_global_operator_delete(op_del)) {
                st.invalidate_escaped_bools();
                st.invalidate_escaped_places();
                st.invalidate_globals();
            }
            return;
        }

        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            llvm::SmallVector<const Expr*, 8> args;
            for (const Expr* arg : ctor->arguments()) {
                check_and_transfer_opt(arg, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
                if (st.terminated) return;
                args.push_back(arg);
            }
            const CXXConstructorDecl* cdecl = ctor->getConstructor();
            if (!is_std_optional_or_expected_type(ctor->getType())) {
                const bool ctor_side_effects = ctor_may_have_side_effects(ctor, args);
                const bool record_escapes =
                    !(cdecl && cdecl->isCopyOrMoveConstructor() && !ctor_side_effects);
                apply_opt_arg_escapes(cdecl, nullptr, args, 0, st, record_escapes);
                if (cdecl && cdecl->isCopyOrMoveConstructor() && !args.empty()) {
                    record_escaped_indirect_opt_fields_from_expr(args[0], st);
                }
                if (ctor_side_effects) {
                    st.invalidate_escaped_bools();
                    st.invalidate_escaped_places();
                    st.invalidate_globals();
                }
            } else {
                const bool inherited_ctor_side_effects =
                    cdecl && cdecl->getInheritedConstructor() &&
                    ctor_may_have_side_effects(ctor, args);
                unsigned explicit_args = 0;
                const Expr* first_arg = nullptr;
                for (const Expr* arg : args) {
                    if (isa<CXXDefaultArgExpr>(arg)) continue;
                    if (!first_arg) first_arg = arg;
                    ++explicit_args;
                }
                const bool is_preserving_opt_ctor =
                    explicit_args == 1 && first_arg && is_optional_like_type(first_arg->getType()) &&
                    is_engagement_preserving_optional_op(ctor->getType(), first_arg->getType(),
                                                         cdecl);
                if (is_preserving_opt_ctor) {
                    if (inherited_ctor_side_effects ||
                        optional_payload_ops_may_have_side_effects(ctor->getType()) ||
                        optional_payload_ops_may_have_side_effects(first_arg->getType()) ||
                        optional_preserving_conversion_may_have_side_effects(
                            ctor->getType(), first_arg->getType())) {
                        st.invalidate_escaped_bools();
                        st.invalidate_escaped_places();
                        st.invalidate_globals();
                    }
                } else {
                    apply_opt_forwarding_arg_effects(cdecl, args, 0, ctor->getType(), st,
                                                     /*record_escapes=*/true);
                    if (inherited_ctor_side_effects) {
                        st.invalidate_escaped_bools();
                        st.invalidate_escaped_places();
                        st.invalidate_globals();
                    }
                }
            }
            return;
        }

        if (const auto* ile = dyn_cast<InitListExpr>(s)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) sem = ile;
            for (const Expr* init : sem->inits()) {
                check_and_transfer_opt(init, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
                if (st.terminated) return;
            }
            if (sem->hasArrayFiller()) {
                if (const Expr* filler = sem->getArrayFiller()) {
                    check_and_transfer_opt(filler, st, emit_diags, cfg_stmts, unevaluated_stmts,
                                           false);
                    if (st.terminated) return;
                }
            }
            record_init_list_escapes(sem, st);
            return;
        }

        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(s)) {
            for (const Expr* init : plie->getInitExprs()) {
                check_and_transfer_opt(init, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
                if (st.terminated) return;
            }
            record_aggregate_init_escapes(plie->getType(), plie->getInitExprs(),
                                          plie->getInitializedFieldInUnion(), st);
            return;
        }

        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
            for (const Decl* d : ds->decls()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) continue;
                process_opt_var_decl(vd, st, emit_diags, cfg_stmts, unevaluated_stmts);
                if (st.terminated) return;
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(s)) {
            check_and_transfer_opt(call->getCallee(), st, emit_diags, cfg_stmts, unevaluated_stmts,
                                   false);
            if (st.terminated) return;
            for (const Expr* arg : call->arguments()) {
                check_and_transfer_opt(arg, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
                if (st.terminated) return;
            }

            if (emit_diags) {
                if (const auto* ocall = dyn_cast<CXXOperatorCallExpr>(call)) {
                    const OverloadedOperatorKind ook = ocall->getOperator();
                    if ((ook == OO_Star || ook == OO_Arrow) && ocall->getNumArgs() == 1) {
                        const Expr* recv = ocall->getArg(0);
                        const QualType recv_ty = unwrap_call_receiver_type(recv);
                        if (is_optional_like_type(recv_ty) ||
                            is_optional_like_type(recv->getType())) {
                            const EngageState es = eval_engagement(recv, st);
                            check_optional_unwrap(es, ocall->getOperatorLoc(),
                                                  ocall->getSourceRange());
                        }
                    }
                }

                if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                    const CXXRecordDecl* rd = mcall->getRecordDecl();
                    const CXXMethodDecl* md = mcall->getMethodDecl();
                    const QualType recv_ty =
                        unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
                    if (md && ((rd && is_optional_like_record(rd)) ||
                               is_optional_like_type(recv_ty)) &&
                        mcall->getNumArgs() == 0) {
                        const OverloadedOperatorKind ook = md->getOverloadedOperator();
                        const bool is_value_call =
                            md->getIdentifier() && md->getName() == "value";
                        if (is_value_call || ook == OO_Star || ook == OO_Arrow) {
                            const EngageState es = eval_optional_member_receiver(mcall, st);
                            check_optional_unwrap(es, mcall->getExprLoc(), mcall->getSourceRange());
                        }
                    }
                }
            }

            if (is_noreturn_call(call)) {
                if (call_may_throw(call)) {
                    apply_opt_call_side_effects(call, st);
                    st.terminated = true;
                    st.terminated_by_throw = true;
                } else {
                    st.terminated = true;
                }
                return;
            }

            apply_opt_call_side_effects(call, st);
            return;
        }

        if (const auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(s)) {
            if (!is_evaluated_vla_sizeof(uett)) return;
            if (!uett->isArgumentType()) {
                check_and_transfer_opt(uett->getArgumentExpr(), st, emit_diags, cfg_stmts,
                                       unevaluated_stmts, false);
            } else {
                llvm::SmallVector<const Expr*, 4> vla_sizes;
                collect_syntactic_vla_size_exprs(uett->getArgumentTypeInfo(), vla_sizes);
                for (const Expr* sz : vla_sizes) {
                    check_and_transfer_opt(sz, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
                    if (st.terminated) return;
                }
            }
            return;
        }

        for (const Stmt* child : s->children()) {
            if (child) {
                check_and_transfer_opt(child, st, emit_diags, cfg_stmts, unevaluated_stmts, false);
            }
        }
    }

    void process_opt_block_elements(const CFGBlock* b,
                                    OptCfgState& cur,
                                    bool emit_diags,
                                    const llvm::DenseSet<const Stmt*>& cfg_stmts,
                                    const llvm::DenseSet<const Stmt*>& unevaluated_stmts,
                                    OptCfgState* pre_tail_out = nullptr) {
        const size_t n = b->size();
        for (size_t i = 0; i < n; ++i) {
            const CFGElement& elem = (*b)[i];
            if (pre_tail_out && i + 1 == n && !cur.terminated) {
                *pre_tail_out = cur;
            }
            if (cur.terminated) {
                if (cur.terminated_by_throw) {
                    if (const auto cfg_dtor = elem.getAs<CFGImplicitDtor>()) {
                        handle_opt_implicit_dtor(*cfg_dtor, cur, /*allow_when_throwing=*/true);
                    }
                }
                continue;
            }
            if (const auto cfg_init = elem.getAs<CFGInitializer>()) {
                if (const CXXCtorInitializer* init = cfg_init->getInitializer()) {
                    if (const Expr* init_expr = init->getInit()) {
                        if (!unevaluated_stmts.count(init_expr)) {
                            check_and_transfer_opt(init_expr, cur, emit_diags, cfg_stmts,
                                                   unevaluated_stmts, true);
                            if (!cur.terminated && init->isMemberInitializer()) {
                                if (const FieldDecl* fd = init->getMember()) {
                                    const QualType raw_fty = fd->getType();
                                    const QualType fty = raw_fty.getNonReferenceType();
                                    const Expr* eff_init = init_expr;
                                    if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(
                                            strip_transparent(eff_init))) {
                                        if (const Expr* sub = die->getExpr()) {
                                            eff_init = sub;
                                        }
                                    }
                                    if (raw_fty->isReferenceType()) {
                                        record_escaped_ref_escape(eff_init, fty, cur);
                                        if (is_optional_like_type(fty)) {
                                            cur.set_place(
                                                OptPlaceKey(nullptr,
                                                            OptPlaceStep::make_field(
                                                                canonical_field_decl(fd))),
                                                eval_engagement(init_expr, cur),
                                                /*is_mutation=*/false);
                                        }
                                    } else if (fty->isPointerType()) {
                                        handle_ptr_escape(
                                            eff_init, fty->getPointeeType().isConstQualified(),
                                            cur);
                                    } else if (is_optional_like_type(fty)) {
                                        cur.set_place(
                                            OptPlaceKey(nullptr,
                                                        OptPlaceStep::make_field(
                                                            canonical_field_decl(fd))),
                                            eval_engagement(init_expr, cur),
                                            /*is_mutation=*/false);
                                    } else if (context.getAsConstantArrayType(fty) ||
                                               is_std_array_type(fty) || fty->isRecordType()) {
                                        AggregateInitContext init_ctx{
                                            nullptr, init_expr, /*is_member_init=*/true,
                                            std::nullopt};
                                        seed_aggregate_init_places(
                                            OptPlaceKey(nullptr,
                                                        OptPlaceStep::make_field(
                                                            canonical_field_decl(fd))),
                                            fty, init_expr, cur, init_ctx);
                                    }
                                }
                            }
                        }
                    }
                }
            } else if (const auto cfg_stmt = elem.getAs<CFGStmt>()) {
                const Stmt* cfg_s = cfg_stmt->getStmt();
                if (!unevaluated_stmts.count(cfg_s)) {
                    check_and_transfer_opt(cfg_s, cur, emit_diags, cfg_stmts, unevaluated_stmts,
                                           true);
                }
            } else if (const auto cfg_dtor = elem.getAs<CFGImplicitDtor>()) {
                handle_opt_implicit_dtor(*cfg_dtor, cur);
            }
        }
        if (!cur.terminated && b->getTerminator().isStmtBranch() &&
            !isa_and_nonnull<DeclStmt>(b->getTerminatorStmt())) {
            if (const Stmt* term = b->getTerminatorCondition()) {
                if (!cfg_stmts.count(term) && !unevaluated_stmts.count(term)) {
                    check_and_transfer_opt(term, cur, emit_diags, cfg_stmts, unevaluated_stmts,
                                           true);
                }
            }
        }
    }

    void analyze_optional_cfg(const FunctionDecl* fn,
                              Stmt* body,
                              const llvm::DenseSet<const Stmt*>& unevaluated_stmts) {
        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.AddInitializers = true;
        opts.AddEHEdges = true;
        opts.AddStaticInitBranches = true;
        const std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, body, &context, opts);
        if (!cfg) return;

        const unsigned num_blocks = cfg->getNumBlockIDs();
        if (num_blocks == 0 || num_blocks > 4096) return;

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
        llvm::DenseMap<const AbstractConditionalOperator*, const CFGBlock*> aco_to_merge;
        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            for (const CFGElement& elem : *b) {
                if (const auto cfg_stmt = elem.getAs<CFGStmt>()) {
                    cfg_stmts.insert(cfg_stmt->getStmt());
                }
            }
            if (!b->empty()) {
                if (const auto first_stmt = (*b)[0].getAs<CFGStmt>()) {
                    if (const auto* aco =
                            dyn_cast_or_null<AbstractConditionalOperator>(first_stmt->getStmt());
                        aco && is_optional_like_type(aco->getType())) {
                        aco_to_merge[aco] = b;
                    }
                }
            }
        }

        struct TernaryMergeInfo {
            const AbstractConditionalOperator* aco = nullptr;
            const CFGBlock* term_block = nullptr;
            llvm::BitVector true_arm_blocks;
            llvm::BitVector false_arm_blocks;
        };
        llvm::DenseMap<const CFGBlock*, TernaryMergeInfo> ternary_merges;
        if (!aco_to_merge.empty()) {
            auto mark_arm = [&](const CFGBlock* entry,
                                const CFGBlock* term_block,
                                const CFGBlock* merge_block,
                                llvm::BitVector& visited) {
                visited.resize(num_blocks, false);
                if (!entry || entry == merge_block || entry == term_block) return;
                llvm::SmallVector<const CFGBlock*, 16> arm_stack;
                visited.set(entry->getBlockID());
                arm_stack.push_back(entry);
                while (!arm_stack.empty()) {
                    const CFGBlock* cur_b = arm_stack.pop_back_val();
                    for (const CFGBlock::AdjacentBlock& s_adj : cur_b->succs()) {
                        const CFGBlock* s_blk = s_adj.getReachableBlock();
                        if (!s_blk || s_blk == merge_block || s_blk == term_block) continue;
                        if (is_eh_dispatch_or_catch_block(s_blk)) continue;
                        const unsigned sid = s_blk->getBlockID();
                        if (!visited.test(sid)) {
                            visited.set(sid);
                            arm_stack.push_back(s_blk);
                        }
                    }
                }
            };
            for (const CFGBlock* b : *cfg) {
                if (!b || b->succ_size() != 2) continue;
                const auto* aco =
                    dyn_cast_or_null<AbstractConditionalOperator>(b->getTerminatorStmt());
                if (!aco) continue;
                const auto mit = aco_to_merge.find(aco);
                if (mit == aco_to_merge.end()) continue;
                const CFGBlock* merge_block = mit->second;
                auto succ_it = b->succ_begin();
                const CFGBlock* t_entry = succ_it->getReachableBlock();
                if (!t_entry) t_entry = succ_it->getPossiblyUnreachableBlock();
                ++succ_it;
                const CFGBlock* f_entry = succ_it->getReachableBlock();
                if (!f_entry) f_entry = succ_it->getPossiblyUnreachableBlock();
                TernaryMergeInfo info;
                info.aco = aco;
                info.term_block = b;
                mark_arm(t_entry, b, merge_block, info.true_arm_blocks);
                mark_arm(f_entry, b, merge_block, info.false_arm_blocks);
                ternary_merges[merge_block] = std::move(info);
            }
        }

        std::vector<OptCfgState> in_states(num_blocks);
        const unsigned entry_bid = cfg->getEntry().getBlockID();
        in_states[entry_bid].initialized = true;

        llvm::DenseSet<const ValueDecl*> by_ref_captures;
        if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
            if (md->isInstance() && md->getParent()) {
                in_states[entry_bid].current_this_type =
                    context.getCanonicalTagType(md->getParent());
            }
            if (md->getParent() && md->getParent()->isLambda()) {
                for (const LambdaCapture& cap : md->getParent()->captures()) {
                    if (cap.capturesVariable() && cap.getCaptureKind() == LCK_ByRef) {
                        if (const ValueDecl* can_cv = canonical_value_decl(cap.getCapturedVar())) {
                            by_ref_captures.insert(can_cv);
                        }
                    }
                }
                if (!by_ref_captures.empty()) {
                    in_states[entry_bid].by_ref_captures = &by_ref_captures;
                }
            }
        }

        const FunctionDecl* prev_opt_fn = current_opt_fn;
        current_opt_fn = fn;
        llvm::DenseMap<const Type*, llvm::SmallVector<uint64_t, 8>> accessed_const_indices;
        collect_accessed_const_indices(fn, body, unevaluated_stmts, accessed_const_indices);
        const auto* prev_opt_accessed_indices = current_opt_accessed_indices;
        current_opt_accessed_indices = &accessed_const_indices;

        for (unsigned i = 0; i < fn->getNumParams(); ++i) {
            const ParmVarDecl* param = fn->getParamDecl(i);
            if (!param) continue;
            const QualType pty = param->getType().getNonReferenceType();
            if (is_optional_like_type(pty)) {
                in_states[entry_bid].places[OptPlaceKey(canonical_value_decl(param))] =
                    EngageState::MaybeEmpty;
            }
        }

        if (const auto* md = dyn_cast<CXXMethodDecl>(fn);
            md && md->getParent() && md->getParent()->isLambda()) {
            const OptCfgState empty_state;
            for (const LambdaCapture& cap : md->getParent()->captures()) {
                if (!cap.capturesVariable()) continue;
                const auto* cv = dyn_cast_or_null<VarDecl>(cap.getCapturedVar());
                if (!cv || cv->isInitCapture() || !cv->hasInit()) continue;
                const QualType vty = cv->getType();
                if (vty->isReferenceType() || !vty.isConstQualified()) continue;
                if (!is_optional_like_type(vty)) continue;
                const EngageState init_es = eval_engagement(cv->getInit(), empty_state);
                in_states[entry_bid].places[OptPlaceKey(canonical_value_decl(cv))] = init_es;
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

            OptCfgState cur = in_states[bid];
            cur.terminated = false;
            cur.terminated_by_throw = false;
            const bool has_eh_succ = block_has_eh_successor(b);
            const TailEhKind tail_kind =
                has_eh_succ ? classify_cfg_tail_eh(context, b) : TailEhKind::None;
            OptCfgState pre_tail;
            const bool capture_pre_tail =
                has_eh_succ && tail_kind == TailEhKind::PotentiallyThrowing && !b->empty();
            process_opt_block_elements(b, cur, false, cfg_stmts, unevaluated_stmts,
                                       capture_pre_tail ? &pre_tail : nullptr);
            if (cur.terminated && !cur.terminated_by_throw) continue;

            const Stmt* term_stmt = b->getTerminatorStmt();
            const Expr* term_cond = isa_and_nonnull<DeclStmt>(term_stmt)
                                        ? nullptr
                                        : dyn_cast_or_null<Expr>(b->getTerminatorCondition());
            const bool cond_branch = !cur.terminated && b->getTerminator().isStmtBranch() &&
                                     is_conditional_terminator(term_stmt) && term_cond &&
                                     b->succ_size() == 2;

            OptCfgState eh_state;
            bool eh_state_ready = false;
            auto get_eh_state = [&]() -> const OptCfgState& {
                if (!eh_state_ready) {
                    eh_state_ready = true;
                    if (capture_pre_tail && pre_tail.initialized) {
                        eh_state = pre_tail;
                        eh_state.join_from(cur);
                    } else {
                        eh_state = cur;
                    }
                    eh_state.terminated = false;
                    eh_state.terminated_by_throw = false;
                    // Unwinding from a throw or potentially-throwing call can execute
                    // destructors of try-scoped RAII guards mutating escaped optionals/bools
                    // or globals (and global-backed cached predicates).
                    eh_state.invalidate_escaped_bools();
                    eh_state.invalidate_escaped_places();
                    eh_state.invalidate_globals();
                    if (tail_kind == TailEhKind::PotentiallyThrowing && !b->empty()) {
                        if (const auto tail_stmt = b->back().getAs<CFGStmt>()) {
                            const Expr* te =
                                strip_transparent(dyn_cast_or_null<Expr>(tail_stmt->getStmt()));
                            if (const auto* mcall = dyn_cast_or_null<CXXMemberCallExpr>(te)) {
                                const CXXRecordDecl* rd = mcall->getRecordDecl();
                                const CXXMethodDecl* md = mcall->getMethodDecl();
                                const QualType recv_ty =
                                    unwrap_call_receiver_type(mcall->getImplicitObjectArgument());
                                if (md &&
                                    ((rd && is_optional_like_record(rd)) ||
                                     is_optional_like_type(recv_ty)) &&
                                    md->getIdentifier() && md->getName() == "emplace") {
                                    if (auto pk =
                                            extract_optional_member_receiver(mcall, eh_state)) {
                                        eh_state.set_place(*pk, EngageState::MaybeEmpty);
                                    }
                                }
                            }
                        }
                    }
                }
                return eh_state;
            };

            const bool is_try_dispatch = is_try_dispatch_block(b);

            unsigned succ_idx = 0;
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                const unsigned idx = succ_idx++;
                const CFGBlock* s = succ.getReachableBlock();
                if (!s || !reachable.test(s->getBlockID())) continue;

                const bool is_eh_target = is_eh_dispatch_or_catch_block(s);
                const bool is_eh_edge =
                    !is_try_dispatch &&
                    (is_eh_target ||
                     (!b->getTerminator().isValid() && b->succ_size() >= 2 && idx > 0));

                if (cur.terminated) {
                    if (!is_eh_target) continue;
                } else if (is_eh_edge) {
                    if (tail_kind == TailEhKind::NonThrowing) continue;
                    if (!is_eh_target) continue;
                }

                OptCfgState edge_state = is_eh_edge ? get_eh_state() : cur;
                edge_state.terminated = false;
                edge_state.terminated_by_throw = false;

                if (cond_branch) {
                    const bool branch_truth = (idx == 0);
                    if (!refine_opt_condition(term_cond, branch_truth, edge_state, &cfg_stmts,
                                              /*at_cfg_terminator=*/true)) {
                        continue;
                    }
                    if (const auto* term_aco =
                            dyn_cast_or_null<AbstractConditionalOperator>(term_stmt)) {
                        edge_state.ternary_facts.erase(term_aco);
                    }
                } else if (!is_eh_edge && !cur.terminated && b->getTerminator().isStmtBranch() &&
                           b->succ_size() == 2 && idx == 0) {
                    // On the skipped-initialization branch of a block-scope static/thread_local
                    // DeclStmt terminator, non-volatile `const`/`constexpr` std::optional or
                    // std::expected value objects initialized unconditionally to an engaged value
                    // (independent of invocation-local state) remain engaged on subsequent calls.
                    if (const auto* term_ds = dyn_cast_or_null<DeclStmt>(term_stmt);
                        term_ds && term_ds->isSingleDecl()) {
                        if (const auto* vd = dyn_cast_or_null<VarDecl>(term_ds->getSingleDecl());
                            vd && vd->isStaticLocal()) {
                            const QualType raw_ty = vd->getType();
                            if (!raw_ty->isReferenceType() && raw_ty.isConstQualified() &&
                                !raw_ty.isVolatileQualified() &&
                                is_std_optional_or_expected_type(raw_ty)) {
                                const OptCfgState empty_state;
                                const EngageState imm_es =
                                    vd->getInit() ? eval_engagement(vd->getInit(), empty_state)
                                                  : default_construct_engagement(raw_ty);
                                if (imm_es == EngageState::Engaged) {
                                    edge_state.set_place(OptPlaceKey(canonical_value_decl(vd)),
                                                         EngageState::Engaged,
                                                         /*is_mutation=*/false);
                                }
                            }
                        }
                    }
                }

                if (!is_eh_edge && !s->empty()) {
                    if (const auto first_stmt = (*s)[0].getAs<CFGStmt>()) {
                        if (const auto* merge_bo =
                                dyn_cast_or_null<BinaryOperator>(first_stmt->getStmt());
                            merge_bo && (merge_bo->getOpcode() == BO_LAnd ||
                                         merge_bo->getOpcode() == BO_LOr)) {
                            LogicalExprFact fact;
                            const auto* term_bo = dyn_cast_or_null<BinaryOperator>(term_stmt);
                            if (cond_branch && term_bo && term_bo->getOpcode() == BO_LAnd &&
                                idx == 1) {
                                fact.add_outcome(false, edge_state.places);
                            } else if (cond_branch && term_bo && term_bo->getOpcode() == BO_LOr &&
                                       idx == 0) {
                                fact.add_outcome(true, edge_state.places);
                            } else {
                                OptCfgState st_t = edge_state;
                                if (refine_opt_condition(merge_bo->getRHS(), true, st_t, &cfg_stmts,
                                                         /*at_cfg_terminator=*/true)) {
                                    fact.add_outcome(true, st_t.places);
                                }
                                OptCfgState st_f = edge_state;
                                if (refine_opt_condition(merge_bo->getRHS(), false, st_f,
                                                         &cfg_stmts,
                                                         /*at_cfg_terminator=*/true)) {
                                    fact.add_outcome(false, st_f.places);
                                }
                            }
                            edge_state.expr_facts[merge_bo] = std::move(fact);
                        }
                    }
                    const auto tmit = ternary_merges.find(s);
                    if (tmit != ternary_merges.end()) {
                        const TernaryMergeInfo& info = tmit->second;
                        const AbstractConditionalOperator* merge_aco = info.aco;
                        bool in_true = false;
                        bool in_false = false;
                        if (b == info.term_block && cond_branch) {
                            in_true = (idx == 0);
                            in_false = (idx == 1);
                        } else {
                            const unsigned pred_id = b->getBlockID();
                            in_true = pred_id < info.true_arm_blocks.size() &&
                                      info.true_arm_blocks.test(pred_id);
                            in_false = pred_id < info.false_arm_blocks.size() &&
                                       info.false_arm_blocks.test(pred_id);
                        }
                        auto eval_true_arm = [&]() -> EngageState {
                            if (const auto* bco =
                                    dyn_cast<BinaryConditionalOperator>(merge_aco)) {
                                return eval_bco_true_engagement(bco, edge_state);
                            }
                            return eval_engagement(merge_aco->getTrueExpr(), edge_state);
                        };
                        auto eval_false_arm = [&]() -> EngageState {
                            return eval_engagement(merge_aco->getFalseExpr(), edge_state);
                        };
                        EngageState arm_es = EngageState::MaybeEmpty;
                        if (in_true && !in_false) {
                            arm_es = eval_true_arm();
                        } else if (in_false && !in_true) {
                            arm_es = eval_false_arm();
                        } else {
                            arm_es = join_engage(eval_true_arm(), eval_false_arm());
                        }
                        edge_state.ternary_facts[merge_aco] =
                            TernaryEngageFact{arm_es, merge_aco->isGLValue()};
                    }
                }

                const unsigned sid = s->getBlockID();
                if (in_states[sid].join_from(edge_state)) {
                    if (!in_worklist.test(sid)) {
                        in_worklist.set(sid);
                        worklist.push_back(s);
                    }
                }
            }
        }

        for (const CFGBlock* b : *cfg) {
            if (!b || !reachable.test(b->getBlockID())) continue;
            if (!in_states[b->getBlockID()].initialized) continue;
            OptCfgState cur = in_states[b->getBlockID()];
            cur.terminated = false;
            cur.terminated_by_throw = false;
            process_opt_block_elements(b, cur, true, cfg_stmts, unevaluated_stmts);
        }

        current_opt_accessed_indices = prev_opt_accessed_indices;
        current_opt_fn = prev_opt_fn;
    }

    void analyze_function_cfg(const FunctionDecl* fn) {
        if (!fn || !fn->doesThisDeclarationHaveABody() || fn->isDependentContext() ||
            fn->isDefaulted()) {
            return;
        }
        if (!analyzed_functions.insert(fn).second) return;
        if (!safecpp_plugin::is_in_scope(context, checkout, fn->getLocation())) return;

        Stmt* body = fn->getBody();
        if (!body) return;

        llvm::DenseSet<const Stmt*> unevaluated_stmts;
        UnevaluatedStmtCollector(context, unevaluated_stmts).collect_for_function(fn);

        // Check 8: Optional/expected CFG engagement analysis.
        analyze_optional_cfg(fn, body, unevaluated_stmts);

        // Check 9a: SAFECPP_OUT_PARAM definite-write CFG analysis.
        OutParamAnalyzer out_analyzer(
            context,
            fn,
            [this](SourceLocation loc, SourceRange range, DiagKind kind, llvm::StringRef msg) {
                report(loc, range, kind, msg);
            });
        out_analyzer.run(unevaluated_stmts);
    }

public:
    static constexpr llvm::StringLiteral gate_name = "extra";
    safecpp_plugin::GateWarnings warnings;

    ExtraSafetyGateVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {
        scan_tu_replacement_global_allocators();
    }

    bool shouldVisitTemplateInstantiations() const { return true; }

    // Track unevaluated operand depth (sizeof/alignof, decltype, typeof, noexcept,
    // requires, concepts, unevaluated typeid/builtins, expression traits, and
    // unselected _Generic / __builtin_choose_expr / discarded if constexpr branches)
    // so runtime safety diagnostics are suppressed for expressions that never execute,
    // while C++20+ lambda call operator bodies inside unevaluated operands (e.g.,
    // `using Deleter = decltype([](PolyBad* p) { delete p; });`) are still checked.
    bool TraverseConceptDecl(ConceptDecl* decl) {
        if (!decl) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseConceptDecl(decl);
    }

    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr* expr) {
        if (!expr) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseCXXNoexceptExpr(expr);
    }

    bool TraverseRequiresExpr(RequiresExpr* expr) {
        if (!expr) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseRequiresExpr(expr);
    }

    bool TraverseExpressionTraitExpr(ExpressionTraitExpr* expr) {
        if (!expr) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseExpressionTraitExpr(expr);
    }

    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc tl, bool traverse_qualifier = true) {
        if (tl.isNull()) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseDecltypeTypeLoc(
            tl, traverse_qualifier);
    }

    bool TraverseDecltypeType(DecltypeType* type, bool traverse_qualifier = true) {
        if (!type) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseDecltypeType(
            type, traverse_qualifier);
    }

    bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc tl, bool traverse_qualifier = true) {
        if (tl.isNull()) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseTypeOfExprTypeLoc(
            tl, traverse_qualifier);
    }

    bool TraverseTypeOfExprType(TypeOfExprType* type, bool traverse_qualifier = true) {
        if (!type) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseTypeOfExprType(
            type, traverse_qualifier);
    }

    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* expr) {
        if (!expr) return true;
        if (is_evaluated_vla_sizeof(expr)) {
            return RecursiveASTVisitor<ExtraSafetyGateVisitor>::
                TraverseUnaryExprOrTypeTraitExpr(expr);
        }
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseUnaryExprOrTypeTraitExpr(expr);
    }

    bool TraverseCXXTypeidExpr(CXXTypeidExpr* expr) {
        if (!expr) return true;
        if (!expr->isTypeOperand() && expr->isPotentiallyEvaluated()) {
            return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseCXXTypeidExpr(expr);
        }
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseCXXTypeidExpr(expr);
    }

    bool TraverseCallExpr(CallExpr* call) {
        if (!call) return true;
        if (call->isUnevaluatedBuiltinCall(context)) {
            UnevaluatedScope scope(unevaluated_depth);
            return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseCallExpr(call);
        }
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseCallExpr(call);
    }

    bool TraverseGenericSelectionExpr(GenericSelectionExpr* expr) {
        if (!expr) return true;
        {
            UnevaluatedScope scope(unevaluated_depth);
            if (expr->isExprPredicate()) {
                if (!TraverseStmt(expr->getControllingExpr())) return false;
            } else if (TypeSourceInfo* tsi = expr->getControllingType()) {
                if (!TraverseTypeLoc(tsi->getTypeLoc())) return false;
            }
        }
        for (const GenericSelectionExpr::Association assoc : expr->associations()) {
            if (TypeSourceInfo* tsi = assoc.getTypeSourceInfo()) {
                UnevaluatedScope scope(unevaluated_depth);
                if (!TraverseTypeLoc(tsi->getTypeLoc())) return false;
            }
            if (!expr->isResultDependent() && assoc.isSelected()) {
                if (!TraverseStmt(assoc.getAssociationExpr())) return false;
            }
        }
        return true;
    }

    bool TraverseChooseExpr(ChooseExpr* expr) {
        if (!expr) return true;
        if (Expr* cond = expr->getCond()) {
            if (!TraverseStmt(cond)) return false;
        }
        if (!expr->isConditionDependent()) {
            if (Expr* chosen = expr->getChosenSubExpr()) {
                if (!TraverseStmt(chosen)) return false;
            }
        }
        return true;
    }

    bool TraverseIfStmt(IfStmt* stmt) {
        if (!stmt) return true;
        if (stmt->isConstexpr()) {
            if (stmt->getInit() && !TraverseStmt(stmt->getInit())) return false;
            if (stmt->getConditionVariableDeclStmt() &&
                !TraverseStmt(stmt->getConditionVariableDeclStmt())) {
                return false;
            }
            if (stmt->getCond() && !TraverseStmt(stmt->getCond())) return false;
            if (auto selected = stmt->getNondiscardedCase(context)) {
                return !*selected || TraverseStmt(*selected);
            }
            // Dependent `if constexpr`: skip branches in the template pattern;
            // concrete instantiations will traverse their non-discarded case.
            return true;
        }
        return RecursiveASTVisitor<ExtraSafetyGateVisitor>::TraverseIfStmt(stmt);
    }

    // Keep lambda captures/init-captures in the enclosing (possibly unevaluated) context,
    // while resetting unevaluated_depth for the lambda's call operator parameters, body,
    // and generic specializations.
    bool TraverseLambdaExpr(LambdaExpr* lambda) {
        if (!lambda) return true;

        for (unsigned i = 0, n = lambda->capture_size(); i != n; ++i) {
            const LambdaCapture* capture = lambda->capture_begin() + i;
            if (capture->isExplicit()) {
                if (!TraverseLambdaCapture(lambda, capture, lambda->capture_init_begin()[i])) {
                    return false;
                }
            }
        }

        if (TemplateParameterList* tpl = lambda->getTemplateParameterList()) {
            for (NamedDecl* d : *tpl) {
                if (!TraverseDecl(d)) return false;
            }
            if (Expr* req = tpl->getRequiresClause()) {
                UnevaluatedScope scope(unevaluated_depth);
                if (!TraverseStmt(req)) return false;
            }
        }

        if (CXXMethodDecl* call_op = lambda->getCallOperator()) {
            if (TypeSourceInfo* tsi = call_op->getTypeSourceInfo()) {
                if (FunctionProtoTypeLoc proto =
                        tsi->getTypeLoc().getAsAdjusted<FunctionProtoTypeLoc>()) {
                    if (lambda->hasExplicitParameters()) {
                        EvaluatedScope scope(unevaluated_depth);
                        for (unsigned i = 0, n = proto.getNumParams(); i != n; ++i) {
                            if (!TraverseDecl(proto.getParam(i))) return false;
                        }
                    }

                    if (const FunctionProtoType* fpt = proto.getTypePtr()) {
                        for (const QualType& exc : fpt->exceptions()) {
                            if (!TraverseType(exc)) return false;
                        }
                        if (Expr* ne = fpt->getNoexceptExpr()) {
                            if (!TraverseStmt(ne)) return false;
                        }
                    }

                    if (lambda->hasExplicitResultType()) {
                        if (!TraverseTypeLoc(proto.getReturnLoc())) return false;
                    }
                }
            }
        }

        if (const Expr* trailing_req = lambda->getTrailingRequiresClause().ConstraintExpr) {
            UnevaluatedScope scope(unevaluated_depth);
            if (!TraverseStmt(const_cast<Expr*>(trailing_req))) return false;
        }

        {
            EvaluatedScope scope(unevaluated_depth);
            if (!WalkUpFromLambdaExpr(lambda)) return false;
            if (Stmt* body = lambda->getBody()) {
                if (!TraverseStmt(body)) return false;
            }
        }
        return true;
    }

    // Check 1: Ban const_cast.
    bool VisitCXXConstCastExpr(const CXXConstCastExpr* expr) {
        if (unevaluated_depth > 0 || !expr) return true;
        report(expr->getOperatorLoc(), expr->getSourceRange(), kConstCast, kWarnConstCast);
        return true;
    }

    void check_slicing_construct(const CXXConstructExpr* expr) {
        if (unevaluated_depth > 0 || !expr || expr->isTypeDependent() || expr->isValueDependent()) {
            return;
        }
        if (expr->getConstructionKind() != CXXConstructionKind::Complete) return;

        const CXXConstructorDecl* ctor = expr->getConstructor();
        if (!ctor || !ctor->isCopyOrMoveConstructor()) return;
        if (expr->getNumArgs() < 1) return;

        if (has_derived_to_base_conversion(expr->getArg(0))) {
            report(expr->getExprLoc(), expr->getSourceRange(), kObjectSlicing, kWarnObjectSlicing);
        }
    }

    void check_slicing_init_list_elem(const Expr* init, unsigned depth = 0) {
        if (!init || depth > 16) return;
        while (init) {
            if (const auto* fe = dyn_cast<FullExpr>(init)) {
                init = fe->getSubExpr();
                continue;
            }
            if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(init)) {
                init = bte->getSubExpr();
                continue;
            }
            if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(init)) {
                init = mte->getSubExpr();
                continue;
            }
            break;
        }
        if (!init) return;
        if (const auto* ctor_expr = dyn_cast<CXXConstructExpr>(init)) {
            check_slicing_construct(ctor_expr);
            return;
        }
        if (const auto* nested_ile = dyn_cast<InitListExpr>(init)) {
            const InitListExpr* sem =
                nested_ile->isSemanticForm() ? nested_ile : nested_ile->getSemanticForm();
            if (!sem) sem = nested_ile;
            for (const Expr* elem : sem->inits()) {
                check_slicing_init_list_elem(elem, depth + 1);
            }
        }
    }

    // Check 2a: Object slicing via copy/move constructor.
    bool VisitCXXConstructExpr(const CXXConstructExpr* expr) {
        if (unevaluated_depth > 0) return true;
        check_slicing_construct(expr);
        return true;
    }

    // Check 2a (aggregate/array init lists): RecursiveASTVisitor traverses only the syntactic
    // InitListExpr form, whereas element copy/move CXXConstructExprs live in the semantic form.
    bool VisitInitListExpr(const InitListExpr* expr) {
        if (unevaluated_depth > 0 || !expr || expr->isTypeDependent() || expr->isValueDependent()) {
            return true;
        }
        const InitListExpr* sem = expr->getSemanticForm();
        if (!sem || sem == expr) return true;
        for (const Expr* elem : sem->inits()) {
            check_slicing_init_list_elem(elem);
        }
        return true;
    }

    // Check 2b: Object slicing via copy/move assignment operator (`b = d`).
    bool VisitCXXOperatorCallExpr(const CXXOperatorCallExpr* expr) {
        if (unevaluated_depth > 0 || !expr || expr->isTypeDependent() || expr->isValueDependent()) {
            return true;
        }
        if (expr->getOperator() != OO_Equal || expr->getNumArgs() < 2) return true;

        const auto* method = dyn_cast_or_null<CXXMethodDecl>(expr->getDirectCallee());
        if (!method ||
            (!method->isCopyAssignmentOperator() && !method->isMoveAssignmentOperator())) {
            return true;
        }
        if (is_this_or_base_of_this(expr->getArg(0))) return true;

        if (has_derived_to_base_conversion(expr->getArg(1))) {
            report(expr->getOperatorLoc(),
                   expr->getSourceRange(),
                   kObjectSlicing,
                   kWarnObjectSlicing);
        }
        return true;
    }

    // Check 2c: Object slicing via explicit assignment call (`b.operator=(d)`).
    bool VisitCXXMemberCallExpr(const CXXMemberCallExpr* expr) {
        if (unevaluated_depth > 0 || !expr || expr->isTypeDependent() || expr->isValueDependent()) {
            return true;
        }
        if (expr->getNumArgs() < 1) return true;

        const CXXMethodDecl* method = expr->getMethodDecl();
        if (!method ||
            (!method->isCopyAssignmentOperator() && !method->isMoveAssignmentOperator())) {
            return true;
        }
        if (is_this_or_base_of_this(expr->getImplicitObjectArgument())) return true;

        if (has_derived_to_base_conversion(expr->getArg(0))) {
            report(expr->getExprLoc(), expr->getSourceRange(), kObjectSlicing, kWarnObjectSlicing);
        }
        return true;
    }

    // Check 3: Deleting polymorphic object through class without virtual destructor.
    bool VisitCXXDeleteExpr(const CXXDeleteExpr* expr) {
        if (unevaluated_depth > 0 || !expr || expr->isTypeDependent() || expr->isValueDependent()) {
            return true;
        }
        const QualType destroyed_ty = expr->getDestroyedType();
        if (destroyed_ty.isNull() || destroyed_ty->isDependentType()) return true;

        const CXXRecordDecl* rd = destroyed_ty->getAsCXXRecordDecl();
        if (!rd || !rd->hasDefinition() || !rd->isCompleteDefinition() || rd->isInvalidDecl()) {
            return true;
        }
        if (!rd->isPolymorphic()) return true;
        if (rd->hasAttr<FinalAttr>()) return true;

        const CXXDestructorDecl* dtor = rd->getDestructor();
        if (!dtor || !dtor->isVirtual()) {
            report(expr->getExprLoc(),
                   expr->getSourceRange(),
                   kPolymorphicNonVirtualDtor,
                   kWarnPolymorphicNonVirtualDtor);
        }
        return true;
    }

    // Checks 4, 5, 7, 9b: Call-based checks.
    bool VisitCallExpr(const CallExpr* call) {
        if (unevaluated_depth > 0 || !call || call->isTypeDependent() || call->isValueDependent()) {
            return true;
        }
        const FunctionDecl* fn = call->getDirectCallee();
        if (!fn) return true;

        // Check 4a: FormatAttr scanf functions/methods.
        for (const auto* attr : fn->specific_attrs<FormatAttr>()) {
            const llvm::StringRef arch = attr->getType() ? attr->getType()->getName() : "";
            if (arch != "scanf" && arch != "__scanf__") continue;
            const unsigned raw_idx = attr->getFormatIdx();
            unsigned arg_idx = 0;
            if (const auto* md = dyn_cast<CXXMethodDecl>(fn);
                md && md->isInstance() && isa<CXXMemberCallExpr>(call)) {
                if (raw_idx < 2) continue;
                arg_idx = raw_idx - 2;
            } else {
                if (raw_idx < 1) continue;
                arg_idx = raw_idx - 1;
            }
            check_scanf_format_arg(call, arg_idx);
        }

        if (!fn->getIdentifier() || !is_global_or_std_free_function(fn)) return true;

        const llvm::StringRef name = fn->getName();

        // Check 4b: Global/std scanf-family functions.
        if (const auto fmt_idx = scanf_format_arg_index(name)) {
            check_scanf_format_arg(call, *fmt_idx);
        }

        // Check 5: Weak PRNG.
        if (is_weak_prng(name)) {
            report(call->getExprLoc(), call->getSourceRange(), kWeakPrng, kWarnWeakPrng);
        }

        // Check 7a: memcpy with identical src and dst.
        if ((name == "memcpy" || name == "__builtin_memcpy") && call->getNumArgs() >= 3) {
            const AccessPath dst_path = extract_access_path(call->getArg(0));
            const AccessPath src_path = extract_access_path(call->getArg(1));
            if (dst_path == src_path) {
                report(call->getExprLoc(),
                       call->getSourceRange(),
                       kMemcpyIdentical,
                       kWarnMemcpyIdentical);
            }
        }

        // Check 7b: Transposed memset(dst, nonzero, 0).
        if ((name == "memset" || name == "__builtin_memset") && call->getNumArgs() >= 3) {
            const Expr* val_arg = call->getArg(1);
            const Expr* len_arg = call->getArg(2);
            if (val_arg && len_arg && !val_arg->isValueDependent() &&
                !len_arg->isValueDependent() && !val_arg->isTypeDependent() &&
                !len_arg->isTypeDependent() && !is_from_template_parm(len_arg)) {
                if (const auto len_val = len_arg->getIntegerConstantExpr(context)) {
                    if (len_val->isZero()) {
                        const auto val_int = val_arg->getIntegerConstantExpr(context);
                        if (!val_int || !val_int->isZero()) {
                            report(call->getExprLoc(),
                                   call->getSourceRange(),
                                   kMemsetZeroLength,
                                   kWarnMemsetZeroLength);
                        }
                    }
                }
            }
        }

        // Check 9b: Raw byte operation on struct with padding bytes.
        llvm::SmallVector<unsigned, 2> pad_arg_indices;
        if (name == "memcpy" || name == "__builtin_memcpy" || name == "memmove" ||
            name == "__builtin_memmove" || name == "write" || name == "send" ||
            name == "sendto") {
            if (call->getNumArgs() >= 2) pad_arg_indices.push_back(1);
        } else if (name == "memcmp" || name == "__builtin_memcmp") {
            if (call->getNumArgs() >= 2) {
                pad_arg_indices.push_back(0);
                pad_arg_indices.push_back(1);
            }
        } else if (name == "fwrite") {
            if (call->getNumArgs() >= 1) pad_arg_indices.push_back(0);
        }
        if (!pad_arg_indices.empty()) {
            const std::optional<uint64_t> op_len = eval_raw_byte_op_length(context, name, call);
            if (!op_len || *op_len > 0) {
                for (unsigned idx : pad_arg_indices) {
                    const RawByteRecordAccess access =
                        unwrap_raw_byte_ptr_to_record(context, call->getArg(idx));
                    if (!access.elem_ty.isNull() &&
                        record_has_padding_in_range(context, access, op_len)) {
                        report(call->getExprLoc(), call->getSourceRange(), kPaddingLeak,
                               kWarnPaddingLeak);
                        break;
                    }
                }
            }
        }

        return true;
    }

    static bool is_safecpp_internal_trap(const FunctionDecl* decl) {
        if (!decl || !decl->getIdentifier() || decl->getName() != "log_and_trap") return false;
        const auto* ns_detail = dyn_cast_or_null<NamespaceDecl>(decl->getDeclContext());
        if (!ns_detail || !ns_detail->getIdentifier() || ns_detail->getName() != "detail") {
            return false;
        }
        const auto* ns_safecpp = dyn_cast_or_null<NamespaceDecl>(ns_detail->getParent());
        return ns_safecpp && ns_safecpp->getIdentifier() && ns_safecpp->getName() == "safecpp";
    }

    // Check 6 (functions/methods) + Checks 8 & 9a (CFG per function).
    bool VisitFunctionDecl(const FunctionDecl* decl) {
        if (unevaluated_depth > 0 || !decl) return true;
        if (!decl->isImplicit() && decl->isVariadic() && decl->doesThisDeclarationHaveABody() &&
            !is_safecpp_internal_trap(decl)) {
            bool is_lambda_op = false;
            if (const auto* md = dyn_cast<CXXMethodDecl>(decl)) {
                if (md->getParent() && md->getParent()->isLambda()) {
                    is_lambda_op = true;
                }
            }
            if (!is_lambda_op) {
                report(decl->getLocation(),
                       decl->getNameInfo().getSourceRange(),
                       kVariadicDef,
                       kWarnVariadicDef);
            }
        }
        analyze_function_cfg(decl);
        return true;
    }

    // Check 6 (variadic lambdas) + generic lambda traversal + non-generic lambda CFG.
    bool VisitLambdaExpr(const LambdaExpr* lambda) {
        if (!lambda) return true;
        if (const CXXMethodDecl* op = lambda->getCallOperator()) {
            if (op->isVariadic()) {
                report(lambda->getBeginLoc(),
                       lambda->getIntroducerRange(),
                       kVariadicDef,
                       kWarnVariadicDef);
            }
            if (!op->isDependentContext()) {
                analyze_function_cfg(op);
            }
        }
        const FunctionTemplateDecl* tmpl = lambda->getDependentCallOperator();
        if (!tmpl) {
            if (const CXXMethodDecl* op = lambda->getCallOperator()) {
                tmpl = op->getDescribedFunctionTemplate();
            }
        }
        if (tmpl) {
            for (FunctionDecl* spec : tmpl->specializations()) {
                if (!spec || !spec->doesThisDeclarationHaveABody()) continue;
                if (!visited_lambda_specs.insert(spec->getCanonicalDecl()).second) continue;
                TraverseDecl(spec);
            }
        }
        return true;
    }
};

using ExtraSafetyGateAction = safecpp_plugin::GateAction<ExtraSafetyGateVisitor>;

static FrontendPluginRegistry::Add<ExtraSafetyGateAction> safecpp_extra_safety_gate_registration(
    "safecpp-extra-safety-gate",
    "Detect const_cast, object slicing, non-virtual polymorphic delete, unbounded scanf, "
    "weak PRNG, C-style variadic functions, memcpy/memset bugs, unchecked optional/expected "
    "unwraps, SAFECPP_OUT_PARAM misses, and struct padding leaks");

}  // namespace
