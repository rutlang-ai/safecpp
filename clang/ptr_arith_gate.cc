#include "gate_common.h"

#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/StmtCXX.h"
#include "clang/AST/Type.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/APSInt.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/StringRef.h"

#include <algorithm>
#include <string>
#include <utility>

namespace {

using namespace clang;

enum DiagKind : unsigned {
    kPtrArith = 1,
    kPtrIncDec = 2,
    kPtrSubscript = 3,
    kConstArrayOob = 4,
};

const ConstantArrayType* get_constant_array_base(const ASTContext& ctx, const Expr* expr) {
    while (expr) {
        expr = expr->IgnoreParens();
        if (const auto* cat = ctx.getAsConstantArrayType(expr->getType())) {
            return cat;
        }
        if (const auto* ice = dyn_cast<ImplicitCastExpr>(expr)) {
            const CastKind ck = ice->getCastKind();
            if (ck == CK_ArrayToPointerDecay || ck == CK_NoOp || ck == CK_LValueToRValue) {
                expr = ice->getSubExpr();
                continue;
            }
        }
        break;
    }
    return nullptr;
}

bool is_in_array_bounds(const llvm::APSInt& val, const llvm::APInt& size, bool allow_end) {
    if (val.isSigned() && val.isNegative()) return false;
    const unsigned width = std::max(val.getBitWidth(), size.getBitWidth());
    const llvm::APInt uval = val.zextOrTrunc(width);
    const llvm::APInt usize = size.zextOrTrunc(width);
    return allow_end ? uval.ule(usize) : uval.ult(usize);
}

class PtrArithGateVisitor : public RecursiveASTVisitor<PtrArithGateVisitor> {
    ASTContext& context;
    std::string checkout;
    llvm::DenseSet<std::pair<unsigned, unsigned>> reported;
    const ArraySubscriptExpr* addr_of_subscript = nullptr;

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

public:
    static constexpr llvm::StringLiteral gate_name = "ptr-arith";
    safecpp_plugin::GateWarnings warnings;

    PtrArithGateVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    // Skip unevaluated operands (sizeof/alignof, decltype, typeof, noexcept, requires,
    // concepts, unevaluated typeid/builtins, expression traits, and unselected _Generic
    // branches). Preserve sizeof checks when the operand is a VLA (which is evaluated).
    bool TraverseConceptDecl(ConceptDecl*) { return true; }
    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
    bool TraverseRequiresExpr(RequiresExpr*) { return true; }
    bool TraverseExpressionTraitExpr(ExpressionTraitExpr*) { return true; }
    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
    bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
    bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
    bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }

    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* expr) {
        if (!expr) return true;
        if (expr->getKind() == UETT_SizeOf) {
            const QualType arg_ty =
                expr->isArgumentType()
                    ? expr->getArgumentType()
                    : (expr->getArgumentExpr() ? expr->getArgumentExpr()->getType() : QualType());
            if (!arg_ty.isNull() && !arg_ty->isDependentType() &&
                arg_ty.getNonReferenceType()->isArrayType() &&
                arg_ty->isVariablyModifiedType()) {
                return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseUnaryExprOrTypeTraitExpr(
                    expr);
            }
        }
        return true;
    }

    bool TraverseCXXTypeidExpr(CXXTypeidExpr* expr) {
        if (!expr || expr->isTypeOperand() || !expr->isPotentiallyEvaluated()) return true;
        return TraverseStmt(expr->getExprOperand());
    }

    bool TraverseCallExpr(CallExpr* call) {
        if (!call) return true;
        if (call->isUnevaluatedBuiltinCall(context)) return true;
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseCallExpr(call);
    }

    bool TraverseGenericSelectionExpr(GenericSelectionExpr* expr) {
        if (!expr || expr->isResultDependent()) return true;
        return TraverseStmt(expr->getResultExpr());
    }

    // Track direct `&a[i]` (skipping parentheses) so one-past-the-end `&a[N]` is allowed
    // without relaxing nested subscript expressions or actual element accesses.
    bool TraverseUnaryOperator(UnaryOperator* uo) {
        if (!uo) return true;
        if (uo->getOpcode() == UO_AddrOf) {
            const ArraySubscriptExpr* target = nullptr;
            if (const Expr* sub = uo->getSubExpr()) {
                target = dyn_cast<ArraySubscriptExpr>(sub->IgnoreParens());
            }
            const ArraySubscriptExpr* prev = addr_of_subscript;
            addr_of_subscript = target;
            const bool ok = RecursiveASTVisitor<PtrArithGateVisitor>::TraverseUnaryOperator(uo);
            addr_of_subscript = prev;
            return ok;
        }
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseUnaryOperator(uo);
    }

    // Generic lambdas store instantiated call operators on the implicit closure class,
    // which RecursiveASTVisitor skips unless shouldVisitImplicitCode() is enabled.
    bool VisitLambdaExpr(const LambdaExpr* lambda) {
        if (!lambda) return true;
        if (FunctionTemplateDecl* ftd = lambda->getDependentCallOperator()) {
            for (FunctionDecl* spec : ftd->specializations()) {
                if (spec && spec->hasBody()) {
                    if (!TraverseStmt(spec->getBody())) return false;
                }
            }
        }
        return true;
    }

    // Traverse only user-written parts of range-based for loops so compiler-synthesized
    // pointer increments (`++__begin1`) over C arrays do not produce false positives.
    bool TraverseCXXForRangeStmt(CXXForRangeStmt* stmt) {
        if (!stmt) return true;
        if (Stmt* init = stmt->getInit()) {
            if (!TraverseStmt(init)) return false;
        }
        if (Expr* range_init = stmt->getRangeInit()) {
            if (!TraverseStmt(range_init)) return false;
        }
        if (VarDecl* loop_var = stmt->getLoopVariable()) {
            if (!TraverseDecl(loop_var)) return false;
        }
        if (Stmt* body = stmt->getBody()) {
            if (!TraverseStmt(body)) return false;
        }
        return true;
    }

    bool VisitBinaryOperator(const BinaryOperator* bo) {
        if (!bo || bo->isTypeDependent() || bo->isValueDependent()) return true;

        const BinaryOperatorKind op = bo->getOpcode();
        if (op != BO_Add && op != BO_Sub && op != BO_AddAssign && op != BO_SubAssign) {
            return true;
        }

        const Expr* lhs = bo->getLHS();
        const Expr* rhs = bo->getRHS();
        if (!lhs || !rhs || lhs->isTypeDependent() || rhs->isTypeDependent()) return true;

        const bool lhs_ptr = lhs->getType()->isPointerType();
        const bool rhs_ptr = rhs->getType()->isPointerType();
        const bool lhs_int = lhs->getType()->isIntegralOrUnscopedEnumerationType();
        const bool rhs_int = rhs->getType()->isIntegralOrUnscopedEnumerationType();

        // Pointer difference (p1 - p2 -> ptrdiff_t) is allowed.
        if (op == BO_Sub && lhs_ptr && rhs_ptr) return true;

        const Expr* ptr_expr = nullptr;
        const Expr* int_expr = nullptr;
        if (lhs_ptr && rhs_int) {
            ptr_expr = lhs;
            int_expr = rhs;
        } else if (op == BO_Add && lhs_int && rhs_ptr) {
            ptr_expr = rhs;
            int_expr = lhs;
        } else {
            return true;
        }

        // Allow ConstantArrayType decay `arr + K` / `K + arr` when K is a compile-time
        // constant in [0, N] (e.g., end-iterator idiom `std::sort(arr, arr + N)`).
        if (op == BO_Add) {
            if (const ConstantArrayType* cat = get_constant_array_base(context, ptr_expr)) {
                if (!int_expr->isValueDependent()) {
                    if (const auto offset = int_expr->getIntegerConstantExpr(context)) {
                        if (is_in_array_bounds(*offset, cat->getSize(), /*allow_end=*/true)) {
                            return true;
                        }
                    }
                }
            }
        }

        report(bo->getOperatorLoc(),
               bo->getSourceRange(),
               kPtrArith,
               "raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int");
        return true;
    }

    bool VisitUnaryOperator(const UnaryOperator* uo) {
        if (!uo || uo->isTypeDependent() || uo->isValueDependent()) return true;

        const UnaryOperatorKind op = uo->getOpcode();
        if (op != UO_PreInc && op != UO_PostInc && op != UO_PreDec && op != UO_PostDec) {
            return true;
        }

        const Expr* sub = uo->getSubExpr();
        if (!sub || sub->isTypeDependent()) return true;
        if (!sub->getType()->isPointerType()) return true;

        report(uo->getOperatorLoc(),
               uo->getSourceRange(),
               kPtrIncDec,
               "raw pointer increment or decrement risks out-of-bounds memory access");
        return true;
    }

    bool VisitArraySubscriptExpr(const ArraySubscriptExpr* ase) {
        if (!ase || ase->isTypeDependent() || ase->isValueDependent()) return true;

        const Expr* base = ase->getBase();
        const Expr* idx = ase->getIdx();
        if (!base || !idx || base->isTypeDependent() || idx->isTypeDependent()) return true;

        const SourceLocation loc =
            ase->getRBracketLoc().isValid() ? ase->getRBracketLoc() : ase->getExprLoc();

        if (const ConstantArrayType* cat = get_constant_array_base(context, base)) {
            if (!idx->isValueDependent()) {
                if (const auto val = idx->getIntegerConstantExpr(context)) {
                    const bool allow_end = (ase == addr_of_subscript);
                    if (!is_in_array_bounds(*val, cat->getSize(), allow_end)) {
                        report(loc,
                               ase->getSourceRange(),
                               kConstArrayOob,
                               "constant array index out of bounds");
                    }
                }
            }
            return true;
        }

        if (base->getType()->isPointerType()) {
            report(loc,
                   ase->getSourceRange(),
                   kPtrSubscript,
                   "subscripting raw pointer without bounds; use bounded span or range_int");
        }
        return true;
    }
};

using PtrArithGateAction = safecpp_plugin::GateAction<PtrArithGateVisitor>;

static FrontendPluginRegistry::Add<PtrArithGateAction> safecpp_ptr_arith_gate_registration(
    "safecpp-ptr-arith-gate",
    "Detect raw pointer arithmetic, increment/decrement, raw pointer subscripting, and constant array out-of-bounds indexing");

}  // namespace
