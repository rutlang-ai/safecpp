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
    llvm::DenseSet<const Expr*> visited_default_args;
    const ArraySubscriptExpr* addr_of_subscript = nullptr;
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
        warnings.report(context, exp_loc, message, sm.getExpansionRange(range));
    }

public:
    static constexpr llvm::StringLiteral gate_name = "ptr-arith";
    safecpp_plugin::GateWarnings warnings;

    PtrArithGateVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    // Track unevaluated operand depth (sizeof/alignof, decltype, typeof, noexcept,
    // requires, concepts, unevaluated typeid/builtins, expression traits, and unselected
    // _Generic branches) instead of pruning the entire subtree. That suppresses diagnostics
    // on unevaluated pointer expressions while allowing C++20+ lambdas defined inside
    // unevaluated operands (e.g. `using Access = decltype([](int* p) { return p[0]; });`)
    // to still check their potentially-evaluated call operator bodies. Preserve sizeof
    // checks when the operand is a VLA (which is evaluated).
    bool TraverseConceptDecl(ConceptDecl* decl) {
        if (!decl) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseConceptDecl(decl);
    }

    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr* expr) {
        if (!expr) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseCXXNoexceptExpr(expr);
    }

    bool TraverseRequiresExpr(RequiresExpr* expr) {
        if (!expr) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseRequiresExpr(expr);
    }

    bool TraverseExpressionTraitExpr(ExpressionTraitExpr* expr) {
        if (!expr) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseExpressionTraitExpr(expr);
    }

    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc tl, bool traverse_qualifier = true) {
        if (tl.isNull()) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseDecltypeTypeLoc(
            tl, traverse_qualifier);
    }

    bool TraverseDecltypeType(DecltypeType* type, bool traverse_qualifier = true) {
        if (!type) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseDecltypeType(
            type, traverse_qualifier);
    }

    bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc tl, bool traverse_qualifier = true) {
        if (tl.isNull()) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseTypeOfExprTypeLoc(
            tl, traverse_qualifier);
    }

    bool TraverseTypeOfExprType(TypeOfExprType* type, bool traverse_qualifier = true) {
        if (!type) return true;
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseTypeOfExprType(
            type, traverse_qualifier);
    }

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
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseUnaryExprOrTypeTraitExpr(expr);
    }

    bool TraverseCXXTypeidExpr(CXXTypeidExpr* expr) {
        if (!expr) return true;
        if (!expr->isTypeOperand() && expr->isPotentiallyEvaluated()) {
            return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseCXXTypeidExpr(expr);
        }
        UnevaluatedScope scope(unevaluated_depth);
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseCXXTypeidExpr(expr);
    }

    bool TraverseCallExpr(CallExpr* call) {
        if (!call) return true;
        if (call->isUnevaluatedBuiltinCall(context)) {
            UnevaluatedScope scope(unevaluated_depth);
            return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseCallExpr(call);
        }
        return RecursiveASTVisitor<PtrArithGateVisitor>::TraverseCallExpr(call);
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
            } else {
                UnevaluatedScope scope(unevaluated_depth);
                if (!TraverseStmt(assoc.getAssociationExpr())) return false;
            }
        }
        return true;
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

    // Keep lambda captures/init-captures in the enclosing (possibly unevaluated) context,
    // while resetting unevaluated_depth for the lambda's call operator body and parameters
    // (including generic lambda specializations, which live on the implicit closure class).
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
            if (Stmt* body = lambda->getBody()) {
                if (!TraverseStmt(body)) return false;
            }
            if (FunctionTemplateDecl* ftd = lambda->getDependentCallOperator()) {
                for (FunctionDecl* spec : ftd->specializations()) {
                    if (!spec) continue;
                    for (ParmVarDecl* param : spec->parameters()) {
                        if (!TraverseDecl(param)) return false;
                    }
                    if (spec->hasBody()) {
                        if (!TraverseStmt(spec->getBody())) return false;
                    }
                }
            }
        }
        return true;
    }

    // Default argument expressions are skipped by RecursiveASTVisitor when
    // shouldVisitImplicitCode() is false, so traverse evaluated call-site default
    // arguments (including rewritten or on-demand instantiated template default args)
    // once per AST node; diagnostics are deduplicated by expansion location.
    bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* expr) {
        if (!expr) return true;
        if (!RecursiveASTVisitor<PtrArithGateVisitor>::TraverseCXXDefaultArgExpr(expr)) {
            return false;
        }
        if (unevaluated_depth == 0) {
            Expr* default_expr = nullptr;
            if (expr->hasRewrittenInit()) {
                default_expr = expr->getRewrittenExpr();
            } else if (const ParmVarDecl* param = expr->getParam();
                       param && param->hasDefaultArg() &&
                       !param->hasUnparsedDefaultArg() &&
                       !param->hasUninstantiatedDefaultArg()) {
                default_expr = expr->getExpr();
            }
            if (default_expr && visited_default_args.insert(default_expr).second) {
                if (!TraverseStmt(default_expr)) return false;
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
        if (unevaluated_depth > 0 || !bo || bo->isTypeDependent() || bo->isValueDependent()) {
            return true;
        }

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
        if (unevaluated_depth > 0 || !uo || uo->isTypeDependent() || uo->isValueDependent()) {
            return true;
        }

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
        if (unevaluated_depth > 0 || !ase || ase->isTypeDependent() || ase->isValueDependent()) {
            return true;
        }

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
