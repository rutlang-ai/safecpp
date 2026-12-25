// Sensitive data and log-redaction gate (roadmap #12):
// - Flags passing unredacted `SAFECPP_SENSITIVE` values, fields, or expressions
//   directly to `SAFECPP_LOG_SINK` functions/methods/parameters without going
//   through a `SAFECPP_REDACTED` wrapper.
// - Flags assigning unredacted `SAFECPP_SENSITIVE` data into a `SAFECPP_LOG_SINK` field.
class SensitiveDataVisitor : public RecursiveASTVisitor<SensitiveDataVisitor> {
    ASTContext& context;
    std::string checkout;
    std::set<std::pair<unsigned, std::string>> reported;

    static bool has_annot(const Decl* decl, llvm::StringRef tag) {
        if (!decl) return false;
        for (const auto* attr : decl->specific_attrs<AnnotateAttr>())
            if (attr->getAnnotation() == tag) return true;
        return false;
    }

    static bool record_has_annot(const CXXRecordDecl* rec, llvm::StringRef tag) {
        if (!rec) return false;
        const auto* def = rec->getDefinition();
        const auto* target = def ? def : rec;
        if (has_annot(target, tag)) return true;
        if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(target)) {
            if (const auto* tmpl = spec->getSpecializedTemplate())
                if (has_annot(tmpl->getTemplatedDecl(), tag)) return true;
        }
        return false;
    }

    bool in_scope(SourceLocation loc) const {
        const auto& source = context.getSourceManager();
        loc = source.getExpansionLoc(loc);
        if (loc.isInvalid() || source.isInSystemHeader(loc)) return false;
        const auto file = source.getFileEntryRefForID(source.getFileID(loc));
        if (!file) return false;
        if (checkout.empty()) return true;
        auto runtime = [&](llvm::StringRef path) {
            return path.consume_front(checkout) && path.consume_front("/") &&
                   (path.starts_with("src/runtime/") || path.starts_with("include/rut/runtime/"));
        };
        return runtime(file->getName()) || runtime(file->getFileEntry().tryGetRealPathName());
    }

    void report(SourceRange range, const std::string& reason) {
        const auto& sm = context.getSourceManager();
        const SourceLocation loc = sm.getExpansionLoc(range.getBegin());
        if (!in_scope(loc)) return;
        if (!reported.emplace(loc.getRawEncoding(), reason).second) return;
        warnings.report(context, loc, ("[sensitive] " + reason).c_str(),
                        sm.getExpansionRange(range));
    }

    static bool is_sensitive_type(QualType type) {
        type = type.getNonReferenceType().getCanonicalType();
        if (type->isPointerType()) type = type->getPointeeType();
        return record_has_annot(type->getAsCXXRecordDecl(), "safecpp.sensitive");
    }

    static bool expr_is_sensitive(const Expr* expr, unsigned depth = 0) {
        if (!expr || depth > 24) return false;
        expr = expr->IgnoreParenImpCasts();
        if (const auto* cleanups = dyn_cast<ExprWithCleanups>(expr))
            return expr_is_sensitive(cleanups->getSubExpr(), depth + 1);
        if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(expr))
            return expr_is_sensitive(mat->getSubExpr(), depth + 1);

        // An explicit SAFECPP_REDACTED call sanitizes its subexpressions for logging.
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const auto* callee = call->getDirectCallee()) {
                if (has_annot(callee, "safecpp.redacted")) return false;
                if (has_annot(callee, "safecpp.sensitive")) return true;
            }
            if (is_sensitive_type(call->getType())) return true;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                if (expr_is_sensitive(mcall->getImplicitObjectArgument(), depth + 1)) return true;
            }
            for (const Expr* arg : call->arguments()) {
                if (expr_is_sensitive(arg, depth + 1)) return true;
            }
            return false;
        }

        if (is_sensitive_type(expr->getType())) return true;

        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (has_annot(ref->getDecl(), "safecpp.sensitive")) return true;
            return false;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
            if (has_annot(mem->getMemberDecl(), "safecpp.sensitive")) return true;
            return expr_is_sensitive(mem->getBase(), depth + 1);
        }
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr))
            return expr_is_sensitive(cast->getSubExpr(), depth + 1);
        if (const auto* cond = dyn_cast<AbstractConditionalOperator>(expr))
            return expr_is_sensitive(cond->getTrueExpr(), depth + 1) ||
                   expr_is_sensitive(cond->getFalseExpr(), depth + 1);
        if (const auto* uop = dyn_cast<UnaryOperator>(expr))
            return expr_is_sensitive(uop->getSubExpr(), depth + 1);
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr))
            return expr_is_sensitive(sub->getBase(), depth + 1);
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma) return expr_is_sensitive(bin->getRHS(), depth + 1);
            return expr_is_sensitive(bin->getLHS(), depth + 1) ||
                   expr_is_sensitive(bin->getRHS(), depth + 1);
        }
        return false;
    }

public:
    static constexpr llvm::StringLiteral gate_name = "sensitive";
    UafWarnings warnings;

    SensitiveDataVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    bool VisitCallExpr(const CallExpr* call) {
        if (!in_scope(call->getExprLoc())) return true;
        const auto* callee = call->getDirectCallee();
        if (!callee) return true;
        const bool whole_sink = has_annot(callee, "safecpp.log_sink");
        const unsigned num_params = callee->getNumParams();
        for (unsigned i = 0; i < call->getNumArgs(); ++i) {
            const bool param_sink =
                whole_sink || (i < num_params && has_annot(callee->getParamDecl(i), "safecpp.log_sink"));
            if (!param_sink) continue;
            if (expr_is_sensitive(call->getArg(i))) {
                report(call->getArg(i)->getSourceRange(),
                       "unredacted sensitive value passed to log sink");
            }
        }
        return true;
    }

    bool VisitBinaryOperator(const BinaryOperator* op) {
        if (!op->isAssignmentOp() || !in_scope(op->getOperatorLoc())) return true;
        const Expr* lhs = op->getLHS()->IgnoreParenImpCasts();
        bool lhs_sink = false;
        if (const auto* mem = dyn_cast<MemberExpr>(lhs))
            lhs_sink = has_annot(mem->getMemberDecl(), "safecpp.log_sink");
        else if (const auto* ref = dyn_cast<DeclRefExpr>(lhs))
            lhs_sink = has_annot(ref->getDecl(), "safecpp.log_sink");
        if (lhs_sink && expr_is_sensitive(op->getRHS())) {
            report(op->getRHS()->getSourceRange(),
                   "unredacted sensitive value assigned to log sink field");
        }
        return true;
    }
};
