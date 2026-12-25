// Sensitive data and log-redaction gate (roadmap #12):
// - Intraprocedural CFG may-taint dataflow over local variables and parameters
//   initialized or assigned from `SAFECPP_SENSITIVE` values, fields, or out-params
//   of sensitive receivers (e.g. `sensitive_value::try_forward`).
// - Flags unredacted sensitive expressions passed to `SAFECPP_LOG_SINK` functions,
//   member methods, or parameters, assigned to `SAFECPP_LOG_SINK` fields, or used
//   in aggregate initializers targeting `SAFECPP_LOG_SINK` fields.
// - Propagates taint into nested lambda captures and clears taint when a plain
//   local variable is overwritten with non-sensitive data.
class SensitiveDataVisitor : public RecursiveASTVisitor<SensitiveDataVisitor> {
    ASTContext& context;
    std::string checkout;
    struct RefCapture {
        const VarDecl* captured;
        const Expr* init;
    };

    std::set<std::pair<unsigned, std::string>> reported;
    std::map<const FunctionDecl*, std::set<const VarDecl*>> analyzed_entry_taint;
    std::map<const CXXRecordDecl*, std::set<const VarDecl*>> lambda_captured_taint;
    std::map<const CXXRecordDecl*, llvm::SmallVector<RefCapture, 4>> lambda_ref_captures;

    using TaintSet = std::set<const VarDecl*>;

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

    static bool is_intrinsically_sensitive_decl(const ValueDecl* decl) {
        if (!decl) return false;
        return has_annot(decl, "safecpp.sensitive") || is_sensitive_type(decl->getType());
    }

    static const VarDecl* canonical_local_var(const VarDecl* var) {
        if (!var) return nullptr;
        llvm::SmallPtrSet<const VarDecl*, 8> seen;
        const VarDecl* cur = var;
        for (unsigned depth = 0; cur && depth < 16; ++depth) {
            if (!seen.insert(cur).second) return cur;
            if (!cur->getType()->isReferenceType() || !cur->hasLocalStorage() || !cur->hasInit())
                return cur;
            const Expr* init = cur->getInit()->IgnoreParenImpCasts();
            const auto* ref = dyn_cast<DeclRefExpr>(init);
            if (!ref) return cur;
            const auto* target = dyn_cast<VarDecl>(ref->getDecl());
            if (!target) return cur;
            cur = target;
        }
        return cur;
    }

    static const VarDecl* direct_var(const Expr* expr) {
        if (!expr) return nullptr;
        expr = expr->IgnoreParenImpCasts();
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr))
            return canonical_local_var(dyn_cast<VarDecl>(ref->getDecl()));
        return nullptr;
    }

    static const VarDecl* address_of_var(const Expr* expr) {
        if (!expr) return nullptr;
        expr = expr->IgnoreParenImpCasts();
        if (const auto* uop = dyn_cast<UnaryOperator>(expr); uop && uop->getOpcode() == UO_AddrOf)
            return direct_var(uop->getSubExpr());
        return nullptr;
    }

    static bool expr_is_sensitive(const Expr* expr, const TaintSet& tainted, unsigned depth = 0) {
        if (!expr || depth > 24) return false;
        expr = expr->IgnoreParenImpCasts();
        if (const auto* cleanups = dyn_cast<ExprWithCleanups>(expr))
            return expr_is_sensitive(cleanups->getSubExpr(), tainted, depth + 1);
        if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(expr))
            return expr_is_sensitive(mat->getSubExpr(), tainted, depth + 1);

        // An explicit SAFECPP_REDACTED call sanitizes its subexpressions for logging.
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            if (const auto* callee = call->getDirectCallee()) {
                if (has_annot(callee, "safecpp.redacted")) return false;
                if (has_annot(callee, "safecpp.sensitive")) return true;
            }
            if (is_sensitive_type(call->getType())) return true;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                if (expr_is_sensitive(mcall->getImplicitObjectArgument(), tainted, depth + 1))
                    return true;
            }
            for (const Expr* arg : call->arguments()) {
                if (expr_is_sensitive(arg, tainted, depth + 1)) return true;
            }
            return false;
        }

        if (is_sensitive_type(expr->getType())) return true;

        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (has_annot(ref->getDecl(), "safecpp.sensitive")) return true;
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                const auto* canonical = canonical_local_var(var);
                if (tainted.count(var) || (canonical && tainted.count(canonical))) return true;
            }
            return false;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
            if (has_annot(mem->getMemberDecl(), "safecpp.sensitive")) return true;
            return expr_is_sensitive(mem->getBase(), tainted, depth + 1);
        }
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr))
            return expr_is_sensitive(cast->getSubExpr(), tainted, depth + 1);
        if (const auto* cond = dyn_cast<AbstractConditionalOperator>(expr))
            return expr_is_sensitive(cond->getTrueExpr(), tainted, depth + 1) ||
                   expr_is_sensitive(cond->getFalseExpr(), tainted, depth + 1);
        if (const auto* uop = dyn_cast<UnaryOperator>(expr))
            return expr_is_sensitive(uop->getSubExpr(), tainted, depth + 1);
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr))
            return expr_is_sensitive(sub->getBase(), tainted, depth + 1);
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma)
                return expr_is_sensitive(bin->getRHS(), tainted, depth + 1);
            return expr_is_sensitive(bin->getLHS(), tainted, depth + 1) ||
                   expr_is_sensitive(bin->getRHS(), tainted, depth + 1);
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            for (const Expr* arg : ctor->arguments())
                if (expr_is_sensitive(arg, tainted, depth + 1)) return true;
            return false;
        }
        if (const auto* list = dyn_cast<InitListExpr>(expr)) {
            for (const Expr* init : list->inits())
                if (expr_is_sensitive(init, tainted, depth + 1)) return true;
            return false;
        }
        return false;
    }

    void check_init_list(const InitListExpr* list, const TaintSet& state, bool diagnose) {
        if (!diagnose || !list) return;
        const auto* rec = list->getType()->getAsCXXRecordDecl();
        if (!rec || !rec->hasDefinition()) return;
        unsigned idx = 0;
        for (const auto* field : rec->getDefinition()->fields()) {
            if (field->isUnnamedBitField()) continue;
            if (idx >= list->getNumInits()) break;
            const Expr* init = list->getInit(idx++);
            if (has_annot(field, "safecpp.log_sink") && expr_is_sensitive(init, state)) {
                report(init->getSourceRange(),
                       "unredacted sensitive value assigned to log sink field");
            }
        }
    }

    static const LambdaExpr* unwrap_lambda(const Expr* expr) {
        while (expr) {
            expr = expr->IgnoreParenImpCasts();
            if (const auto* cleanups = dyn_cast<ExprWithCleanups>(expr)) {
                expr = cleanups->getSubExpr();
                continue;
            }
            if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(expr)) {
                expr = mat->getSubExpr();
                continue;
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr);
                ctor && ctor->getNumArgs() == 1) {
                expr = ctor->getArg(0);
                continue;
            }
            return dyn_cast<LambdaExpr>(expr);
        }
        return nullptr;
    }

    void process_lambda(const LambdaExpr* lambda, const TaintSet& state) {
        if (!lambda) return;
        const auto* closure = lambda->getLambdaClass();
        if (!closure) return;
        auto [ref_it, record_refs] = lambda_ref_captures.try_emplace(closure);
        auto init_it = lambda->capture_init_begin();
        for (const auto& cap : lambda->captures()) {
            const Expr* init = init_it != lambda->capture_init_end() ? *init_it++ : nullptr;
            if (!cap.capturesVariable()) continue;
            const auto* captured = dyn_cast<VarDecl>(cap.getCapturedVar());
            if (!captured) continue;
            if (record_refs && cap.getCaptureKind() == LCK_ByRef) {
                ref_it->second.push_back({captured, init});
            }
            const auto* canonical = canonical_local_var(captured);
            const bool tainted =
                (init && expr_is_sensitive(init, state)) || state.count(captured) ||
                (canonical && state.count(canonical)) ||
                is_intrinsically_sensitive_decl(captured);
            if (tainted) {
                lambda_captured_taint[closure].insert(captured);
                if (canonical) lambda_captured_taint[closure].insert(canonical);
            }
        }
        if (const auto* call_op = lambda->getCallOperator()) analyze_function(call_op);
    }

    void refresh_lambda_ref_taint(const CXXRecordDecl* closure, const TaintSet& state,
                                  const FunctionDecl* call_op = nullptr) {
        if (!closure || !closure->isLambda()) return;
        auto ref_it = lambda_ref_captures.find(closure);
        if (ref_it == lambda_ref_captures.end()) return;
        bool changed = false;
        auto& taint = lambda_captured_taint[closure];
        for (const auto& rc : ref_it->second) {
            const auto* canonical = canonical_local_var(rc.captured);
            const bool now_tainted = (rc.init && expr_is_sensitive(rc.init, state)) ||
                                     state.count(rc.captured) ||
                                     (canonical && state.count(canonical));
            if (now_tainted) {
                if (taint.insert(rc.captured).second) changed = true;
                if (canonical && taint.insert(canonical).second) changed = true;
            }
        }
        if (!changed) return;
        if (call_op)
            analyze_function(call_op);
        else if (const auto* op = closure->getLambdaCallOperator())
            analyze_function(op);
    }

    void refresh_lambda_calls_in_stmt(const Stmt* stmt, const TaintSet& state,
                                      unsigned depth = 0) {
        if (!stmt || depth > 24 || isa<LambdaExpr>(stmt)) return;
        if (const auto* call = dyn_cast<CallExpr>(stmt)) {
            if (const auto* callee = call->getDirectCallee()) {
                if (const auto* m = dyn_cast<CXXMethodDecl>(callee);
                    m && m->getParent() && m->getParent()->isLambda()) {
                    refresh_lambda_ref_taint(m->getParent(), state, m);
                }
            }
            for (const Expr* arg : call->arguments()) {
                const QualType t = arg->getType().getNonReferenceType().getCanonicalType();
                if (const auto* rec = t->getAsCXXRecordDecl(); rec && rec->isLambda()) {
                    refresh_lambda_ref_taint(rec, state);
                }
            }
        }
        for (const Stmt* child : stmt->children())
            refresh_lambda_calls_in_stmt(child, state, depth + 1);
    }

    void transfer_stmt(const Stmt* stmt, TaintSet& state, bool diagnose) {
        if (!stmt) return;
        if (const auto* decl_stmt = dyn_cast<DeclStmt>(stmt)) {
            for (const Decl* d : decl_stmt->decls()) {
                const auto* var = dyn_cast<VarDecl>(d);
                if (!var) continue;
                if (const Expr* init = var->getInit()) {
                    if (const auto* lambda = unwrap_lambda(init))
                        process_lambda(lambda, state);
                    else
                        refresh_lambda_calls_in_stmt(init, state);
                    if (var->getType()->isReferenceType()) {
                        const auto* base = canonical_local_var(var);
                        if (base && base != var) {
                            // Reference alias shares its referent's taint; do not overwrite base.
                            if (is_intrinsically_sensitive_decl(var)) state.insert(base);
                        } else if (is_intrinsically_sensitive_decl(var) ||
                                   expr_is_sensitive(init, state)) {
                            state.insert(var);
                        } else {
                            state.erase(var);
                        }
                    } else if (is_intrinsically_sensitive_decl(var)) {
                        state.insert(var);
                    } else if (expr_is_sensitive(init, state)) {
                        state.insert(var);
                    } else {
                        state.erase(var);
                    }
                    if (const auto* list = dyn_cast<InitListExpr>(init->IgnoreParenImpCasts()))
                        check_init_list(list, state, diagnose);
                } else if (is_intrinsically_sensitive_decl(var)) {
                    state.insert(var);
                }
            }
            return;
        }

        if (const auto* list = dyn_cast<InitListExpr>(stmt)) {
            refresh_lambda_calls_in_stmt(list, state);
            check_init_list(list, state, diagnose);
            return;
        }

        if (const auto* lambda = dyn_cast<LambdaExpr>(stmt)) {
            process_lambda(lambda, state);
            return;
        }

        if (const auto* op = dyn_cast<BinaryOperator>(stmt); op && op->isAssignmentOp()) {
            refresh_lambda_calls_in_stmt(op, state);
            const Expr* lhs = op->getLHS()->IgnoreParenImpCasts();
            const bool rhs_sensitive = expr_is_sensitive(op->getRHS(), state);
            bool lhs_sink = false;
            if (const auto* mem = dyn_cast<MemberExpr>(lhs))
                lhs_sink = has_annot(mem->getMemberDecl(), "safecpp.log_sink");
            else if (const auto* ref = dyn_cast<DeclRefExpr>(lhs))
                lhs_sink = has_annot(ref->getDecl(), "safecpp.log_sink");
            if (diagnose && lhs_sink && rhs_sensitive) {
                report(op->getRHS()->getSourceRange(),
                       "unredacted sensitive value assigned to log sink field");
            }
            if (const auto* var = direct_var(lhs)) {
                if (rhs_sensitive || is_intrinsically_sensitive_decl(var))
                    state.insert(var);
                else if (op->getOpcode() == BO_Assign)
                    state.erase(var);
            }
            return;
        }

        if (const auto* call = dyn_cast<CallExpr>(stmt)) {
            refresh_lambda_calls_in_stmt(call, state);
            const auto* callee = call->getDirectCallee();
            // Extracting raw pointers from a sensitive receiver (e.g. try_forward(&out, &len))
            // taints the pointer out-parameter variable.
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                const bool recv_sensitive =
                    expr_is_sensitive(mcall->getImplicitObjectArgument(), state);
                const bool redacted = callee && has_annot(callee, "safecpp.redacted");
                if (recv_sensitive && !redacted) {
                    for (const Expr* arg : mcall->arguments()) {
                        if (const auto* out_var = address_of_var(arg)) {
                            const QualType t = out_var->getType().getCanonicalType();
                            if (t->isPointerType()) state.insert(out_var);
                        }
                    }
                }
            }

            if (diagnose && callee) {
                const bool whole_sink = has_annot(callee, "safecpp.log_sink");
                const unsigned num_params = callee->getNumParams();
                const unsigned offset = isa<CXXOperatorCallExpr>(call) &&
                                                isa<CXXMethodDecl>(callee) &&
                                                !cast<CXXMethodDecl>(callee)->isStatic()
                                            ? 1
                                            : 0;
                for (unsigned i = offset; i < call->getNumArgs(); ++i) {
                    const unsigned param_idx = i - offset;
                    const bool param_sink =
                        whole_sink ||
                        (param_idx < num_params &&
                         has_annot(callee->getParamDecl(param_idx), "safecpp.log_sink"));
                    if (!param_sink) continue;
                    if (expr_is_sensitive(call->getArg(i), state)) {
                        report(call->getArg(i)->getSourceRange(),
                               "unredacted sensitive value passed to log sink");
                    }
                }
            }
            return;
        }
        refresh_lambda_calls_in_stmt(stmt, state);
    }

    void analyze_function(const FunctionDecl* fn) {
        if (!fn || !fn->doesThisDeclarationHaveABody() || fn->isDependentContext()) return;
        if (!in_scope(fn->getLocation())) return;

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = false;
        opts.AddTemporaryDtors = false;
        auto graph = CFG::buildCFG(fn, fn->getBody(), &context, opts);
        if (!graph || graph->getNumBlockIDs() > 4096) return;

        TaintSet entry_taint;
        for (const auto* param : fn->parameters()) {
            if (is_intrinsically_sensitive_decl(param)) entry_taint.insert(param);
        }
        if (const auto* method = dyn_cast<CXXMethodDecl>(fn)) {
            if (const auto* parent = method->getParent(); parent && parent->isLambda()) {
                if (auto it = lambda_captured_taint.find(parent);
                    it != lambda_captured_taint.end()) {
                    entry_taint.insert(it->second.begin(), it->second.end());
                }
            }
        }

        // Re-analyze only when a function's merged entry taint strictly grows
        // (e.g. a lambda's by-reference capture becomes tainted before invocation).
        auto [entry_it, fresh_fn] = analyzed_entry_taint.try_emplace(fn, entry_taint);
        if (!fresh_fn) {
            const size_t before = entry_it->second.size();
            entry_it->second.insert(entry_taint.begin(), entry_taint.end());
            if (entry_it->second.size() == before) return;
            entry_taint = entry_it->second;
        }

        std::map<const CFGBlock*, TaintSet> incoming;
        incoming.emplace(&graph->getEntry(), entry_taint);
        std::deque<const CFGBlock*> work{&graph->getEntry()};
        unsigned steps = 0;
        const unsigned max_steps = graph->getNumBlockIDs() * 16 + 64;

        while (!work.empty() && steps++ < max_steps) {
            const auto* block = work.front();
            work.pop_front();
            TaintSet out = incoming.at(block);
            for (const auto& elem : *block) {
                if (auto item = elem.getAs<CFGStmt>()) transfer_stmt(item->getStmt(), out, false);
            }
            for (const auto& edge : block->succs()) {
                const auto* next = edge.getReachableBlock();
                if (!next) continue;
                auto [it, fresh] = incoming.try_emplace(next, out);
                if (fresh) {
                    work.push_back(next);
                } else {
                    const size_t before = it->second.size();
                    it->second.insert(out.begin(), out.end());
                    if (it->second.size() != before) work.push_back(next);
                }
            }
        }

        for (const auto& [block, start] : incoming) {
            TaintSet state = start;
            for (const auto& elem : *block) {
                if (auto item = elem.getAs<CFGStmt>()) transfer_stmt(item->getStmt(), state, true);
            }
        }
    }

public:
    static constexpr llvm::StringLiteral gate_name = "sensitive";
    UafWarnings warnings;

    SensitiveDataVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    bool VisitFunctionDecl(const FunctionDecl* fn) {
        // Defer lambda call operators until the enclosing LambdaExpr propagates captures.
        if (const auto* m = dyn_cast<CXXMethodDecl>(fn); m && m->getParent()->isLambda())
            return true;
        analyze_function(fn);
        return true;
    }
};
