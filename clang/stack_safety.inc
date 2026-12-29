// Stack safety and bounded recursion gate (CWE-121 / CWE-770 / CWE-674):
// - Rule A: Reject dynamic stack allocations (`alloca`, `__builtin_alloca*`,
//   `_alloca`, `strdupa`, `strndupa`) and C99/GNU variable-length arrays (VLAs).
// - Rule B: Reject oversized stack frames (conservative sum of local automatic
//   variable sizes exceeding max_stack_bytes, default 16 KiB, unless a
//   non-recursive function carries SAFECPP_ALLOW_LARGE_STACK_FRAME) and enforce
//   a stricter limit (default 2 KiB) on recursive functions.
// - Rule C: Build a TU-local call graph across all non-system defined functions
//   (free functions, member functions, constructors, lambdas, template
//   instantiations), compute strongly connected components (iterative Tarjan),
//   and require every recursive cycle to prove termination on all CFG paths via
//   either:
//     * safecpp::recursion_budget<M>::try_descend() on the true branch, or
//     * a guarded decreasing integer parameter (`d >= k` -> `d - k`, `d / k`,
//       `d >> k`) or constant-bounded ascending integer parameter
//       (`depth < MAX_CONST` -> `depth + k` without overflow).
class StackSafetyVisitor : public RecursiveASTVisitor<StackSafetyVisitor> {
    ASTContext& context;
    std::string checkout;
    uint64_t max_stack_bytes;
    uint64_t max_recursive_stack_bytes;
    std::set<std::pair<unsigned, std::string>> reported;

    std::vector<const FunctionDecl*> funcs;
    llvm::DenseMap<const FunctionDecl*, unsigned> func_index;
    std::vector<const CXXRecordDecl*> implicit_virtual_dtor_records;
    llvm::DenseSet<const CXXRecordDecl*> seen_implicit_virtual_dtor_records;
    std::vector<const CXXConstructorDecl*> defaulted_ctors;
    llvm::DenseSet<const CXXConstructorDecl*> seen_defaulted_ctors;

    void record_defaulted_ctor(const CXXConstructorDecl* ctor) {
        if (!ctor || !ctor->isDefaulted() || ctor->isTrivial() || ctor->isDeleted() ||
            ctor->isDependentContext()) {
            return;
        }
        const auto* canon = cast<CXXConstructorDecl>(ctor->getCanonicalDecl());
        const auto* def = dyn_cast_or_null<CXXConstructorDecl>(canon->getDefinition());
        const CXXConstructorDecl* target = def ? def : canon;
        if (!in_scope(target->getLocation())) return;
        if (seen_defaulted_ctors.insert(canon).second) {
            defaulted_ctors.push_back(target);
        }
    }

    enum class ProofKind { Budget, IntDesc, IntAsc };

    struct Transition {
        unsigned pu = 0;
        unsigned pv = 0;
        ProofKind kind = ProofKind::Budget;
        bool is_strict = false;
        uint64_t asc_bound = 0;
    };

    struct CallEdge {
        unsigned u = 0;
        unsigned v = 0;
        const Expr* call_expr = nullptr;
        bool in_ctor_init = false;
        bool is_implicit_ctor = false;
        bool is_implicit_assign = false;
        bool is_default_arg = false;
        bool is_implicit_dtor = false;
        bool is_implicit_alloc = false;
        bool is_cleanup_fn = false;
        bool is_ctor_unwind_dtor = false;
        bool implicit_dtor_always_live = false;
        bool implicit_dtor_dead = false;
        const VarDecl* implicit_dtor_var = nullptr;
        const Stmt* implicit_dtor_stmt = nullptr;
        const FieldDecl* implicit_dtor_field = nullptr;
        const CXXRecordDecl* implicit_dtor_base_rec = nullptr;
        SourceRange implicit_range;
        std::vector<Transition> transitions;
        std::string failure_reason;
    };

    struct BudgetFact {
        const ParmVarDecl* origin = nullptr;
        bool strictly_smaller = false;
        bool equals_origin = false;
        bool from_factory = false;

        bool operator==(const BudgetFact& o) const {
            return origin == o.origin && strictly_smaller == o.strictly_smaller &&
                   equals_origin == o.equals_origin && from_factory == o.from_factory;
        }
        bool operator!=(const BudgetFact& o) const { return !(*this == o); }
    };

    struct ParamIntState {
        bool is_unsigned = false;
        unsigned bit_width = 32;
        std::optional<uint64_t> proven_min;
        std::optional<uint64_t> proven_max;
        bool nonzero = false;
        bool strictly_less_than_entry = false;
        std::optional<uint64_t> strictly_gt_entry_bounded_by;
        bool equals_entry = true;
        bool unknown = false;

        bool operator==(const ParamIntState& o) const {
            return is_unsigned == o.is_unsigned && bit_width == o.bit_width &&
                   proven_min == o.proven_min && proven_max == o.proven_max &&
                   nonzero == o.nonzero &&
                   strictly_less_than_entry == o.strictly_less_than_entry &&
                   strictly_gt_entry_bounded_by == o.strictly_gt_entry_bounded_by &&
                   equals_entry == o.equals_entry && unknown == o.unknown;
        }
        bool operator!=(const ParamIntState& o) const { return !(*this == o); }
    };

    struct LocalIntFact {
        const ParmVarDecl* origin = nullptr;
        ParamIntState state;

        bool operator==(const LocalIntFact& o) const {
            return origin == o.origin && state == o.state;
        }
        bool operator!=(const LocalIntFact& o) const { return !(*this == o); }
    };

    enum class BoolFactKind { TryDescend, IntCmp };

    struct BoolFact {
        BoolFactKind kind = BoolFactKind::TryDescend;
        bool negated = false;
        // TryDescend payload:
        const VarDecl* budget_dst = nullptr;
        const ParmVarDecl* budget_origin = nullptr;
        // IntCmp payload:
        const VarDecl* int_var = nullptr;
        BinaryOperatorKind cmp_op = BO_EQ;
        bool rhs_is_const = true;
        bool rhs_is_negative = false;
        uint64_t rhs_mag = 0;

        bool operator==(const BoolFact& o) const {
            return kind == o.kind && negated == o.negated && budget_dst == o.budget_dst &&
                   budget_origin == o.budget_origin && int_var == o.int_var &&
                   cmp_op == o.cmp_op && rhs_is_const == o.rhs_is_const &&
                   rhs_is_negative == o.rhs_is_negative && rhs_mag == o.rhs_mag;
        }
        bool operator!=(const BoolFact& o) const { return !(*this == o); }
    };

    struct FlowState {
        std::map<const ParmVarDecl*, ParamIntState> param_ints;
        std::map<const VarDecl*, LocalIntFact> local_ints;
        std::map<const VarDecl*, BudgetFact> budgets;
        std::map<const VarDecl*, BoolFact> bool_facts;
        // MAY-set (unioned at CFG joins): const pointer/reference aliases to
        // possible tracked targets so explicit const_cast / C-style casts can
        // conservatively invalidate every target reachable along any incoming path.
        std::map<const VarDecl*, std::set<const VarDecl*>> const_aliases;
        // MAY-set (unioned at CFG joins): variables that have had a mutable
        // reference/pointer/lambda-ref alias formed and cannot be re-proven.
        std::set<const VarDecl*> escaped_vars;

        bool operator==(const FlowState& o) const {
            return param_ints == o.param_ints && local_ints == o.local_ints &&
                   budgets == o.budgets && bool_facts == o.bool_facts &&
                   const_aliases == o.const_aliases && escaped_vars == o.escaped_vars;
        }
        bool operator!=(const FlowState& o) const { return !(*this == o); }
    };

    struct PendingTryDescend {
        const VarDecl* dst = nullptr;
        const ParmVarDecl* origin = nullptr;
    };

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
        warnings.report(context, loc, ("[stack] " + reason).c_str(), sm.getExpansionRange(range));
    }

    static bool has_annot(const Decl* decl, llvm::StringRef tag) {
        if (!decl) return false;
        for (const auto* attr : decl->specific_attrs<AnnotateAttr>()) {
            if (attr->getAnnotation() == tag) return true;
        }
        return false;
    }

    static bool decl_has_annot_any_redecl(const Decl* decl, llvm::StringRef tag) {
        if (!decl) return false;
        for (const auto* r : decl->redecls()) {
            if (has_annot(r, tag)) return true;
        }
        return false;
    }

    std::optional<uint64_t> get_max_recursion_depth_annot(const FunctionDecl* fn,
                                                          bool diagnose = false) {
        if (!fn) return std::nullopt;
        constexpr llvm::StringLiteral kPrefix = "safecpp.max_recursion_depth:";
        for (const auto* r : fn->redecls()) {
            for (const auto* attr : r->specific_attrs<AnnotateAttr>()) {
                llvm::StringRef text = attr->getAnnotation();
                if (!text.consume_front(kPrefix)) continue;
                llvm::StringRef trimmed = text.trim();
                uint64_t value = 0;
                if (!trimmed.empty() && !trimmed.getAsInteger(10, value) && value > 0) {
                    return value;
                }
                if (diagnose) {
                    report(attr->getLocation(),
                           "malformed SAFECPP_MAX_RECURSION_DEPTH('" + trimmed.str() +
                               "'); expected a positive integer constant");
                }
            }
        }
        return std::nullopt;
    }

    static bool is_banned_alloca_name(llvm::StringRef name) {
        return name == "alloca" || name == "__builtin_alloca" ||
               name == "__builtin_alloca_with_align" ||
               name == "__builtin_alloca_with_align_and_max" ||
               name == "__builtin_alloca_uninitialized" || name == "_alloca" ||
               name == "strdupa" || name == "strndupa";
    }

    static bool is_banned_alloca_call(const CallExpr* call, llvm::StringRef& matched_name) {
        if (!call) return false;
        const FunctionDecl* callee = call->getDirectCallee();
        if (!callee || isa<CXXMethodDecl>(callee) || !callee->getIdentifier()) return false;
        const llvm::StringRef name = callee->getIdentifier()->getName();
        if (!is_banned_alloca_name(name)) return false;
        const DeclContext* dc = callee->getDeclContext();
        const bool global_or_builtin =
            callee->getBuiltinID() != 0 || callee->isExternC() || callee->isInStdNamespace() ||
            (dc && dc->getRedeclContext()->isTranslationUnit());
        if (!global_or_builtin) return false;
        matched_name = name;
        return true;
    }

    static bool type_contains_vla(QualType type) {
        unsigned depth = 0;
        while (!type.isNull() && depth < 32) {
            ++depth;
            if (type->isDependentType()) return false;
            type = type.getCanonicalType().getUnqualifiedType();
            if (isa<VariableArrayType>(type.getTypePtr())) return true;
            if (const auto* arr = dyn_cast<ArrayType>(type.getTypePtr())) {
                type = arr->getElementType();
                continue;
            }
            if (type->isPointerType() || type->isReferenceType()) {
                type = type->getPointeeType();
                continue;
            }
            break;
        }
        return false;
    }

    static bool is_recursion_budget_record(const CXXRecordDecl* rec,
                                           uint64_t* max_depth_out = nullptr) {
        if (!rec) return false;
        const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(rec);
        if (!spec) return false;
        const auto* tmpl = spec->getSpecializedTemplate();
        if (!tmpl || tmpl->getQualifiedNameAsString() != "safecpp::recursion_budget") return false;
        const TemplateArgumentList& args = spec->getTemplateArgs();
        if (args.size() != 1 || args[0].getKind() != TemplateArgument::Integral) return false;
        if (max_depth_out) {
            const llvm::APSInt& val = args[0].getAsIntegral();
            if (val.isNegative() || val.getActiveBits() > 64) return false;
            *max_depth_out = val.getZExtValue();
        }
        return true;
    }

    static bool is_recursion_budget_type(QualType type,
                                         uint64_t* max_depth_out = nullptr,
                                         bool* is_ptr_out = nullptr) {
        if (is_ptr_out) *is_ptr_out = false;
        if (type.isNull()) return false;
        type = type.getCanonicalType().getUnqualifiedType();
        if (type->isReferenceType()) {
            type = type->getPointeeType().getCanonicalType().getUnqualifiedType();
        } else if (type->isPointerType()) {
            if (is_ptr_out) *is_ptr_out = true;
            type = type->getPointeeType().getCanonicalType().getUnqualifiedType();
        }
        return is_recursion_budget_record(type->getAsCXXRecordDecl(), max_depth_out);
    }

    static bool is_tracked_int_param_type(QualType type) {
        if (type.isNull()) return false;
        type = type.getCanonicalType().getUnqualifiedType();
        if (!type->isIntegerType() || type->isBooleanType() || type->isEnumeralType()) {
            return false;
        }
        if (const auto* bt = type->getAs<BuiltinType>()) {
            switch (bt->getKind()) {
                case BuiltinType::Char_S:
                case BuiltinType::Char_U:
                case BuiltinType::WChar_S:
                case BuiltinType::WChar_U:
                case BuiltinType::Char8:
                case BuiltinType::Char16:
                case BuiltinType::Char32:
                    return false;
                default:
                    return true;
            }
        }
        return !type->isAnyCharacterType();
    }

    static const Expr* strip_wrappers(const Expr* expr) {
        while (expr) {
            const Expr* next = expr->IgnoreParens();
            if (const auto* imp = dyn_cast<ImplicitCastExpr>(next)) {
                next = imp->getSubExpr();
            } else if (const auto* expr_with_cleanups = dyn_cast<ExprWithCleanups>(next)) {
                next = expr_with_cleanups->getSubExpr();
            } else if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(next)) {
                next = mat->getSubExpr();
            } else if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(next)) {
                next = bind->getSubExpr();
            } else {
                return next;
            }
            if (next == expr) return next;
            expr = next;
        }
        return nullptr;
    }

    static const VarDecl* extract_local_var(const Expr* expr) {
        expr = strip_wrappers(expr);
        if (!expr) return nullptr;
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            return dyn_cast<VarDecl>(ref->getDecl());
        }
        return nullptr;
    }

    static const VarDecl* extract_deref_or_var(const Expr* expr) {
        expr = strip_wrappers(expr);
        if (!expr) return nullptr;
        if (const auto* uo = dyn_cast<UnaryOperator>(expr); uo && uo->getOpcode() == UO_Deref) {
            return extract_local_var(uo->getSubExpr());
        }
        return extract_local_var(expr);
    }

    static const VarDecl* extract_addrof_var(const Expr* expr) {
        expr = strip_wrappers(expr);
        if (!expr) return nullptr;
        if (const auto* uo = dyn_cast<UnaryOperator>(expr); uo && uo->getOpcode() == UO_AddrOf) {
            return extract_local_var(uo->getSubExpr());
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && callee->getIdentifier() && call->getNumArgs() == 1 &&
                (callee->getIdentifier()->getName() == "__builtin_addressof" ||
                 (callee->isInStdNamespace() &&
                  callee->getIdentifier()->getName() == "addressof"))) {
                return extract_local_var(call->getArg(0));
            }
        }
        return nullptr;
    }

    static bool is_try_descend_call(const Expr* expr,
                                    const Expr** base_out = nullptr,
                                    const Expr** arg_out = nullptr) {
        const auto* mcall = dyn_cast_or_null<CXXMemberCallExpr>(strip_wrappers(expr));
        if (!mcall || mcall->getNumArgs() != 1) return false;
        const auto* method = mcall->getMethodDecl();
        if (!method || !method->getIdentifier() ||
            method->getIdentifier()->getName() != "try_descend") {
            return false;
        }
        const Expr* obj = mcall->getImplicitObjectArgument();
        if (!obj || !is_recursion_budget_type(obj->getType())) return false;
        if (base_out) *base_out = obj;
        if (arg_out) *arg_out = mcall->getArg(0);
        return true;
    }

    static const Expr* strip_budget_wrappers(const Expr* expr) {
        while (expr) {
            const Expr* next = strip_wrappers(expr);
            if (const auto* ctor_expr = dyn_cast_or_null<CXXConstructExpr>(next);
                ctor_expr && ctor_expr->getNumArgs() == 1 && ctor_expr->getConstructor() &&
                ctor_expr->getConstructor()->isCopyOrMoveConstructor()) {
                expr = ctor_expr->getArg(0);
                continue;
            }
            return next;
        }
        return nullptr;
    }

    static const VarDecl* extract_budget_var(const Expr* expr) {
        const Expr* e = strip_budget_wrappers(expr);
        if (const VarDecl* v = extract_deref_or_var(e)) return v;
        return extract_addrof_var(e);
    }

    static const FunctionProtoType* resolve_call_indirect_proto(const Expr* callee_expr) {
        if (!callee_expr) return nullptr;
        const Expr* ce = strip_wrappers(callee_expr);
        if (!ce) return nullptr;
        if (const auto* pmf = dyn_cast<BinaryOperator>(ce);
            pmf && (pmf->getOpcode() == BO_PtrMemD || pmf->getOpcode() == BO_PtrMemI)) {
            if (const auto* mpt = pmf->getRHS()
                                      ->getType()
                                      .getCanonicalType()
                                      ->getAs<MemberPointerType>()) {
                return mpt->getPointeeType().getCanonicalType()->getAs<FunctionProtoType>();
            }
            return nullptr;
        }
        QualType ct = ce->getType().getCanonicalType();
        if (ct->isPointerType() || ct->isReferenceType()) {
            ct = ct->getPointeeType().getCanonicalType();
        }
        return ct->getAs<FunctionProtoType>();
    }

    static bool record_contains_ptr_or_ref(ASTContext& ctx,
                                           QualType ty,
                                           llvm::SmallPtrSetImpl<const CXXRecordDecl*>& visited,
                                           unsigned depth = 0) {
        if (ty.isNull() || depth > 8) return false;
        ty = ctx.getBaseElementType(ty).getCanonicalType().getUnqualifiedType();
        if (ty->isPointerType() || ty->isReferenceType()) return true;
        const CXXRecordDecl* rec = ty->getAsCXXRecordDecl();
        if (!rec || !rec->isCompleteDefinition() || !visited.insert(rec).second) return false;
        for (const auto& base : rec->bases()) {
            if (record_contains_ptr_or_ref(ctx, base.getType(), visited, depth + 1)) return true;
        }
        for (const FieldDecl* field : rec->fields()) {
            if (field->isUnnamedBitField()) continue;
            if (record_contains_ptr_or_ref(ctx, field->getType(), visited, depth + 1)) return true;
        }
        return false;
    }

    static QualType canonical_alias_base_type(QualType ty) {
        if (ty.isNull()) return {};
        ty = ty.getCanonicalType();
        if (!ty->isPointerType() && !ty->isReferenceType()) return {};
        return ty->getPointeeType().getCanonicalType().getUnqualifiedType();
    }

    static bool operator_call_param_index(const CXXOperatorCallExpr* call,
                                          const FunctionDecl* callee,
                                          unsigned arg_idx,
                                          unsigned& param_idx) {
        param_idx = arg_idx;
        const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
        if (!call || !method) return true;
        if (method->isStatic() && call->getOperator() == OO_Subscript) {
            if (arg_idx == 0) return false;
            param_idx = arg_idx - 1;
        } else if (!method->isStatic() && !method->isExplicitObjectMemberFunction()) {
            if (arg_idx == 0) return false;
            param_idx = arg_idx - 1;
        }
        return true;
    }

    static void collect_lvalue_targets(const Expr* expr,
                                       llvm::SmallVectorImpl<const VarDecl*>& out,
                                       unsigned depth = 0) {
        if (!expr || depth > 16) return;
        const Expr* e = strip_budget_wrappers(expr);
        if (!e) return;
        if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
            collect_lvalue_targets(cond->getTrueExpr(), out, depth + 1);
            collect_lvalue_targets(cond->getFalseExpr(), out, depth + 1);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(e)) {
            collect_lvalue_targets(bcond->getCommon(), out, depth + 1);
            collect_lvalue_targets(bcond->getFalseExpr(), out, depth + 1);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) {
                collect_lvalue_targets(bo->getRHS(), out, depth + 1);
                return;
            }
            if (bo->getOpcode() == BO_Assign) {
                collect_lvalue_targets(bo->getLHS(), out, depth + 1);
                if (!bo->getType().isNull() && bo->getType()->isPointerType()) {
                    collect_lvalue_targets(bo->getRHS(), out, depth + 1);
                }
                return;
            }
            if ((bo->getOpcode() == BO_AddAssign || bo->getOpcode() == BO_SubAssign) &&
                !bo->getType().isNull() && bo->getType()->isPointerType()) {
                collect_lvalue_targets(bo->getLHS(), out, depth + 1);
                return;
            }
            if ((bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) &&
                !bo->getType().isNull() && bo->getType()->isPointerType()) {
                if (bo->getLHS() && !bo->getLHS()->getType().isNull() &&
                    bo->getLHS()->getType()->isPointerType()) {
                    collect_lvalue_targets(bo->getLHS(), out, depth + 1);
                } else if (bo->getRHS() && !bo->getRHS()->getType().isNull() &&
                           bo->getRHS()->getType()->isPointerType()) {
                    collect_lvalue_targets(bo->getRHS(), out, depth + 1);
                }
                return;
            }
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
            if (uo->getOpcode() == UO_Deref || uo->getOpcode() == UO_AddrOf ||
                ((uo->getOpcode() == UO_PreInc || uo->getOpcode() == UO_PostInc ||
                  uo->getOpcode() == UO_PreDec || uo->getOpcode() == UO_PostDec) &&
                 !uo->getType().isNull() && uo->getType()->isPointerType())) {
                collect_lvalue_targets(uo->getSubExpr(), out, depth + 1);
                return;
            }
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            collect_lvalue_targets(ase->getBase(), out, depth + 1);
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && callee->getIdentifier() && call->getNumArgs() == 1 &&
                (callee->getIdentifier()->getName() == "__builtin_addressof" ||
                 (callee->isInStdNamespace() &&
                  callee->getIdentifier()->getName() == "addressof"))) {
                collect_lvalue_targets(call->getArg(0), out, depth + 1);
                return;
            }
            if (!call->getType().isNull() &&
                (call->getType()->isPointerType() || call->isGLValue())) {
                if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                    collect_lvalue_targets(mcall->getImplicitObjectArgument(), out, depth + 1);
                }
                const FunctionProtoType* indirect_proto =
                    callee ? nullptr : resolve_call_indirect_proto(call->getCallee());
                const auto* op_call = dyn_cast<CXXOperatorCallExpr>(call);
                for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                    const Expr* arg = call->getArg(i);
                    if (!arg) continue;
                    QualType param_ty;
                    if (callee) {
                        unsigned pidx = i;
                        if (op_call &&
                            !operator_call_param_index(op_call, callee, i, pidx)) {
                            const auto* method = dyn_cast<CXXMethodDecl>(callee);
                            if (method && !method->isStatic() && i == 0) {
                                collect_lvalue_targets(arg, out, depth + 1);
                            }
                            continue;
                        }
                        if (pidx < callee->getNumParams()) {
                            param_ty = callee->getParamDecl(pidx)->getType();
                        }
                    } else if (indirect_proto && i < indirect_proto->getNumParams()) {
                        param_ty = indirect_proto->getParamType(i);
                    }
                    const bool arg_is_ptr_or_ref =
                        !arg->getType().isNull() && arg->getType()->isPointerType();
                    const bool param_is_ptr_or_ref =
                        !param_ty.isNull() &&
                        (param_ty->isPointerType() || param_ty->isReferenceType());
                    if (arg_is_ptr_or_ref || param_is_ptr_or_ref ||
                        (!callee && !indirect_proto && arg->isGLValue())) {
                        collect_lvalue_targets(arg, out, depth + 1);
                    }
                }
                return;
            }
        }
        if (const auto* cast_expr = dyn_cast<ExplicitCastExpr>(e)) {
            if (cast_expr->getTypeAsWritten()->isReferenceType() || cast_expr->isGLValue() ||
                cast_expr->getType().getCanonicalType()->isPointerType()) {
                collect_lvalue_targets(cast_expr->getSubExpr(), out, depth + 1);
            }
            return;
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(e)) {
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                out.push_back(var);
            }
        }
    }

    static bool is_budget_factory_call(const Expr* expr) {
        const auto* call = dyn_cast_or_null<CallExpr>(strip_budget_wrappers(expr));
        if (!call) return false;
        const auto* method = dyn_cast_or_null<CXXMethodDecl>(call->getDirectCallee());
        if (!method || !method->isStatic() || !method->getIdentifier()) return false;
        const llvm::StringRef name = method->getIdentifier()->getName();
        if (name != "root" && name != "try_create") return false;
        return is_recursion_budget_record(method->getParent());
    }

    static bool is_const_budget_method_call(const CallExpr* call) {
        const auto* mcall = dyn_cast_or_null<CXXMemberCallExpr>(call);
        if (!mcall) return false;
        const auto* method = mcall->getMethodDecl();
        return method && method->isConst() &&
               is_recursion_budget_type(mcall->getImplicitObjectArgument()->getType());
    }

    static const Expr* get_call_arg_for_param(const Expr* call_expr,
                                              const FunctionDecl* callee,
                                              unsigned param_idx) {
        if (const auto* ctor_expr = dyn_cast<CXXConstructExpr>(call_expr)) {
            return param_idx < ctor_expr->getNumArgs() ? ctor_expr->getArg(param_idx) : nullptr;
        }
        const auto* call = dyn_cast<CallExpr>(call_expr);
        if (!call) return nullptr;
        if (const auto* op_call = dyn_cast<CXXOperatorCallExpr>(call)) {
            for (unsigned arg_idx = 0; arg_idx < call->getNumArgs(); ++arg_idx) {
                unsigned mapped_param_idx = 0;
                if (operator_call_param_index(op_call, callee, arg_idx, mapped_param_idx) &&
                    mapped_param_idx == param_idx) {
                    return call->getArg(arg_idx);
                }
            }
            return nullptr;
        }
        unsigned arg_idx = param_idx;
        return arg_idx < call->getNumArgs() ? call->getArg(arg_idx) : nullptr;
    }

    static uint64_t type_max_for_width(bool is_unsigned, unsigned width) {
        if (is_unsigned) {
            if (width >= 64) return std::numeric_limits<uint64_t>::max();
            if (width == 0) return 0;
            return (uint64_t{1} << width) - 1;
        }
        if (width >= 64) return static_cast<uint64_t>(std::numeric_limits<int64_t>::max());
        if (width <= 1) return 0;
        return (uint64_t{1} << (width - 1)) - 1;
    }

    static bool eval_const_int(ASTContext& ctx,
                               const Expr* expr,
                               bool& is_negative,
                               uint64_t& mag) {
        if (!expr) return false;
        const auto val = expr->getIntegerConstantExpr(ctx);
        if (!val) return false;
        if (val->isNegative()) {
            is_negative = true;
            // Handle INT_MIN safely via unsigned negation on APSInt bits.
            llvm::APSInt abs_val = *val;
            if (abs_val.isMinSignedValue()) {
                if (abs_val.getBitWidth() > 64) return false;
                mag = uint64_t{1} << (abs_val.getBitWidth() - 1);
            } else {
                abs_val = -abs_val;
                if (abs_val.getActiveBits() > 64) return false;
                mag = abs_val.getZExtValue();
            }
            return true;
        }
        is_negative = false;
        if (val->getActiveBits() > 64) return false;
        mag = val->getZExtValue();
        return true;
    }

    static BinaryOperatorKind flip_cmp_op(BinaryOperatorKind op) {
        switch (op) {
            case BO_LT: return BO_GT;
            case BO_LE: return BO_GE;
            case BO_GT: return BO_LT;
            case BO_GE: return BO_LE;
            case BO_EQ: return BO_EQ;
            case BO_NE: return BO_NE;
            default: return op;
        }
    }

    static BinaryOperatorKind negate_cmp_op(BinaryOperatorKind op) {
        switch (op) {
            case BO_LT: return BO_GE;
            case BO_LE: return BO_GT;
            case BO_GT: return BO_LE;
            case BO_GE: return BO_LT;
            case BO_EQ: return BO_NE;
            case BO_NE: return BO_EQ;
            default: return op;
        }
    }

    static bool is_cmp_op(BinaryOperatorKind op) {
        return op == BO_LT || op == BO_LE || op == BO_GT || op == BO_GE || op == BO_EQ ||
               op == BO_NE;
    }

    static ParamIntState intersect_int_state(const ParamIntState& a, const ParamIntState& b) {
        ParamIntState r;
        r.is_unsigned = a.is_unsigned && b.is_unsigned;
        r.bit_width = std::max(a.bit_width, b.bit_width);
        if (a.proven_min && b.proven_min) {
            r.proven_min = std::min(*a.proven_min, *b.proven_min);
        }
        if (a.proven_max && b.proven_max) {
            r.proven_max = std::max(*a.proven_max, *b.proven_max);
        }
        r.nonzero = a.nonzero && b.nonzero;
        if (r.nonzero && r.proven_min && *r.proven_min == 0) {
            r.proven_min = 1;
        }
        r.strictly_less_than_entry = a.strictly_less_than_entry && b.strictly_less_than_entry;
        if (a.strictly_gt_entry_bounded_by && b.strictly_gt_entry_bounded_by) {
            r.strictly_gt_entry_bounded_by =
                std::max(*a.strictly_gt_entry_bounded_by, *b.strictly_gt_entry_bounded_by);
        }
        r.equals_entry = a.equals_entry && b.equals_entry;
        r.unknown = a.unknown || b.unknown;
        return r;
    }

    static bool merge_state_into(FlowState& dst, const FlowState& src, bool first) {
        if (first) {
            dst = src;
            return true;
        }
        FlowState merged;
        for (const auto& [p, st] : dst.param_ints) {
            auto it = src.param_ints.find(p);
            if (it != src.param_ints.end()) {
                merged.param_ints[p] = intersect_int_state(st, it->second);
            }
        }
        for (const auto& [v, lf] : dst.local_ints) {
            auto it = src.local_ints.find(v);
            if (it != src.local_ints.end() && it->second.origin == lf.origin) {
                merged.local_ints[v] = {lf.origin, intersect_int_state(lf.state, it->second.state)};
            }
        }
        for (const auto& [v, bf] : dst.budgets) {
            auto it = src.budgets.find(v);
            if (it == src.budgets.end()) continue;
            if (bf.from_factory && it->second.from_factory) {
                merged.budgets[v] = bf;
                continue;
            }
            if (!bf.origin || bf.origin != it->second.origin) continue;
            BudgetFact m;
            m.origin = bf.origin;
            m.strictly_smaller = bf.strictly_smaller && it->second.strictly_smaller;
            m.equals_origin = bf.equals_origin && it->second.equals_origin;
            if (m.strictly_smaller || m.equals_origin) {
                merged.budgets[v] = m;
            }
        }
        for (const auto& [v, bf] : dst.bool_facts) {
            auto it = src.bool_facts.find(v);
            if (it != src.bool_facts.end() && it->second == bf) {
                merged.bool_facts[v] = bf;
            }
        }
        merged.const_aliases = dst.const_aliases;
        for (const auto& [v, targets] : src.const_aliases) {
            merged.const_aliases[v].insert(targets.begin(), targets.end());
        }
        merged.escaped_vars = dst.escaped_vars;
        merged.escaped_vars.insert(src.escaped_vars.begin(), src.escaped_vars.end());
        if (merged == dst) return false;
        dst = std::move(merged);
        return true;
    }

    static void invalidate_var_facts(FlowState& state,
                                     const VarDecl* var,
                                     bool erase_const_aliases = true) {
        if (!var) return;
        for (auto it = state.bool_facts.begin(); it != state.bool_facts.end();) {
            if (it->first == var || it->second.budget_dst == var ||
                it->second.int_var == var) {
                it = state.bool_facts.erase(it);
            } else {
                ++it;
            }
        }
        if (erase_const_aliases) {
            state.const_aliases.erase(var);
        }
    }

    static void clear_var_value_facts(FlowState& state,
                                      const VarDecl* var,
                                      bool mark_escaped,
                                      bool erase_const_aliases) {
        if (mark_escaped) state.escaped_vars.insert(var);
        invalidate_var_facts(state, var, erase_const_aliases);
        state.budgets.erase(var);
        if (const auto* p = dyn_cast<ParmVarDecl>(var)) {
            auto it = state.param_ints.find(p);
            if (it != state.param_ints.end()) it->second.unknown = true;
        } else {
            state.local_ints.erase(var);
        }
    }

    static void invalidate_reverse_dependents(FlowState& state,
                                              const llvm::SmallPtrSetImpl<const VarDecl*>& roots,
                                              bool skip_roots) {
        // Walk reverse alias edges without chasing forward edges from reverse
        // dependents, so unrelated MAY-alias targets stay valid. Keep
        // const_aliases on dependents so a later const_cast on the dependent
        // still invalidates all of its possible targets.
        llvm::SmallPtrSet<const VarDecl*, 16> dependents;
        llvm::SmallVector<const VarDecl*, 8> rev_worklist;
        for (const VarDecl* cur : roots) {
            rev_worklist.push_back(cur);
        }
        while (!rev_worklist.empty()) {
            const VarDecl* cur = rev_worklist.pop_back_val();
            for (const auto& [alias_var, targets] : state.const_aliases) {
                if (targets.count(cur) != 0 && (!skip_roots || roots.count(alias_var) == 0) &&
                    dependents.insert(alias_var).second) {
                    rev_worklist.push_back(alias_var);
                }
            }
        }
        for (const VarDecl* dep : dependents) {
            clear_var_value_facts(state, dep, /*mark_escaped=*/false,
                                  /*erase_const_aliases=*/false);
        }
    }

    static void invalidate_reverse_dependents(FlowState& state, const VarDecl* target) {
        if (!target) return;
        llvm::SmallPtrSet<const VarDecl*, 16> roots;
        roots.insert(target);
        invalidate_reverse_dependents(state, roots, /*skip_roots=*/true);
    }

    static void invalidate_aliasing_params_for_pointees(
        FlowState& state,
        const llvm::SmallVectorImpl<QualType>& mutated_pointees,
        const VarDecl* skip_var = nullptr) {
        if (mutated_pointees.empty()) return;
        llvm::SmallVector<const VarDecl*, 8> to_invalidate;
        for (const auto& [v, bf] : state.budgets) {
            (void)bf;
            if (v == skip_var) continue;
            const auto* p = dyn_cast<ParmVarDecl>(v);
            if (!p) continue;
            const QualType pt = canonical_alias_base_type(p->getType());
            if (pt.isNull()) continue;
            for (const QualType mpt : mutated_pointees) {
                if (mpt == pt) {
                    to_invalidate.push_back(p);
                    break;
                }
            }
        }
        for (const VarDecl* p : to_invalidate) {
            invalidate_reverse_dependents(state, p);
            clear_var_value_facts(state, p, /*mark_escaped=*/true,
                                  /*erase_const_aliases=*/false);
        }
    }

    static void invalidate_aliasing_params_for_type(FlowState& state,
                                                    QualType ty,
                                                    const VarDecl* skip_var = nullptr) {
        if (ty.isNull()) return;
        ty = ty.getCanonicalType();
        if (ty->isPointerType() || ty->isReferenceType()) {
            ty = ty->getPointeeType().getCanonicalType();
        }
        ty = ty.getUnqualifiedType();
        if (ty.isNull()) return;
        llvm::SmallVector<QualType, 1> pts;
        pts.push_back(ty);
        invalidate_aliasing_params_for_pointees(state, pts, skip_var);
    }

    static void invalidate_aliasing_params(
        FlowState& state,
        const llvm::SmallPtrSetImpl<const VarDecl*>& mutated_ptrs,
        const VarDecl* skip_var = nullptr) {
        llvm::SmallVector<QualType, 4> mutated_pointees;
        for (const VarDecl* mv : mutated_ptrs) {
            if (!mv) continue;
            const QualType pt = canonical_alias_base_type(mv->getType());
            if (!pt.isNull()) mutated_pointees.push_back(pt);
        }
        invalidate_aliasing_params_for_pointees(state, mutated_pointees, skip_var);
    }

    static void invalidate_aliasing_params(FlowState& state,
                                           const VarDecl* mutated_var,
                                           const VarDecl* skip_var = nullptr) {
        if (!mutated_var) return;
        const QualType pt = canonical_alias_base_type(mutated_var->getType());
        if (pt.isNull()) return;
        llvm::SmallVector<QualType, 4> mutated_pointees;
        mutated_pointees.push_back(pt);
        invalidate_aliasing_params_for_pointees(state, mutated_pointees, skip_var);
    }

    static void escape_var(FlowState& state, const VarDecl* target) {
        if (!target) return;
        // Phase 1: transitively follow forward alias edges to find every
        // variable whose pointee/target may be mutated.
        llvm::SmallPtrSet<const VarDecl*, 16> mutated;
        llvm::SmallVector<const VarDecl*, 8> fwd_worklist;
        fwd_worklist.push_back(target);
        while (!fwd_worklist.empty()) {
            const VarDecl* cur = fwd_worklist.pop_back_val();
            if (!mutated.insert(cur).second) continue;
            auto ait = state.const_aliases.find(cur);
            if (ait != state.const_aliases.end()) {
                for (const VarDecl* alias_target : ait->second) {
                    fwd_worklist.push_back(alias_target);
                }
            }
        }
        // Phase 2: invalidate reverse alias dependents before clearing mutated
        // variables' const_aliases entries.
        invalidate_reverse_dependents(state, mutated, /*skip_roots=*/true);
        for (const VarDecl* cur : mutated) {
            clear_var_value_facts(state, cur, /*mark_escaped=*/true,
                                  /*erase_const_aliases=*/true);
        }
        invalidate_aliasing_params(state, mutated);
    }

    static bool is_nonconst_ref_type(QualType type) {
        return !type.isNull() && type->isReferenceType() &&
               !type.getNonReferenceType().isConstQualified();
    }

    static bool is_const_ptr_or_ref_param_readonly(
        ASTContext& ctx,
        const FunctionDecl* callee,
        unsigned arg_idx,
        llvm::SmallPtrSetImpl<const FunctionDecl*>& active,
        unsigned depth = 0) {
        if (!callee || depth > 4 || callee->isVariadic()) return false;
        if (const auto* md = dyn_cast<CXXMethodDecl>(callee)) {
            if (md->isVirtual() && !md->hasAttr<FinalAttr>() &&
                (!md->getParent() || !md->getParent()->isEffectivelyFinal())) {
                return false;
            }
        }
        const FunctionDecl* def = nullptr;
        if (!callee->hasBody(def) || !def || !def->getBody()) return false;
        if (arg_idx >= def->getNumParams()) return false;
        const ParmVarDecl* target_param = def->getParamDecl(arg_idx);
        if (!target_param) return false;
        const QualType pt = target_param->getType().getCanonicalType();
        const bool is_const_ptr = pt->isPointerType() && pt->getPointeeType().isConstQualified();
        const bool is_const_ref =
            pt->isReferenceType() && pt.getNonReferenceType().isConstQualified();
        if (!is_const_ptr && !is_const_ref) return false;
        const auto* def_canon = cast<FunctionDecl>(def->getCanonicalDecl());
        if (!active.insert(def_canon).second) return false;

        struct Checker : public RecursiveASTVisitor<Checker> {
            ASTContext& ctx;
            const FunctionDecl* def;
            const FunctionDecl* def_canon;
            unsigned root_pidx;
            llvm::SmallPtrSetImpl<const FunctionDecl*>& active;
            unsigned depth;
            llvm::SmallPtrSet<const VarDecl*, 8>& tracked;
            bool ok = true;
            bool grew = false;

            Checker(ASTContext& ctx,
                    const FunctionDecl* def,
                    const FunctionDecl* def_canon,
                    unsigned root_pidx,
                    llvm::SmallPtrSetImpl<const FunctionDecl*>& active,
                    unsigned depth,
                    llvm::SmallPtrSet<const VarDecl*, 8>& tracked)
                : ctx(ctx),
                  def(def),
                  def_canon(def_canon),
                  root_pidx(root_pidx),
                  active(active),
                  depth(depth),
                  tracked(tracked) {}

            bool TraverseLambdaExpr(LambdaExpr* lam) {
                if (!lam) return true;
                for (const LambdaCapture& cap : lam->captures()) {
                    if (cap.capturesVariable() &&
                        tracked.count(dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) != 0) {
                        ok = false;
                        return false;
                    }
                }
                return RecursiveASTVisitor<Checker>::TraverseLambdaExpr(lam);
            }

            bool value_type_is_safe_read(QualType ty) const {
                if (ty.isNull() || ty->isPointerType() || ty->isReferenceType()) return false;
                if (ty->isRecordType() || ty->isArrayType()) {
                    llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_ty;
                    return !record_contains_ptr_or_ref(ctx, ty, visited_ty);
                }
                return true;
            }

            bool VisitDeclRefExpr(DeclRefExpr* ref) {
                if (!ok || !ref) return ok;
                const auto* var = dyn_cast_or_null<VarDecl>(ref->getDecl());
                if (!var || tracked.count(var) == 0) return true;
                const bool is_ref_var =
                    !var->getType().isNull() && var->getType()->isReferenceType();
                const Expr* cur = ref;
                for (unsigned pdepth = 0; pdepth < 8; ++pdepth) {
                    const auto parents = ctx.getParents(*cur);
                    if (parents.size() != 1) {
                        ok = false;
                        return false;
                    }
                    const auto& parent = parents[0];
                    if (const auto* paren = parent.get<ParenExpr>()) {
                        cur = paren;
                        continue;
                    }
                    if (const auto* ewc = parent.get<ExprWithCleanups>()) {
                        cur = ewc;
                        continue;
                    }
                    if (const auto* imp = parent.get<ImplicitCastExpr>()) {
                        const CastKind ck = imp->getCastKind();
                        if (ck == CK_ToVoid) return true;
                        if (!is_ref_var && ck == CK_PointerToBoolean) return true;
                        if (is_ref_var && ck == CK_LValueToRValue) {
                            if (value_type_is_safe_read(cur->getType())) return true;
                            ok = false;
                            return false;
                        }
                        if (ck == CK_LValueToRValue || ck == CK_NoOp) {
                            const QualType qt = imp->getType().getCanonicalType();
                            if (qt->isPointerType() && !qt->getPointeeType().isConstQualified()) {
                                ok = false;
                                return false;
                            }
                            if (is_ref_var && !imp->getType().isNull() &&
                                !imp->getType().getNonReferenceType().isConstQualified()) {
                                ok = false;
                                return false;
                            }
                            cur = imp;
                            continue;
                        }
                        ok = false;
                        return false;
                    }
                    if (const auto* bo = parent.get<BinaryOperator>()) {
                        if (!is_ref_var && (bo->isEqualityOp() || bo->isRelationalOp())) {
                            return true;
                        }
                        ok = false;
                        return false;
                    }
                    if (const auto* ec = parent.get<ExplicitCastExpr>();
                        ec && ec->getCastKind() == CK_ToVoid) {
                        return true;
                    }
                    if (const auto* uo = parent.get<UnaryOperator>()) {
                        if (!is_ref_var && uo->getOpcode() == UO_LNot) return true;
                        if (!is_ref_var && uo->getOpcode() == UO_Deref) {
                            const auto dparents = ctx.getParents(*uo);
                            if (dparents.size() == 1) {
                                if (const auto* dimp = dparents[0].get<ImplicitCastExpr>();
                                    dimp && (dimp->getCastKind() == CK_ToVoid ||
                                             (dimp->getCastKind() == CK_LValueToRValue &&
                                              value_type_is_safe_read(uo->getType())))) {
                                    return true;
                                }
                                if (const auto* dec = dparents[0].get<ExplicitCastExpr>();
                                    dec && dec->getCastKind() == CK_ToVoid) {
                                    return true;
                                }
                            }
                        }
                        ok = false;
                        return false;
                    }
                    if (const auto* me = parent.get<MemberExpr>();
                        me && (is_ref_var ? !me->isArrow() : me->isArrow())) {
                        const auto mparents = ctx.getParents(*me);
                        if (mparents.size() == 1) {
                            if (const auto* mcall = mparents[0].get<CXXMemberCallExpr>();
                                mcall && mcall->getCallee() == me &&
                                is_const_budget_method_call(mcall)) {
                                return true;
                            }
                            if (const auto* mimp = mparents[0].get<ImplicitCastExpr>();
                                mimp && (mimp->getCastKind() == CK_ToVoid ||
                                         (mimp->getCastKind() == CK_LValueToRValue &&
                                          value_type_is_safe_read(me->getType())))) {
                                return true;
                            }
                            if (const auto* mec = mparents[0].get<ExplicitCastExpr>();
                                mec && mec->getCastKind() == CK_ToVoid) {
                                return true;
                            }
                        }
                        ok = false;
                        return false;
                    }
                    if (const auto* vd = parent.get<VarDecl>()) {
                        if (vd->hasLocalStorage()) {
                            if (vd->hasAttr<CleanupAttr>()) {
                                ok = false;
                                return false;
                            }
                            const QualType vt = vd->getType().getCanonicalType();
                            const bool match_alias =
                                is_ref_var
                                    ? (vt->isReferenceType() &&
                                       vt.getNonReferenceType().isConstQualified())
                                    : (vt->isPointerType() &&
                                       vt->getPointeeType().isConstQualified());
                            if (match_alias) {
                                if (tracked.insert(vd).second) grew = true;
                                return true;
                            }
                        }
                        ok = false;
                        return false;
                    }
                    if (const auto* rs = parent.get<ReturnStmt>()) {
                        (void)rs;
                        const QualType rt = def->getReturnType().getCanonicalType();
                        if (active.size() == 1 &&
                            (is_ref_var ? (rt->isReferenceType() &&
                                           rt.getNonReferenceType().isConstQualified())
                                        : (rt->isPointerType() &&
                                           rt->getPointeeType().isConstQualified()))) {
                            return true;
                        }
                        ok = false;
                        return false;
                    }
                    if (const auto* nested_call = parent.get<CallExpr>();
                        nested_call && !isa<CXXOperatorCallExpr>(nested_call)) {
                        int found_arg = -1;
                        for (unsigned i = 0; i < nested_call->getNumArgs(); ++i) {
                            if (nested_call->getArg(i) == cur) {
                                found_arg = static_cast<int>(i);
                                break;
                            }
                        }
                        if (found_arg < 0) {
                            ok = false;
                            return false;
                        }
                        const FunctionDecl* nested_callee = nested_call->getDirectCallee();
                        if (nested_callee && nested_callee->getCanonicalDecl() == def_canon &&
                            static_cast<unsigned>(found_arg) == root_pidx) {
                            return true;
                        }
                        const QualType nrt = nested_call->getType();
                        if (!nrt.isNull() && (nrt->isPointerType() || nrt->isReferenceType())) {
                            ok = false;
                            return false;
                        }
                        if (!nrt.isNull() && (nrt->isRecordType() || nrt->isArrayType())) {
                            llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_ret;
                            if (record_contains_ptr_or_ref(ctx, nrt, visited_ret)) {
                                ok = false;
                                return false;
                            }
                        }
                        if (is_const_ptr_or_ref_param_readonly(ctx, nested_call->getDirectCallee(),
                                                               static_cast<unsigned>(found_arg),
                                                               active, depth + 1)) {
                            return true;
                        }
                        ok = false;
                        return false;
                    }
                    ok = false;
                    return false;
                }
                ok = false;
                return false;
            }
        };

        llvm::SmallPtrSet<const VarDecl*, 8> tracked;
        tracked.insert(target_param);
        bool result = false;
        for (unsigned iter = 0; iter < 8; ++iter) {
            Checker checker(ctx, def, def_canon, arg_idx, active, depth, tracked);
            checker.TraverseStmt(def->getBody());
            if (!checker.ok) {
                result = false;
                break;
            }
            if (!checker.grew) {
                result = true;
                break;
            }
        }
        active.erase(def_canon);
        return result;
    }

    static bool is_const_ptr_or_ref_param_readonly(ASTContext& ctx,
                                                   const FunctionDecl* callee,
                                                   unsigned arg_idx) {
        llvm::SmallPtrSet<const FunctionDecl*, 8> active;
        return is_const_ptr_or_ref_param_readonly(ctx, callee, arg_idx, active, 0);
    }

    static bool is_const_ptr_or_ref_param_readonly(ASTContext& ctx,
                                                   const CallExpr* call,
                                                   unsigned arg_idx) {
        if (!call) return false;
        return is_const_ptr_or_ref_param_readonly(ctx, call->getDirectCallee(), arg_idx);
    }

    static bool is_direct_materialized_temp(const Expr* expr) {
        unsigned depth = 0;
        while (expr && depth++ < 8) {
            expr = expr->IgnoreParens();
            if (isa<MaterializeTemporaryExpr>(expr)) return true;
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(expr)) {
                expr = ewc->getSubExpr();
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
                expr = bte->getSubExpr();
            } else if (const auto* imp = dyn_cast<ImplicitCastExpr>(expr);
                       imp && imp->getCastKind() == CK_NoOp) {
                expr = imp->getSubExpr();
            } else {
                return false;
            }
        }
        return false;
    }

    static bool is_const_only_pointer_use(ASTContext& ctx, const Expr* addr_expr) {
        if (!addr_expr) return false;
        const QualType init_t = addr_expr->getType().getCanonicalType();
        bool saw_const_ptr =
            init_t->isPointerType() && init_t->getPointeeType().isConstQualified();
        const Expr* cur = addr_expr;
        for (unsigned depth = 0; depth < 8; ++depth) {
            const auto parents = ctx.getParents(*cur);
            if (parents.size() != 1) return false;
            const auto& parent = parents[0];
            if (const auto* paren = parent.get<ParenExpr>()) {
                cur = paren;
                continue;
            }
            if (const auto* ewc = parent.get<ExprWithCleanups>()) {
                cur = ewc;
                continue;
            }
            if (const auto* imp = parent.get<ImplicitCastExpr>()) {
                const CastKind ck = imp->getCastKind();
                if (ck == CK_PointerToBoolean) return true;
                if (ck != CK_NoOp) return false;
                const QualType qt = imp->getType().getCanonicalType();
                if (qt->isPointerType() && qt->getPointeeType().isConstQualified()) {
                    saw_const_ptr = true;
                    cur = imp;
                    continue;
                }
                return false;
            }
            if (!saw_const_ptr) return false;
            if (const auto* vd = parent.get<VarDecl>()) {
                if (!vd->hasLocalStorage()) return false;
                const QualType vt = vd->getType().getCanonicalType();
                return vt->isPointerType() && vt->getPointeeType().isConstQualified();
            }
            if (const auto* bo = parent.get<BinaryOperator>()) {
                if (bo->getOpcode() == BO_Assign && bo->getRHS() == cur) {
                    const VarDecl* lhs = extract_local_var(bo->getLHS());
                    return lhs && lhs->hasLocalStorage() && lhs->getType()->isPointerType() &&
                           lhs->getType()->getPointeeType().isConstQualified();
                }
                return bo->isEqualityOp() || bo->isRelationalOp();
            }
            if (const auto* uo = parent.get<UnaryOperator>()) {
                return uo->getOpcode() == UO_Deref || uo->getOpcode() == UO_LNot;
            }
            if (const auto* call = parent.get<CallExpr>();
                call && !isa<CXXOperatorCallExpr>(call)) {
                for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                    if (call->getArg(i) == cur) {
                        return is_const_ptr_or_ref_param_readonly(ctx, call, i);
                    }
                }
            }
            return false;
        }
        return false;
    }

    static bool is_addressof_builtin_call(const CallExpr* call) {
        if (!call || call->getNumArgs() != 1) return false;
        const FunctionDecl* callee = call->getDirectCallee();
        if (!callee || !callee->getIdentifier()) return false;
        const llvm::StringRef name = callee->getIdentifier()->getName();
        return name == "__builtin_addressof" || (callee->isInStdNamespace() && name == "addressof");
    }

    static ParamIntState* get_mutable_int_state(FlowState& state, const VarDecl* var) {
        if (!var) return nullptr;
        if (const auto* p = dyn_cast<ParmVarDecl>(var)) {
            auto it = state.param_ints.find(p);
            return it != state.param_ints.end() ? &it->second : nullptr;
        }
        auto it = state.local_ints.find(var);
        return it != state.local_ints.end() ? &it->second.state : nullptr;
    }

    static bool get_int_origin_and_state(const FlowState& state,
                                         const VarDecl* var,
                                         const ParmVarDecl*& origin_out,
                                         ParamIntState& st_out) {
        if (!var) return false;
        if (const auto* p = dyn_cast<ParmVarDecl>(var)) {
            auto it = state.param_ints.find(p);
            if (it == state.param_ints.end()) return false;
            origin_out = p;
            st_out = it->second;
            return true;
        }
        auto it = state.local_ints.find(var);
        if (it == state.local_ints.end()) return false;
        origin_out = it->second.origin;
        st_out = it->second.state;
        return true;
    }

    static bool refine_int_cmp(ParamIntState& st,
                               BinaryOperatorKind op,
                               bool rhs_neg,
                               uint64_t rhs_mag) {
        if (st.unknown) return true;
        auto set_min = [&](uint64_t v) -> bool {
            if (st.proven_max && v > *st.proven_max) return false;
            if (!st.proven_min || v > *st.proven_min) st.proven_min = v;
            if (st.nonzero && *st.proven_min == 0) {
                if (st.proven_max && *st.proven_max == 0) return false;
                st.proven_min = 1;
            }
            return true;
        };
        auto set_max = [&](uint64_t v) -> bool {
            if (st.proven_min && v < *st.proven_min) return false;
            if (!st.proven_max || v < *st.proven_max) st.proven_max = v;
            return true;
        };

        if (rhs_neg) {
            if (st.is_unsigned) return true;
            switch (op) {
                case BO_GT:
                case BO_GE:
                    // Any value > -1 is >= 0; > -k for k >= 2 gives no non-negative bound.
                    if (op == BO_GT && rhs_mag == 1) return set_min(0);
                    return true;
                case BO_LT:
                case BO_LE:
                case BO_EQ:
                    // Value is strictly negative; infeasible if already proven >= 0.
                    return !st.proven_min.has_value();
                case BO_NE:
                    return true;
                default:
                    return true;
            }
        }

        switch (op) {
            case BO_GT:
                if (rhs_mag == std::numeric_limits<uint64_t>::max()) return false;
                return set_min(rhs_mag + 1);
            case BO_GE:
                return set_min(rhs_mag);
            case BO_LT:
                if (rhs_mag == 0) return !st.proven_min.has_value();
                return set_max(rhs_mag - 1);
            case BO_LE:
                return set_max(rhs_mag);
            case BO_EQ:
                return set_min(rhs_mag) && set_max(rhs_mag);
            case BO_NE:
                if (rhs_mag == 0) {
                    st.nonzero = true;
                    if (st.proven_min && *st.proven_min == 0) {
                        if (st.proven_max && *st.proven_max == 0) return false;
                        st.proven_min = 1;
                    }
                } else if (st.proven_min && *st.proven_min == rhs_mag) {
                    if (rhs_mag == std::numeric_limits<uint64_t>::max()) return false;
                    return set_min(rhs_mag + 1);
                } else if (st.proven_max && *st.proven_max == rhs_mag) {
                    if (rhs_mag == 0) return !st.proven_min.has_value();
                    return set_max(rhs_mag - 1);
                }
                return true;
            default:
                return true;
        }
    }

    static bool apply_sub_step(const ParamIntState& in, uint64_t k, ParamIntState& out) {
        if (in.unknown || k == 0) return false;
        if (!in.equals_entry && !in.strictly_less_than_entry) return false;
        if (!in.proven_min || *in.proven_min < k) return false;
        out = in;
        out.proven_min = *in.proven_min - k;
        if (in.proven_max) {
            out.proven_max = *in.proven_max >= k ? *in.proven_max - k : 0;
        }
        out.nonzero = false;
        out.strictly_less_than_entry = true;
        out.strictly_gt_entry_bounded_by = std::nullopt;
        out.equals_entry = false;
        out.unknown = false;
        return true;
    }

    static bool apply_add_step(const ParamIntState& in, uint64_t k, ParamIntState& out) {
        if (in.unknown || k == 0) return false;
        if (!in.equals_entry && !in.strictly_gt_entry_bounded_by) return false;
        if (!in.proven_max) return false;
        const uint64_t tmax = type_max_for_width(in.is_unsigned, in.bit_width);
        if (*in.proven_max > tmax || k > tmax - *in.proven_max) return false;
        const uint64_t new_max = *in.proven_max + k;
        out = in;
        if (in.proven_min) {
            if (*in.proven_min <= tmax && k <= tmax - *in.proven_min) {
                out.proven_min = *in.proven_min + k;
            } else {
                out.proven_min = std::nullopt;
            }
        }
        out.proven_max = new_max;
        out.nonzero = false;
        out.strictly_less_than_entry = false;
        out.strictly_gt_entry_bounded_by =
            in.strictly_gt_entry_bounded_by
                ? std::max(*in.strictly_gt_entry_bounded_by, new_max)
                : new_max;
        out.equals_entry = false;
        out.unknown = false;
        return true;
    }

    static bool apply_div_or_shr_step(const ParamIntState& in,
                                      uint64_t divisor,
                                      bool is_shr,
                                      ParamIntState& out) {
        if (in.unknown) return false;
        if (!in.equals_entry && !in.strictly_less_than_entry) return false;
        if (!in.proven_min || *in.proven_min < 1) return false;
        if (is_shr) {
            if (divisor == 0 || divisor >= in.bit_width) return false;
        } else {
            if (divisor < 2) return false;
        }
        out = in;
        if (is_shr) {
            out.proven_min = *in.proven_min >> divisor;
            if (in.proven_max) out.proven_max = *in.proven_max >> divisor;
        } else {
            out.proven_min = *in.proven_min / divisor;
            if (in.proven_max) out.proven_max = *in.proven_max / divisor;
        }
        out.nonzero = false;
        out.strictly_less_than_entry = true;
        out.strictly_gt_entry_bounded_by = std::nullopt;
        out.equals_entry = false;
        out.unknown = false;
        return true;
    }

    static void normalize_int_state_for_type(ASTContext& ctx, QualType type, ParamIntState& st) {
        const QualType qt = type.getCanonicalType().getUnqualifiedType();
        if (!qt->isIntegerType()) return;
        st.is_unsigned = qt->isUnsignedIntegerType();
        st.bit_width = ctx.getIntWidth(qt);
        if (st.is_unsigned && !st.proven_min.has_value()) {
            st.proven_min = 0;
        }
    }

    static const Expr* strip_non_value_wrappers(const Expr* expr) {
        while (expr) {
            const Expr* next = expr->IgnoreParens();
            if (const auto* imp = dyn_cast<ImplicitCastExpr>(next);
                imp && (imp->getCastKind() == CK_LValueToRValue || imp->getCastKind() == CK_NoOp)) {
                next = imp->getSubExpr();
            } else if (const auto* ewc = dyn_cast<ExprWithCleanups>(next)) {
                next = ewc->getSubExpr();
            } else if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(next)) {
                next = mat->getSubExpr();
            } else if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(next)) {
                next = bind->getSubExpr();
            } else {
                return next;
            }
            if (next == expr) return next;
            expr = next;
        }
        return nullptr;
    }

    // Evaluate an integer expression relative to entry parameters for local assignment
    // or recursive call arguments.
    static bool eval_int_expr(ASTContext& ctx,
                              const Expr* expr,
                              const FlowState& state,
                              const llvm::DenseMap<const UnaryOperator*, LocalIntFact>& post_ops,
                              const ParmVarDecl*& origin_out,
                              ParamIntState& state_out,
                              std::string* fail_reason = nullptr) {
        if (!expr) return false;
        const Expr* raw = strip_non_value_wrappers(expr);
        // Check post-increment/decrement saved pre-state before stripping integral casts
        // so enclosing CK_IntegralCast narrowing/sign checks still run on the result.
        if (const auto* uo = dyn_cast_or_null<UnaryOperator>(raw);
            uo && (uo->getOpcode() == UO_PostDec || uo->getOpcode() == UO_PostInc)) {
            auto it = post_ops.find(uo);
            if (it == post_ops.end()) return false;
            origin_out = it->second.origin;
            state_out = it->second.state;
            return !state_out.unknown;
        }

        // Guard against implicit narrowing casts that could truncate a guarded value.
        if (const auto* imp = dyn_cast<ImplicitCastExpr>(raw);
            imp && imp->getCastKind() == CK_IntegralCast) {
            const QualType dst_t = imp->getType().getCanonicalType().getUnqualifiedType();
            const QualType src_t =
                imp->getSubExpr()->getType().getCanonicalType().getUnqualifiedType();
            if (dst_t->isIntegerType() && src_t->isIntegerType()) {
                const unsigned dst_w = ctx.getIntWidth(dst_t);
                const unsigned src_w = ctx.getIntWidth(src_t);
                const bool dst_u = dst_t->isUnsignedIntegerType();
                const bool src_u = src_t->isUnsignedIntegerType();
                const ParmVarDecl* inner_origin = nullptr;
                ParamIntState inner_st;
                if (!eval_int_expr(ctx, imp->getSubExpr(), state, post_ops, inner_origin, inner_st,
                                   fail_reason)) {
                    return false;
                }
                const bool safe_narrow =
                    dst_w >= src_w && (dst_u == src_u || (dst_u && inner_st.proven_min.has_value()) ||
                                       (!dst_u && src_u && dst_w > src_w));
                if (!safe_narrow) {
                    const uint64_t dst_max = type_max_for_width(dst_u, dst_w);
                    if (!inner_st.proven_min.has_value() || !inner_st.proven_max.has_value() ||
                        *inner_st.proven_max > dst_max) {
                        if (fail_reason) {
                            *fail_reason = "implicit narrowing/sign conversion of depth expression";
                        }
                        return false;
                    }
                }
                origin_out = inner_origin;
                state_out = inner_st;
                normalize_int_state_for_type(ctx, dst_t, state_out);
                return true;
            }
        }

        const Expr* e = strip_wrappers(raw);
        if (!e) return false;
        if (const auto* ref = dyn_cast<DeclRefExpr>(e)) {
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                if (get_int_origin_and_state(state, var, origin_out, state_out) &&
                    !state_out.unknown) {
                    return true;
                }
            }
            return false;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e);
            uo && (uo->getOpcode() == UO_PreDec || uo->getOpcode() == UO_PreInc)) {
            if (const auto* var = extract_local_var(uo->getSubExpr())) {
                if (get_int_origin_and_state(state, var, origin_out, state_out) &&
                    !state_out.unknown) {
                    return true;
                }
            }
            return false;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Sub) {
                bool rhs_neg = false;
                uint64_t rhs_mag = 0;
                if (!eval_const_int(ctx, bo->getRHS(), rhs_neg, rhs_mag) || rhs_neg ||
                    rhs_mag == 0) {
                    return false;
                }
                const ParmVarDecl* lhs_origin = nullptr;
                ParamIntState lhs_st;
                if (!eval_int_expr(ctx, bo->getLHS(), state, post_ops, lhs_origin, lhs_st,
                                   fail_reason)) {
                    return false;
                }
                if (apply_sub_step(lhs_st, rhs_mag, state_out)) {
                    origin_out = lhs_origin;
                    return true;
                }
                if (fail_reason) {
                    const std::string name = lhs_origin ? lhs_origin->getNameAsString() : "depth";
                    if (!lhs_st.proven_min && lhs_st.nonzero && !lhs_st.is_unsigned) {
                        *fail_reason = "decrements signed depth parameter '" + name +
                                       "' guarded only by '== 0'/'!= 0'; check '<= 0' instead";
                    } else if (!lhs_st.proven_min) {
                        *fail_reason = "decrements depth parameter '" + name +
                                       "' without proving '" + name + " >= " +
                                       std::to_string(rhs_mag) + "' on all CFG paths";
                    } else {
                        *fail_reason = "decrements depth parameter '" + name + "' by " +
                                       std::to_string(rhs_mag) + " without proving '" + name +
                                       " >= " + std::to_string(rhs_mag) + "' on all CFG paths";
                    }
                }
                return false;
            }
            if (bo->getOpcode() == BO_Add) {
                bool neg = false;
                uint64_t mag = 0;
                const Expr* var_side = nullptr;
                if (eval_const_int(ctx, bo->getRHS(), neg, mag) && !neg && mag > 0) {
                    var_side = bo->getLHS();
                } else if (eval_const_int(ctx, bo->getLHS(), neg, mag) && !neg && mag > 0) {
                    var_side = bo->getRHS();
                } else {
                    return false;
                }
                const ParmVarDecl* base_origin = nullptr;
                ParamIntState base_st;
                if (!eval_int_expr(ctx, var_side, state, post_ops, base_origin, base_st,
                                   fail_reason)) {
                    return false;
                }
                if (apply_add_step(base_st, mag, state_out)) {
                    origin_out = base_origin;
                    return true;
                }
                if (fail_reason) {
                    const std::string name = base_origin ? base_origin->getNameAsString() : "depth";
                    *fail_reason = "increases depth parameter '" + name +
                                   "' without a constant upper bound guard";
                }
                return false;
            }
            if (bo->getOpcode() == BO_Div || bo->getOpcode() == BO_Shr) {
                bool neg = false;
                uint64_t mag = 0;
                if (!eval_const_int(ctx, bo->getRHS(), neg, mag) || neg) return false;
                const ParmVarDecl* lhs_origin = nullptr;
                ParamIntState lhs_st;
                if (!eval_int_expr(ctx, bo->getLHS(), state, post_ops, lhs_origin, lhs_st,
                                   fail_reason)) {
                    return false;
                }
                if (apply_div_or_shr_step(lhs_st, mag, bo->getOpcode() == BO_Shr, state_out)) {
                    origin_out = lhs_origin;
                    return true;
                }
                if (fail_reason) {
                    const std::string name = lhs_origin ? lhs_origin->getNameAsString() : "depth";
                    *fail_reason = "shrinks depth parameter '" + name +
                                   "' without proving '" + name + " >= 1' on all CFG paths";
                }
                return false;
            }
        }
        return false;
    }

    // Return the compared variable only when every implicit integral conversion
    // on the operand preserves its mathematical value (no narrowing and no
    // potentially negative signed-to-unsigned or same-width unsigned-to-signed cast).
    static const VarDecl* extract_cmp_int_var(ASTContext& ctx,
                                              const Expr* operand,
                                              const FlowState& state) {
        if (!operand) return nullptr;
        llvm::SmallVector<const ImplicitCastExpr*, 4> integral_casts;
        const Expr* cur = operand;
        while (cur) {
            const Expr* next = cur->IgnoreParens();
            if (const auto* imp = dyn_cast<ImplicitCastExpr>(next)) {
                if (imp->getCastKind() == CK_IntegralCast) {
                    integral_casts.push_back(imp);
                }
                cur = imp->getSubExpr();
            } else if (const auto* ewc = dyn_cast<ExprWithCleanups>(next)) {
                cur = ewc->getSubExpr();
            } else if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(next)) {
                cur = mat->getSubExpr();
            } else if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(next)) {
                cur = bind->getSubExpr();
            } else {
                break;
            }
        }
        const auto* ref = dyn_cast_or_null<DeclRefExpr>(cur);
        const auto* var = ref ? dyn_cast<VarDecl>(ref->getDecl()) : nullptr;
        if (!var) return nullptr;
        const ParmVarDecl* origin = nullptr;
        ParamIntState st;
        const bool have_state = get_int_origin_and_state(state, var, origin, st);
        for (auto it = integral_casts.rbegin(); it != integral_casts.rend(); ++it) {
            const QualType dst_t = (*it)->getType().getCanonicalType().getUnqualifiedType();
            const QualType src_t =
                (*it)->getSubExpr()->getType().getCanonicalType().getUnqualifiedType();
            if (!dst_t->isIntegerType() || !src_t->isIntegerType()) return nullptr;
            const unsigned dst_w = ctx.getIntWidth(dst_t);
            const unsigned src_w = ctx.getIntWidth(src_t);
            const bool dst_u = dst_t->isUnsignedIntegerType();
            const bool src_u = src_t->isUnsignedIntegerType();
            if (dst_w < src_w) return nullptr;
            if (dst_u != src_u) {
                if (dst_u) {
                    if (!have_state || !st.proven_min.has_value()) return nullptr;
                } else if (dst_w <= src_w) {
                    return nullptr;
                }
            }
        }
        return var;
    }

    static bool extract_bool_fact(ASTContext& ctx,
                                  const Expr* expr,
                                  const FlowState& state,
                                  const llvm::DenseMap<const CallExpr*, PendingTryDescend>& calls,
                                  BoolFact& out) {
        expr = strip_wrappers(expr);
        if (!expr) return false;
        if (const auto* uo = dyn_cast<UnaryOperator>(expr); uo && uo->getOpcode() == UO_LNot) {
            if (!extract_bool_fact(ctx, uo->getSubExpr(), state, calls, out)) return false;
            out.negated = !out.negated;
            return true;
        }
        if (const auto* var = extract_local_var(expr)) {
            auto it = state.bool_facts.find(var);
            if (it == state.bool_facts.end()) return false;
            out = it->second;
            return true;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            auto it = calls.find(call);
            if (it == calls.end()) return false;
            out = BoolFact{};
            out.kind = BoolFactKind::TryDescend;
            out.budget_dst = it->second.dst;
            out.budget_origin = it->second.origin;
            return true;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(expr); bo && is_cmp_op(bo->getOpcode())) {
            bool neg = false;
            uint64_t mag = 0;
            if (eval_const_int(ctx, bo->getRHS(), neg, mag)) {
                if (const auto* var = extract_cmp_int_var(ctx, bo->getLHS(), state)) {
                    out = BoolFact{};
                    out.kind = BoolFactKind::IntCmp;
                    out.int_var = var;
                    out.cmp_op = bo->getOpcode();
                    out.rhs_is_negative = neg;
                    out.rhs_mag = mag;
                    return true;
                }
            }
            if (eval_const_int(ctx, bo->getLHS(), neg, mag)) {
                if (const auto* var = extract_cmp_int_var(ctx, bo->getRHS(), state)) {
                    out = BoolFact{};
                    out.kind = BoolFactKind::IntCmp;
                    out.int_var = var;
                    out.cmp_op = flip_cmp_op(bo->getOpcode());
                    out.rhs_is_negative = neg;
                    out.rhs_mag = mag;
                    return true;
                }
            }
        }
        return false;
    }

    static bool apply_bool_fact(const BoolFact& bf, bool truth, FlowState& state) {
        const bool eff = bf.negated ? !truth : truth;
        if (bf.kind == BoolFactKind::TryDescend) {
            if (!bf.budget_dst) return true;
            if (eff && bf.budget_origin) {
                if (state.escaped_vars.count(bf.budget_dst) != 0 ||
                    state.escaped_vars.count(bf.budget_origin) != 0) {
                    return true;
                }
                BudgetFact fact;
                fact.origin = bf.budget_origin;
                fact.strictly_smaller = true;
                fact.equals_origin = false;
                state.budgets[bf.budget_dst] = fact;
            } else if (!eff) {
                state.budgets.erase(bf.budget_dst);
            }
            return true;
        }
        if (bf.kind == BoolFactKind::IntCmp) {
            if (state.escaped_vars.count(bf.int_var) != 0) return true;
            ParamIntState* st = get_mutable_int_state(state, bf.int_var);
            if (!st) return true;
            const BinaryOperatorKind op = eff ? bf.cmp_op : negate_cmp_op(bf.cmp_op);
            return refine_int_cmp(*st, op, bf.rhs_is_negative, bf.rhs_mag);
        }
        return true;
    }

    static void refine_condition(ASTContext& ctx,
                                 const Expr* cond,
                                 bool truth,
                                 const llvm::DenseMap<const CallExpr*, PendingTryDescend>& calls,
                                 FlowState& state,
                                 bool& feasible) {
        if (!cond || !feasible) return;
        cond = strip_wrappers(cond);
        if (!cond) return;
        if (const auto* uo = dyn_cast<UnaryOperator>(cond); uo && uo->getOpcode() == UO_LNot) {
            refine_condition(ctx, uo->getSubExpr(), !truth, calls, state, feasible);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(cond)) {
            if (bo->getOpcode() == BO_LAnd) {
                if (truth) {
                    // The CFG visits the left operand before the right operand. By
                    // the time this combined condition is refined, the right side
                    // may have changed values referenced by the left side; replaying
                    // that earlier test would manufacture a stale fact. The CFG
                    // edge for the left operand already carries its refinement.
                    refine_condition(ctx, bo->getRHS(), true, calls, state, feasible);
                }
                return;
            }
            if (bo->getOpcode() == BO_LOr) {
                if (!truth) {
                    // As above, only refine the operand evaluated last here.
                    refine_condition(ctx, bo->getRHS(), false, calls, state, feasible);
                }
                return;
            }
        }
        BoolFact bf;
        if (extract_bool_fact(ctx, cond, state, calls, bf)) {
            if (!apply_bool_fact(bf, truth, state)) feasible = false;
            return;
        }
        // Implicit truth test on an integer variable: `if (d)` / `if (!d)`.
        if (const auto* var = extract_local_var(cond)) {
            if (state.escaped_vars.count(var) != 0) return;
            if (ParamIntState* st = get_mutable_int_state(state, var)) {
                const BinaryOperatorKind op = truth ? BO_NE : BO_EQ;
                if (!refine_int_cmp(*st, op, false, 0)) feasible = false;
            }
        }
    }

    class StmtFlow : public RecursiveASTVisitor<StmtFlow> {
        ASTContext& ctx;
        FlowState& state;
        const llvm::DenseSet<const Stmt*>& cfg_stmts;
        const Stmt* root;
        llvm::DenseMap<const CallExpr*, PendingTryDescend>& try_descend_calls;
        llvm::DenseMap<const UnaryOperator*, LocalIntFact>& post_ops;
        const llvm::DenseSet<const Expr*>& exempted_addrof_exprs;

        void escape_lvalue_targets(const Expr* expr) {
            llvm::SmallVector<const VarDecl*, 4> targets;
            collect_lvalue_targets(expr, targets);
            for (const VarDecl* target : targets) {
                escape_var(state, target);
            }
        }

        void record_const_aliases(const VarDecl* dst, const Expr* init) {
            llvm::SmallVector<const VarDecl*, 4> targets;
            collect_lvalue_targets(init, targets);
            if (targets.empty()) return;
            std::set<const VarDecl*> resolved;
            for (const VarDecl* target : targets) {
                auto ait = state.const_aliases.find(target);
                if (ait != state.const_aliases.end()) {
                    resolved.insert(ait->second.begin(), ait->second.end());
                } else {
                    resolved.insert(target);
                }
            }
            if (!resolved.empty()) {
                state.const_aliases[dst] = std::move(resolved);
            }
        }

        void escape_const_alias_or_var(const Expr* expr) {
            escape_lvalue_targets(expr);
        }

        void invalidate_escaped() {
            llvm::SmallVector<const VarDecl*, 8> escaped;
            escaped.reserve(state.escaped_vars.size());
            for (const VarDecl* v : state.escaped_vars) {
                escaped.push_back(v);
            }
            for (const VarDecl* v : escaped) {
                invalidate_reverse_dependents(state, v);
                clear_var_value_facts(state, v, /*mark_escaped=*/false,
                                      /*erase_const_aliases=*/false);
            }
        }

        static bool asm_constraint_allows_memory(llvm::StringRef constraint) {
            return constraint.find_first_of("moV<>pgX") != llvm::StringRef::npos;
        }

        bool expr_needs_asm_escape(const Expr* e, llvm::StringRef constraint) const {
            if (asm_constraint_allows_memory(constraint)) return true;
            if (!e || e->getType().isNull()) return false;
            const QualType ty = e->getType();
            if (ty->isPointerType() || ty->isReferenceType()) return true;
            if (ty->isRecordType() || ty->isArrayType()) {
                llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_rec;
                return record_contains_ptr_or_ref(ctx, ty, visited_rec);
            }
            return false;
        }

        void invalidate_aliasing_if_nonlocal(const Expr* expr,
                                             QualType mut_ty,
                                             const VarDecl* skip_var = nullptr) {
            if (!is_recursion_budget_type(mut_ty)) return;
            llvm::SmallVector<const VarDecl*, 4> targets;
            collect_lvalue_targets(expr, targets);
            if (targets.empty()) {
                invalidate_aliasing_params_for_type(state, mut_ty, skip_var);
                return;
            }
            for (const VarDecl* t : targets) {
                const bool is_local_value =
                    t && t->hasLocalStorage() && !isa<ParmVarDecl>(t) &&
                    !t->getType().isNull() && !t->getType()->isPointerType() &&
                    !t->getType()->isReferenceType();
                if (!is_local_value) {
                    invalidate_aliasing_params_for_type(state, mut_ty, skip_var);
                    return;
                }
            }
        }

    public:
        StmtFlow(ASTContext& ctx,
                 FlowState& state,
                 const llvm::DenseSet<const Stmt*>& cfg_stmts,
                 const Stmt* root,
                 llvm::DenseMap<const CallExpr*, PendingTryDescend>& try_descend_calls,
                 llvm::DenseMap<const UnaryOperator*, LocalIntFact>& post_ops,
                 const llvm::DenseSet<const Expr*>& exempted_addrof_exprs)
            : ctx(ctx),
              state(state),
              cfg_stmts(cfg_stmts),
              root(root),
              try_descend_calls(try_descend_calls),
              post_ops(post_ops),
              exempted_addrof_exprs(exempted_addrof_exprs) {}

        bool TraverseStmt(Stmt* s) {
            if (!s) return true;
            if (s != root && cfg_stmts.count(s) != 0) return true;
            if (const auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(s);
                uett && (uett->getKind() == UETT_SizeOf || uett->getKind() == UETT_AlignOf ||
                         uett->getKind() == UETT_PreferredAlignOf)) {
                return true;
            }
            if (isa<CXXNoexceptExpr>(s)) return true;
            if (const auto* lam = dyn_cast<LambdaExpr>(s)) {
                for (const LambdaCapture& cap : lam->captures()) {
                    if (!cap.capturesVariable()) continue;
                    const auto* var = dyn_cast_or_null<VarDecl>(cap.getCapturedVar());
                    if (!var) continue;
                    const QualType vt = var->getType().getNonReferenceType();
                    if (cap.getCaptureKind() == LCK_ByRef) {
                        if (!vt.isConstQualified() || vt->isPointerType() ||
                            var->getType()->isReferenceType()) {
                            escape_var(state, var);
                            if (var->isInitCapture() && var->getInit()) {
                                escape_lvalue_targets(var->getInit());
                            }
                        }
                    } else if (cap.getCaptureKind() == LCK_ByCopy) {
                        // Capturing a pointer (even const T*) by copy stores an alias
                        // in an untracked closure field; escape its possible pointees.
                        if (vt->isPointerType()) {
                            escape_var(state, var);
                            if (var->isInitCapture() && var->getInit()) {
                                escape_lvalue_targets(var->getInit());
                            }
                        }
                    }
                }
                for (Expr* init : lam->capture_inits()) {
                    if (!init) continue;
                    if (!init->getType().isNull() && init->getType()->isPointerType()) {
                        escape_lvalue_targets(init);
                    }
                    StmtFlow init_flow(ctx, state, cfg_stmts, init, try_descend_calls, post_ops,
                                       exempted_addrof_exprs);
                    init_flow.TraverseStmt(init);
                }
                return true;
            }
            return RecursiveASTVisitor<StmtFlow>::TraverseStmt(s);
        }

        bool TraverseTypeLoc(TypeLoc, bool = true) { return true; }

        bool VisitDeclStmt(DeclStmt* ds) {
            for (Decl* d : ds->decls()) {
                const auto* var = dyn_cast<VarDecl>(d);
                if (!var) continue;
                invalidate_var_facts(state, var);
                state.escaped_vars.erase(var);
                state.local_ints.erase(var);
                state.budgets.erase(var);
                // Static and thread-local initialization is conditional on whether
                // it has already run. CFG initializers model the initializing path,
                // but not the later invocations that skip it. Never derive a
                // per-invocation depth fact from a persistent initializer.
                const bool persistent_initializer =
                    var->isStaticLocal() || var->getTLSKind() != VarDecl::TLS_None;
                const Expr* init = var->getInit();
                if (!init) continue;
                // Binding a non-const reference aliases the target; invalidate target immediately
                // and never track the non-const reference as an independent value.
                if (is_nonconst_ref_type(var->getType())) {
                    escape_lvalue_targets(init);
                    continue;
                }
                if (var->getType()->isReferenceType()) {
                    if (var->hasLocalStorage()) {
                        record_const_aliases(var, init);
                    } else {
                        escape_lvalue_targets(init);
                    }
                    continue;
                }
                if (var->getType()->isPointerType() &&
                    var->getType()->getPointeeType().isConstQualified()) {
                    if (var->hasLocalStorage()) {
                        record_const_aliases(var, init);
                    } else {
                        escape_lvalue_targets(init);
                        continue;
                    }
                } else if (var->getType()->isPointerType()) {
                    // Forming a mutable pointer alias (e.g. `B* p = b;`, `B* const p = b;`,
                    // `void* vp = b;`) allows unmonitored mutation of the pointee.
                    escape_lvalue_targets(init);
                    continue;
                }
                if (persistent_initializer) continue;
                if (is_recursion_budget_type(var->getType())) {
                    if (is_budget_factory_call(init)) {
                        BudgetFact bf;
                        bf.from_factory = true;
                        state.budgets[var] = bf;
                    } else if (const auto* src = extract_budget_var(init)) {
                        auto it = state.budgets.find(src);
                        if (it != state.budgets.end()) {
                            state.budgets[var] = it->second;
                        }
                    }
                } else if (var->getType()->isBooleanType()) {
                    BoolFact bf;
                    if (extract_bool_fact(ctx, init, state, try_descend_calls, bf)) {
                        state.bool_facts[var] = bf;
                    }
                } else if (is_tracked_int_param_type(var->getType())) {
                    const ParmVarDecl* origin = nullptr;
                    ParamIntState ist;
                    if (eval_int_expr(ctx, init, state, post_ops, origin, ist)) {
                        normalize_int_state_for_type(ctx, var->getType(), ist);
                        state.local_ints[var] = {origin, ist};
                    }
                }
            }
            return true;
        }

        static bool expr_is_pointer_like(const Expr* e) {
            e = strip_wrappers(e);
            return e && !e->getType().isNull() && e->getType()->isPointerType();
        }

        void handle_mutable_cast(const ExplicitCastExpr* ce, bool budget_only) {
            if (!ce) return;
            const QualType dst = ce->getTypeAsWritten().getCanonicalType();
            const bool to_nonconst_ptr =
                dst->isPointerType() && !dst->getPointeeType().isConstQualified();
            if ((to_nonconst_ptr || is_nonconst_ref_type(dst)) &&
                (!budget_only || is_recursion_budget_type(dst))) {
                escape_const_alias_or_var(ce->getSubExpr());
                invalidate_aliasing_if_nonlocal(ce->getSubExpr(), dst);
                return;
            }
            const bool ptr_to_nonbool_repr =
                expr_is_pointer_like(ce->getSubExpr()) &&
                ((dst->isIntegerType() && !dst->isBooleanType()) ||
                 (isa<BuiltinBitCastExpr>(ce) && !dst->isPointerType() && !dst->isBooleanType()));
            if (ptr_to_nonbool_repr) {
                escape_const_alias_or_var(ce->getSubExpr());
            }
        }

        bool VisitCXXConstCastExpr(CXXConstCastExpr* ce) {
            handle_mutable_cast(ce, /*budget_only=*/false);
            return true;
        }

        bool VisitCStyleCastExpr(CStyleCastExpr* ce) {
            handle_mutable_cast(ce, /*budget_only=*/false);
            return true;
        }

        bool VisitCXXFunctionalCastExpr(CXXFunctionalCastExpr* ce) {
            handle_mutable_cast(ce, /*budget_only=*/false);
            return true;
        }

        bool VisitCXXStaticCastExpr(CXXStaticCastExpr* ce) {
            handle_mutable_cast(ce, /*budget_only=*/true);
            return true;
        }

        bool VisitCXXReinterpretCastExpr(CXXReinterpretCastExpr* ce) {
            handle_mutable_cast(ce, /*budget_only=*/true);
            return true;
        }

        bool VisitBuiltinBitCastExpr(BuiltinBitCastExpr* ce) {
            handle_mutable_cast(ce, /*budget_only=*/true);
            return true;
        }

        bool VisitInitListExpr(InitListExpr* ile) {
            if (!ile) return true;
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) return true;
            if (sem->getType()->isArrayType()) {
                const QualType elem = ctx.getBaseElementType(sem->getType()).getCanonicalType();
                if (elem->isPointerType() || elem->isReferenceType()) {
                    for (const Expr* init : sem->inits()) {
                        escape_lvalue_targets(init);
                    }
                    if (const Expr* filler = sem->getArrayFiller()) {
                        escape_lvalue_targets(filler);
                    }
                }
                return true;
            }
            const CXXRecordDecl* rec = sem->getType()->getAsCXXRecordDecl();
            if (!rec || !rec->isCompleteDefinition()) return true;
            if (rec->isUnion()) {
                if (sem->getNumInits() == 0) return true;
                if (const FieldDecl* active = sem->getInitializedFieldInUnion()) {
                    const QualType ft = ctx.getBaseElementType(active->getType()).getCanonicalType();
                    if (ft->isPointerType() || ft->isReferenceType()) {
                        escape_lvalue_targets(sem->getInit(0));
                    }
                } else {
                    for (const Expr* init : sem->inits()) {
                        escape_lvalue_targets(init);
                    }
                }
                return true;
            }
            unsigned idx = rec->getNumBases();
            for (const FieldDecl* field : rec->fields()) {
                if (field->isUnnamedBitField()) continue;
                if (idx >= sem->getNumInits()) break;
                const Expr* init = sem->getInit(idx++);
                const QualType ft = ctx.getBaseElementType(field->getType()).getCanonicalType();
                if (ft->isPointerType() || ft->isReferenceType()) {
                    escape_lvalue_targets(init);
                }
            }
            return true;
        }

        bool VisitCXXParenListInitExpr(CXXParenListInitExpr* ple) {
            if (!ple) return true;
            if (ple->getType()->isArrayType()) {
                const QualType elem = ctx.getBaseElementType(ple->getType()).getCanonicalType();
                if (elem->isPointerType() || elem->isReferenceType()) {
                    for (const Expr* init : ple->getInitExprs()) {
                        escape_lvalue_targets(init);
                    }
                }
                return true;
            }
            const CXXRecordDecl* rec = ple->getType()->getAsCXXRecordDecl();
            if (!rec || !rec->isCompleteDefinition()) return true;
            unsigned idx = rec->getNumBases();
            const auto inits = ple->getInitExprs();
            for (const FieldDecl* field : rec->fields()) {
                if (field->isUnnamedBitField()) continue;
                if (idx >= inits.size()) break;
                const Expr* init = inits[idx++];
                const QualType ft = ctx.getBaseElementType(field->getType()).getCanonicalType();
                if (ft->isPointerType() || ft->isReferenceType()) {
                    escape_lvalue_targets(init);
                }
                if (rec->isUnion()) break;
            }
            return true;
        }

        bool VisitCXXConstructExpr(CXXConstructExpr* ce) {
            if (!ce) return true;
            const CXXConstructorDecl* ctor = ce->getConstructor();
            if (!ctor) return true;
            const bool escape_const_ptr_ref = !ctor->isCopyOrMoveConstructor() &&
                                              !is_recursion_budget_record(ctor->getParent());
            for (unsigned i = 0; i < ce->getNumArgs(); ++i) {
                const Expr* arg = ce->getArg(i);
                if (!arg) continue;
                if (i < ctor->getNumParams()) {
                    const QualType pt = ctor->getParamDecl(i)->getType();
                    if (is_nonconst_ref_type(pt) ||
                        (escape_const_ptr_ref && (pt->isPointerType() || pt->isReferenceType()))) {
                        escape_lvalue_targets(arg);
                    }
                } else {
                    const QualType at = arg->getType();
                    if (!at.isNull() && (at->isPointerType() || at->isReferenceType())) {
                        escape_lvalue_targets(arg);
                    } else if (!at.isNull() && (at->isRecordType() || at->isArrayType())) {
                        llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_rec;
                        if (record_contains_ptr_or_ref(ctx, at, visited_rec)) {
                            escape_lvalue_targets(arg);
                        }
                    }
                }
            }
            return true;
        }

        bool VisitBinaryOperator(BinaryOperator* bo) {
            const BinaryOperatorKind op = bo->getOpcode();
            if (op == BO_Assign) {
                const auto* lhs_var = extract_local_var(bo->getLHS());
                if (!lhs_var || !lhs_var->hasLocalStorage() ||
                    lhs_var->getType()->isReferenceType()) {
                    escape_lvalue_targets(bo->getLHS());
                    if (bo->getLHS() && !bo->getLHS()->getType().isNull() &&
                        (bo->getLHS()->getType()->isPointerType() ||
                         bo->getLHS()->getType()->isReferenceType())) {
                        escape_lvalue_targets(bo->getRHS());
                    }
                    return true;
                }
                invalidate_var_facts(state, lhs_var);
                invalidate_reverse_dependents(state, lhs_var);
                if (lhs_var->getType()->isPointerType() &&
                    lhs_var->getType()->getPointeeType().isConstQualified()) {
                    record_const_aliases(lhs_var, bo->getRHS());
                    // If a mutable alias to lhs_var already exists, the newly
                    // assigned target is immediately reachable through it.
                    if (state.escaped_vars.count(lhs_var) != 0) {
                        escape_var(state, lhs_var);
                    }
                    if (is_recursion_budget_type(lhs_var->getType())) {
                        state.budgets.erase(lhs_var);
                        if (state.escaped_vars.count(lhs_var) == 0) {
                            if (is_budget_factory_call(bo->getRHS())) {
                                BudgetFact bf;
                                bf.from_factory = true;
                                state.budgets[lhs_var] = bf;
                            } else if (const auto* src = extract_budget_var(bo->getRHS())) {
                                auto it = state.budgets.find(src);
                                if (it != state.budgets.end()) {
                                    state.budgets[lhs_var] = it->second;
                                }
                            }
                        }
                    }
                    return true;
                }
                if (lhs_var->getType()->isPointerType()) {
                    state.budgets.erase(lhs_var);
                    escape_lvalue_targets(bo->getRHS());
                    return true;
                }
                if (is_recursion_budget_type(lhs_var->getType())) {
                    state.budgets.erase(lhs_var);
                    if (state.escaped_vars.count(lhs_var) != 0) return true;
                    if (is_budget_factory_call(bo->getRHS())) {
                        BudgetFact bf;
                        bf.from_factory = true;
                        state.budgets[lhs_var] = bf;
                    } else if (const auto* src = extract_budget_var(bo->getRHS())) {
                        auto it = state.budgets.find(src);
                        if (it != state.budgets.end()) {
                            state.budgets[lhs_var] = it->second;
                        }
                    }
                    return true;
                }
                if (lhs_var->getType()->isBooleanType()) {
                    if (state.escaped_vars.count(lhs_var) != 0) return true;
                    BoolFact bf;
                    if (extract_bool_fact(ctx, bo->getRHS(), state, try_descend_calls, bf)) {
                        state.bool_facts[lhs_var] = bf;
                    }
                    return true;
                }
                if (is_tracked_int_param_type(lhs_var->getType())) {
                    if (state.escaped_vars.count(lhs_var) != 0) return true;
                    const ParmVarDecl* origin = nullptr;
                    ParamIntState ist;
                    if (eval_int_expr(ctx, bo->getRHS(), state, post_ops, origin, ist)) {
                        normalize_int_state_for_type(ctx, lhs_var->getType(), ist);
                        if (const auto* p = dyn_cast<ParmVarDecl>(lhs_var); p && origin == p) {
                            state.param_ints[p] = ist;
                        } else if (isa<ParmVarDecl>(lhs_var)) {
                            state.param_ints[cast<ParmVarDecl>(lhs_var)].unknown = true;
                        } else {
                            state.local_ints[lhs_var] = {origin, ist};
                        }
                    } else if (const auto* p = dyn_cast<ParmVarDecl>(lhs_var)) {
                        state.param_ints[p].unknown = true;
                    } else {
                        state.local_ints.erase(lhs_var);
                    }
                }
                return true;
            }
            if (bo->isCompoundAssignmentOp()) {
                const auto* lhs_var = extract_local_var(bo->getLHS());
                if (!lhs_var) {
                    escape_lvalue_targets(bo->getLHS());
                    return true;
                }
                const bool is_ptr = lhs_var->getType()->isPointerType();
                invalidate_var_facts(state, lhs_var, /*erase_const_aliases=*/!is_ptr);
                invalidate_reverse_dependents(state, lhs_var);
                if (is_ptr && is_recursion_budget_type(lhs_var->getType())) {
                    state.budgets.erase(lhs_var);
                }
                if (state.escaped_vars.count(lhs_var) != 0) return true;
                const ParmVarDecl* origin = nullptr;
                ParamIntState in_st;
                if (!get_int_origin_and_state(state, lhs_var, origin, in_st)) return true;
                bool neg = false;
                uint64_t mag = 0;
                ParamIntState out_st;
                bool ok = false;
                if (eval_const_int(ctx, bo->getRHS(), neg, mag) && !neg) {
                    if (op == BO_SubAssign) ok = apply_sub_step(in_st, mag, out_st);
                    else if (op == BO_AddAssign) ok = apply_add_step(in_st, mag, out_st);
                    else if (op == BO_DivAssign) ok = apply_div_or_shr_step(in_st, mag, false, out_st);
                    else if (op == BO_ShrAssign) ok = apply_div_or_shr_step(in_st, mag, true, out_st);
                }
                if (ok) {
                    if (const auto* p = dyn_cast<ParmVarDecl>(lhs_var)) {
                        state.param_ints[p] = out_st;
                    } else {
                        state.local_ints[lhs_var] = {origin, out_st};
                    }
                } else if (const auto* p = dyn_cast<ParmVarDecl>(lhs_var)) {
                    state.param_ints[p].unknown = true;
                } else {
                    state.local_ints.erase(lhs_var);
                }
            }
            return true;
        }

        bool VisitUnaryOperator(UnaryOperator* uo) {
            const UnaryOperatorKind op = uo->getOpcode();
            if (op == UO_AddrOf) {
                if (exempted_addrof_exprs.count(uo) == 0 && !is_const_only_pointer_use(ctx, uo)) {
                    escape_lvalue_targets(uo->getSubExpr());
                }
                return true;
            }
            if (op == UO_PreDec || op == UO_PostDec || op == UO_PreInc || op == UO_PostInc) {
                const auto* var = extract_local_var(uo->getSubExpr());
                if (!var) {
                    escape_lvalue_targets(uo->getSubExpr());
                    return true;
                }
                const bool is_ptr = var->getType()->isPointerType();
                invalidate_var_facts(state, var, /*erase_const_aliases=*/!is_ptr);
                invalidate_reverse_dependents(state, var);
                if (is_ptr && is_recursion_budget_type(var->getType())) {
                    state.budgets.erase(var);
                }
                if (state.escaped_vars.count(var) != 0) return true;
                const ParmVarDecl* origin = nullptr;
                ParamIntState in_st;
                if (!get_int_origin_and_state(state, var, origin, in_st)) return true;
                if (op == UO_PostDec || op == UO_PostInc) {
                    post_ops[uo] = {origin, in_st};
                }
                ParamIntState out_st;
                const bool ok = (op == UO_PreDec || op == UO_PostDec)
                                    ? apply_sub_step(in_st, 1, out_st)
                                    : apply_add_step(in_st, 1, out_st);
                if (ok) {
                    if (const auto* p = dyn_cast<ParmVarDecl>(var)) {
                        state.param_ints[p] = out_st;
                    } else {
                        state.local_ints[var] = {origin, out_st};
                    }
                } else if (const auto* p = dyn_cast<ParmVarDecl>(var)) {
                    state.param_ints[p].unknown = true;
                } else {
                    state.local_ints.erase(var);
                }
            }
            return true;
        }

        bool VisitCallExpr(CallExpr* call) {
            const Expr* base = nullptr;
            const Expr* arg = nullptr;
            if (is_try_descend_call(call, &base, &arg)) {
                const VarDecl* src = extract_deref_or_var(base);
                const VarDecl* dst = extract_addrof_var(arg);
                const ParmVarDecl* origin = nullptr;
                if (src && state.escaped_vars.count(src) == 0) {
                    auto it = state.budgets.find(src);
                    if (it != state.budgets.end() && !it->second.from_factory &&
                        (it->second.equals_origin || it->second.strictly_smaller)) {
                        origin = it->second.origin;
                    }
                }
                if (dst) {
                    // Record pre-call source origin (handles in-place `b.try_descend(&b)`).
                    // Never re-establish a budget fact on a variable with a live mutable alias.
                    if (state.escaped_vars.count(dst) != 0) origin = nullptr;
                    try_descend_calls[call] = {dst, origin};
                    invalidate_var_facts(state, dst);
                    invalidate_reverse_dependents(state, dst);
                    state.budgets.erase(dst);
                    invalidate_aliasing_params(state, dst, /*skip_var=*/dst);
                } else if (arg) {
                    escape_lvalue_targets(arg);
                    const QualType arg_pt = canonical_alias_base_type(arg->getType());
                    if (!arg_pt.isNull()) {
                        llvm::SmallVector<QualType, 1> pts;
                        pts.push_back(arg_pt);
                        invalidate_aliasing_params_for_pointees(state, pts);
                    }
                }
                return true;
            }
            const Expr* budget_lhs = nullptr;
            const Expr* budget_rhs = nullptr;
            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
                op && op->getOperator() == OO_Equal && op->getNumArgs() == 2 &&
                is_recursion_budget_type(op->getArg(0)->getType())) {
                budget_lhs = op->getArg(0);
                budget_rhs = op->getArg(1);
            } else if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call);
                       mcall && mcall->getNumArgs() == 1 && mcall->getMethodDecl() &&
                       mcall->getMethodDecl()->getOverloadedOperator() == OO_Equal &&
                       mcall->getImplicitObjectArgument() &&
                       is_recursion_budget_type(mcall->getImplicitObjectArgument()->getType())) {
                budget_lhs = mcall->getImplicitObjectArgument();
                budget_rhs = mcall->getArg(0);
            }
            if (budget_lhs) {
                if (const auto* lhs_var = extract_budget_var(budget_lhs)) {
                    invalidate_var_facts(state, lhs_var);
                    invalidate_reverse_dependents(state, lhs_var);
                    state.budgets.erase(lhs_var);
                    invalidate_aliasing_params(state, lhs_var);
                    if (state.escaped_vars.count(lhs_var) != 0) return true;
                    if (is_budget_factory_call(budget_rhs)) {
                        BudgetFact bf;
                        bf.from_factory = true;
                        state.budgets[lhs_var] = bf;
                    } else if (const auto* src = extract_budget_var(budget_rhs)) {
                        auto it = state.budgets.find(src);
                        if (it != state.budgets.end()) {
                            state.budgets[lhs_var] = it->second;
                        }
                    }
                } else {
                    escape_lvalue_targets(budget_lhs);
                    invalidate_aliasing_if_nonlocal(budget_lhs, budget_lhs->getType());
                }
                return true;
            }
            if (is_budget_factory_call(call)) {
                for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                    if (const VarDecl* dst = extract_addrof_var(call->getArg(i));
                        dst && is_recursion_budget_type(dst->getType())) {
                        invalidate_var_facts(state, dst);
                        invalidate_reverse_dependents(state, dst);
                        invalidate_aliasing_params(state, dst, /*skip_var=*/dst);
                        BudgetFact bf;
                        bf.from_factory = true;
                        state.budgets[dst] = bf;
                    } else if (is_recursion_budget_type(call->getArg(i)->getType())) {
                        escape_lvalue_targets(call->getArg(i));
                        invalidate_aliasing_if_nonlocal(call->getArg(i),
                                                        call->getArg(i)->getType());
                    }
                }
                return true;
            }
            if (is_addressof_builtin_call(call)) {
                if (exempted_addrof_exprs.count(call) == 0 &&
                    !is_const_only_pointer_use(ctx, call)) {
                    escape_lvalue_targets(call->getArg(0));
                }
                return true;
            }
            if (is_const_budget_method_call(call)) return true;

            // Any other non-const member call on a tracked recursion_budget
            // conservatively invalidates the implicit object argument.
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                const CXXMethodDecl* method = mcall->getMethodDecl();
                const Expr* obj = mcall->getImplicitObjectArgument();
                if (obj && (!method || (!method->isStatic() && !method->isConst())) &&
                    is_recursion_budget_type(obj->getType())) {
                    escape_lvalue_targets(obj);
                    invalidate_aliasing_if_nonlocal(obj, obj->getType());
                }
            }

            // Non-const pointer/reference escapes invalidate tracked state conservatively.
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                callee->getIdentifier()->getName() == "bit_cast" && call->getNumArgs() == 1 &&
                !call->getType().isNull()) {
                const QualType ret_ty = call->getType().getCanonicalType();
                const bool to_nonconst_ptr =
                    ret_ty->isPointerType() && !ret_ty->getPointeeType().isConstQualified();
                if ((to_nonconst_ptr || is_nonconst_ref_type(ret_ty)) &&
                    is_recursion_budget_type(ret_ty)) {
                    escape_const_alias_or_var(call->getArg(0));
                    invalidate_aliasing_if_nonlocal(call->getArg(0), ret_ty);
                } else if (expr_is_pointer_like(call->getArg(0)) && !ret_ty->isPointerType() &&
                           !ret_ty->isBooleanType()) {
                    escape_const_alias_or_var(call->getArg(0));
                }
            }
            const FunctionProtoType* indirect_proto = nullptr;
            if (!callee && call->getCallee()) {
                const Expr* callee_expr = strip_wrappers(call->getCallee());
                if (const auto* pmf = dyn_cast_or_null<BinaryOperator>(callee_expr);
                    pmf && (pmf->getOpcode() == BO_PtrMemD || pmf->getOpcode() == BO_PtrMemI)) {
                    if (const auto* mpt = pmf->getRHS()
                                              ->getType()
                                              .getCanonicalType()
                                              ->getAs<MemberPointerType>()) {
                        indirect_proto = mpt->getPointeeType()
                                             .getCanonicalType()
                                             ->getAs<FunctionProtoType>();
                    }
                    if ((!indirect_proto || !indirect_proto->isConst()) && pmf->getLHS() &&
                        is_recursion_budget_type(pmf->getLHS()->getType())) {
                        escape_lvalue_targets(pmf->getLHS());
                    }
                } else if (callee_expr) {
                    QualType ct = callee_expr->getType().getCanonicalType();
                    if (ct->isPointerType() || ct->isReferenceType()) {
                        ct = ct->getPointeeType().getCanonicalType();
                    }
                    indirect_proto = ct->getAs<FunctionProtoType>();
                }
            }
            bool ret_record_has_ptr = false;
            if (!call->getType().isNull() &&
                (call->getType()->isRecordType() || call->getType()->isArrayType())) {
                llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_ret;
                ret_record_has_ptr =
                    record_contains_ptr_or_ref(ctx, call->getType(), visited_ret);
            }
            if (ret_record_has_ptr) {
                if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                    escape_lvalue_targets(mcall->getImplicitObjectArgument());
                }
            }
            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                const Expr* a = call->getArg(i);
                unsigned pidx = i;
                const auto* op_call = dyn_cast<CXXOperatorCallExpr>(call);
                const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
                if (op_call && method && method->isStatic() &&
                    op_call->getOperator() == OO_Subscript &&
                    !operator_call_param_index(op_call, callee, i, pidx)) {
                    continue;
                }
                const bool is_operator_receiver = op_call &&
                    !operator_call_param_index(op_call, callee, i, pidx);
                const bool is_member_op_this = is_operator_receiver && method &&
                    !method->isStatic();
                const bool ptr_is_readonly =
                    !is_member_op_this && is_const_ptr_or_ref_param_readonly(ctx, call, pidx);
                if (const auto* target = extract_addrof_var(a)) {
                    QualType pt = a->getType().getCanonicalType();
                    if (pt->isPointerType() && !ptr_is_readonly) {
                        escape_var(state, target);
                    }
                } else if (QualType pt = a->getType().getCanonicalType();
                           pt->isPointerType() && !ptr_is_readonly) {
                    escape_lvalue_targets(a);
                } else if (callee) {
                    if (is_member_op_this) {
                        if (ret_record_has_ptr) escape_lvalue_targets(a);
                        continue;
                    }
                    if (pidx < callee->getNumParams()) {
                        const QualType param_ty = callee->getParamDecl(pidx)->getType();
                        if (is_nonconst_ref_type(param_ty) ||
                            (ret_record_has_ptr && param_ty->isReferenceType()) ||
                            (param_ty->isReferenceType() && !is_direct_materialized_temp(a) &&
                             !ptr_is_readonly)) {
                            escape_lvalue_targets(a);
                        }
                    }
                } else if (indirect_proto) {
                    if (i < indirect_proto->getNumParams()) {
                        const QualType param_ty = indirect_proto->getParamType(i);
                        if (is_nonconst_ref_type(param_ty) ||
                            (ret_record_has_ptr && param_ty->isReferenceType()) ||
                            (param_ty->isReferenceType() && !is_direct_materialized_temp(a))) {
                            escape_lvalue_targets(a);
                        }
                    }
                } else if (a->isLValue() &&
                           (ret_record_has_ptr || !a->getType().isConstQualified())) {
                    escape_lvalue_targets(a);
                }
            }
            return true;
        }

        bool VisitGCCAsmStmt(GCCAsmStmt* s) {
            if (!s) return true;
            bool may_write_memory = false;
            for (unsigned i = 0; i < s->getNumClobbers(); ++i) {
                if (s->getClobber(i) == "memory") {
                    may_write_memory = true;
                    break;
                }
            }
            for (unsigned i = 0; i < s->getNumInputs(); ++i) {
                const Expr* in = s->getInputExpr(i);
                if (!in) continue;
                const std::string c = s->getInputConstraint(i);
                if (expr_needs_asm_escape(in, c)) {
                    escape_lvalue_targets(in);
                }
            }
            for (unsigned i = 0; i < s->getNumOutputs(); ++i) {
                const Expr* out = s->getOutputExpr(i);
                if (!out) continue;
                const std::string c = s->getOutputConstraint(i);
                const bool is_plus = !c.empty() && c[0] == '+';
                const bool escape_out =
                    asm_constraint_allows_memory(c) || (is_plus && expr_needs_asm_escape(out, c));
                const VarDecl* out_var = extract_local_var(out);
                if (out_var && out_var->hasLocalStorage() &&
                    !out_var->getType()->isReferenceType()) {
                    if (escape_out) {
                        escape_var(state, out_var);
                    } else {
                        invalidate_reverse_dependents(state, out_var);
                        clear_var_value_facts(state, out_var, /*mark_escaped=*/false,
                                              /*erase_const_aliases=*/true);
                    }
                } else {
                    escape_lvalue_targets(out);
                    invalidate_aliasing_if_nonlocal(out, out->getType());
                    may_write_memory = true;
                }
            }
            if (may_write_memory) {
                invalidate_escaped();
            }
            return true;
        }

        bool VisitMSAsmStmt(MSAsmStmt*) {
            for (auto& [p, st] : state.param_ints) {
                (void)p;
                st.unknown = true;
            }
            state.local_ints.clear();
            state.budgets.clear();
            state.bool_facts.clear();
            state.const_aliases.clear();
            return true;
        }

        bool VisitCXXNewExpr(CXXNewExpr* ne) {
            if (!ne) return true;
            const FunctionDecl* op_new = ne->getOperatorNew();
            const unsigned first_placement_param = 1 + (ne->passAlignment() ? 1 : 0);
            for (unsigned i = 0; i < ne->getNumPlacementArgs(); ++i) {
                const Expr* arg = ne->getPlacementArg(i);
                if (!arg) continue;
                bool escape_arg = false;
                QualType mut_ty = arg->getType();
                if (op_new) {
                    const unsigned pidx = first_placement_param + i;
                    if (pidx < op_new->getNumParams()) {
                        const QualType pt = op_new->getParamDecl(pidx)->getType();
                        mut_ty = pt;
                        if (!pt.isNull()) {
                            if (is_nonconst_ref_type(pt) || pt->isPointerType()) {
                                escape_arg = true;
                            } else if (pt->isReferenceType()) {
                                if (!is_direct_materialized_temp(arg)) {
                                    escape_arg =
                                        !is_const_ptr_or_ref_param_readonly(ctx, op_new, pidx);
                                    if (!escape_arg &&
                                        CallCollector::new_init_may_throw(ctx, ne)) {
                                        if (const FunctionDecl* op_del = ne->getOperatorDelete()) {
                                            const unsigned del_pidx =
                                                1 + (ne->passAlignment() ? 1 : 0) + i;
                                            if (del_pidx < op_del->getNumParams() &&
                                                op_del->getParamDecl(del_pidx)
                                                    ->getType()
                                                    ->isReferenceType() &&
                                                !is_const_ptr_or_ref_param_readonly(ctx, op_del,
                                                                                    del_pidx)) {
                                                escape_arg = true;
                                            }
                                        }
                                    }
                                }
                            } else if (pt->isRecordType() || pt->isArrayType()) {
                                llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_rec;
                                escape_arg = record_contains_ptr_or_ref(ctx, pt, visited_rec);
                            }
                        }
                    } else if (!arg->getType().isNull()) {
                        const QualType at = arg->getType();
                        if (at->isPointerType() || at->isReferenceType()) {
                            escape_arg = true;
                        } else if (at->isRecordType() || at->isArrayType()) {
                            llvm::SmallPtrSet<const CXXRecordDecl*, 8> visited_rec;
                            escape_arg = record_contains_ptr_or_ref(ctx, at, visited_rec);
                        }
                    }
                } else {
                    escape_arg = true;
                }
                if (escape_arg) {
                    escape_lvalue_targets(arg);
                    invalidate_aliasing_if_nonlocal(arg, mut_ty);
                }
            }
            invalidate_escaped();
            return true;
        }

        bool VisitCXXDeleteExpr(CXXDeleteExpr* de) {
            if (!de) return true;
            invalidate_escaped();
            return true;
        }
    };

    static const CXXMethodDecl* lambda_conversion_call_operator(
        const CXXConversionDecl* conversion) {
        const CXXRecordDecl* record = conversion ? conversion->getParent() : nullptr;
        if (!record || !record->isLambda()) return nullptr;
        const CXXMethodDecl* method = record->getLambdaCallOperator();
        if (!method) return nullptr;
        FunctionTemplateDecl* call_template = method->getPrimaryTemplate();
        if (!call_template) call_template = method->getDescribedFunctionTemplate();
        const TemplateArgumentList* args = conversion->getTemplateSpecializationArgs();
        if (call_template && args) {
            void* insert_pos = nullptr;
            if (const FunctionDecl* specialization =
                    call_template->findSpecialization(args->asArray(), insert_pos)) {
                method = cast<CXXMethodDecl>(specialization);
            }
        }
        return method;
    }

    static bool select_runtime_if_branch(IfStmt* ifs, ASTContext& ctx, Stmt*& branch) {
        if (!ifs) return false;
        if (ifs->isConsteval()) {
            branch = ifs->isNegatedConsteval() ? ifs->getThen() : ifs->getElse();
            return true;
        }
        if (!ifs->isConstexpr() || !ifs->getCond() || ifs->getCond()->isValueDependent() ||
            ifs->getCond()->isTypeDependent()) {
            return false;
        }
        bool cond_val = false;
        if (!ifs->getCond()->EvaluateAsBooleanCondition(cond_val, ctx)) return false;
        branch = cond_val ? ifs->getThen() : ifs->getElse();
        return true;
    }

    class CallCollector : public RecursiveASTVisitor<CallCollector> {
        ASTContext& ctx;
        const std::vector<const FunctionDecl*>& funcs;
        const llvm::DenseMap<const FunctionDecl*, unsigned>& func_index;
        const llvm::DenseMap<const CXXMethodDecl*, std::vector<unsigned>>& virtual_overrides;
        const llvm::DenseMap<const CXXRecordDecl*, std::vector<const CXXRecordDecl*>>&
            virtual_dtor_overrides;
        unsigned caller_idx;
        const CXXRecordDecl* cdtor_canon = nullptr;
        std::vector<CallEdge>& edges;
        bool in_ctor_init;
        SourceRange fallback_range;
        const Expr* default_arg_anchor = nullptr;
        llvm::SmallPtrSet<const ParmVarDecl*, 8> active_default_args;
        llvm::SmallPtrSet<const FieldDecl*, 8> active_default_inits;
        llvm::SmallPtrSet<const InitListExpr*, 8> array_new_covered_inits;

    public:
        CallCollector(
            ASTContext& ctx,
            const std::vector<const FunctionDecl*>& funcs,
            const llvm::DenseMap<const FunctionDecl*, unsigned>& func_index,
            const llvm::DenseMap<const CXXMethodDecl*, std::vector<unsigned>>& virtual_overrides,
            const llvm::DenseMap<const CXXRecordDecl*, std::vector<const CXXRecordDecl*>>&
                virtual_dtor_overrides,
            unsigned caller_idx,
            std::vector<CallEdge>& edges,
            bool in_ctor_init = false,
            SourceRange fallback_range = {})
            : ctx(ctx),
              funcs(funcs),
              func_index(func_index),
              virtual_overrides(virtual_overrides),
              virtual_dtor_overrides(virtual_dtor_overrides),
              caller_idx(caller_idx),
              edges(edges),
              in_ctor_init(in_ctor_init),
              fallback_range(fallback_range) {
            if (caller_idx < funcs.size()) {
                const CXXRecordDecl* rec = nullptr;
                if (const auto* ctor = dyn_cast<CXXConstructorDecl>(funcs[caller_idx])) {
                    rec = ctor->getParent();
                } else if (const auto* dtor = dyn_cast<CXXDestructorDecl>(funcs[caller_idx])) {
                    rec = dtor->getParent();
                }
                if (rec) {
                    cdtor_canon = cast<CXXRecordDecl>(rec->getCanonicalDecl());
                }
            }
        }

        static bool is_this_object_expr(const Expr* e) {
            unsigned depth = 0;
            while (e && depth++ < 16) {
                e = e->IgnoreParens();
                if (isa<CXXThisExpr>(e)) return true;
                if (const auto* ce = dyn_cast<CastExpr>(e)) {
                    const CastKind ck = ce->getCastKind();
                    if (ck == CK_NoOp || ck == CK_DerivedToBase ||
                        ck == CK_UncheckedDerivedToBase || ck == CK_BaseToDerived ||
                        ck == CK_LValueToRValue) {
                        e = ce->getSubExpr();
                        continue;
                    }
                    return false;
                }
                if (const auto* uo = dyn_cast<UnaryOperator>(e);
                    uo && uo->getOpcode() == UO_Deref) {
                    e = uo->getSubExpr();
                    continue;
                }
                return false;
            }
            return false;
        }

        static const CXXRecordDecl* get_cdtor_dispatch_record(
            const CallExpr* call,
            const CXXMethodDecl* md,
            const CXXRecordDecl* effective_cdtor_canon) {
            if (!call || !md || !effective_cdtor_canon) return nullptr;
            const Expr* obj = nullptr;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                obj = mcall->getImplicitObjectArgument();
            } else if (isa<CXXOperatorCallExpr>(call) && !md->isStatic() &&
                       call->getNumArgs() >= 1) {
                obj = call->getArg(0);
            }
            if (!obj || !is_this_object_expr(obj)) return nullptr;
            const CXXRecordDecl* recv_rec = get_receiver_record(call, md);
            if (!recv_rec) return nullptr;
            const auto* recv_canon = cast<CXXRecordDecl>(recv_rec->getCanonicalDecl());
            if (effective_cdtor_canon == recv_canon ||
                effective_cdtor_canon->isDerivedFrom(recv_canon)) {
                return effective_cdtor_canon;
            }
            return nullptr;
        }

        static const CXXMethodDecl* resolve_cdtor_method(const CXXMethodDecl* md,
                                                         const CXXRecordDecl* cdtor_rec) {
            if (!md || !cdtor_rec) return md;
            if (const CXXMethodDecl* target = md->getCorrespondingMethodInClass(cdtor_rec)) {
                return target;
            }
            return md;
        }

        static const CXXRecordDecl* static_dynamic_receiver_record(const Expr* obj) {
            unsigned depth = 0;
            while (obj && depth++ < 16) {
                obj = obj->IgnoreParens();
                if (const auto* ice = dyn_cast<ImplicitCastExpr>(obj)) {
                    const CastKind ck = ice->getCastKind();
                    if (ck == CK_NoOp || ck == CK_DerivedToBase ||
                        ck == CK_UncheckedDerivedToBase) {
                        obj = ice->getSubExpr();
                        continue;
                    }
                    return nullptr;
                }
                if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(obj)) {
                    obj = bte->getSubExpr();
                    continue;
                }
                if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(obj)) {
                    obj = mte->getSubExpr();
                    continue;
                }
                if (const auto* ewc = dyn_cast<ExprWithCleanups>(obj)) {
                    obj = ewc->getSubExpr();
                    continue;
                }
                if (isa<CXXConstructExpr>(obj) || isa<CXXTemporaryObjectExpr>(obj)) {
                    return obj->getType().isNull()
                               ? nullptr
                               : obj->getType().getCanonicalType()->getAsCXXRecordDecl();
                }
                if (const auto* dre = dyn_cast<DeclRefExpr>(obj)) {
                    if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                        if (!vd->getType().isNull() && !vd->getType()->isReferenceType() &&
                            !vd->getType()->isPointerType()) {
                            return vd->getType().getCanonicalType()->getAsCXXRecordDecl();
                        }
                    }
                    return nullptr;
                }
                if (const auto* me = dyn_cast<MemberExpr>(obj)) {
                    if (const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl())) {
                        if (!fd->getType().isNull() && !fd->getType()->isReferenceType() &&
                            !fd->getType()->isPointerType()) {
                            return fd->getType().getCanonicalType()->getAsCXXRecordDecl();
                        }
                    }
                    return nullptr;
                }
                if (obj->isPRValue() && !obj->getType().isNull() &&
                    !obj->getType()->isPointerType()) {
                    return obj->getType().getCanonicalType()->getAsCXXRecordDecl();
                }
                return nullptr;
            }
            return nullptr;
        }

        static const CXXMethodDecl* resolve_static_final_overrider(const CallExpr* call,
                                                                   const CXXMethodDecl* md) {
            if (!call || !md || !md->isVirtual()) return nullptr;
            if (md->hasAttr<FinalAttr>() ||
                (md->getParent() && md->getParent()->isEffectivelyFinal())) {
                return md;
            }
            const Expr* obj = nullptr;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                if (const auto* me =
                        dyn_cast_or_null<MemberExpr>(mcall->getCallee()->IgnoreParens());
                    me && me->hasQualifier()) {
                    return md;
                }
                obj = mcall->getImplicitObjectArgument();
            } else if (isa<CXXOperatorCallExpr>(call) && !md->isStatic() &&
                       call->getNumArgs() >= 1) {
                obj = call->getArg(0);
            }
            const CXXRecordDecl* concrete_rd = static_dynamic_receiver_record(obj);
            if (!concrete_rd || !concrete_rd->isCompleteDefinition()) return nullptr;
            return md->getCorrespondingMethodInClass(concrete_rd, /*MayBeBase=*/true);
        }

        static const CXXRecordDecl* get_receiver_record(const CallExpr* call,
                                                        const CXXMethodDecl* md) {
            const Expr* obj = nullptr;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                obj = mcall->getImplicitObjectArgument();
            } else if (isa<CXXOperatorCallExpr>(call) && md && !md->isStatic() &&
                       call->getNumArgs() >= 1) {
                obj = call->getArg(0);
            }
            if (obj && !obj->getType().isNull()) {
                QualType t = obj->getType().getCanonicalType();
                if (t->isPointerType() || t->isReferenceType()) {
                    t = t->getPointeeType().getCanonicalType();
                }
                if (const CXXRecordDecl* rec = t->getAsCXXRecordDecl()) return rec;
            }
            return md ? md->getParent() : nullptr;
        }

        static bool is_dynamically_dispatched_call(const CallExpr* call, const CXXMethodDecl* md) {
            if (!call || !md || !md->isVirtual() || md->hasAttr<FinalAttr>() ||
                (md->getParent() && md->getParent()->isEffectivelyFinal())) {
                return false;
            }
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                if (const auto* me = dyn_cast_or_null<MemberExpr>(mcall->getCallee()->IgnoreParens());
                    me && me->hasQualifier()) {
                    return false;
                }
                return resolve_static_final_overrider(call, md) == nullptr;
            }
            if (isa<CXXOperatorCallExpr>(call) && !md->isStatic() && call->getNumArgs() >= 1) {
                return resolve_static_final_overrider(call, md) == nullptr;
            }
            return false;
        }

        template <typename EmitFn>
        void emit_virtual_overrides(const CXXMethodDecl* md,
                                    const CXXRecordDecl* recv_rec,
                                    EmitFn&& emit) {
            if (!md || !md->isVirtual()) return;
            const auto* canon = cast<CXXMethodDecl>(md->getCanonicalDecl());
            auto ov_it = virtual_overrides.find(canon);
            if (ov_it == virtual_overrides.end()) return;
            const CXXRecordDecl* recv_canon =
                recv_rec ? cast<CXXRecordDecl>(recv_rec->getCanonicalDecl()) : nullptr;
            for (unsigned ov_idx : ov_it->second) {
                if (recv_canon && ov_idx < funcs.size()) {
                    const auto* ov_md = dyn_cast<CXXMethodDecl>(funcs[ov_idx]);
                    const CXXRecordDecl* ov_rec = ov_md ? ov_md->getParent() : nullptr;
                    if (ov_rec) {
                        const auto* ov_canon = cast<CXXRecordDecl>(ov_rec->getCanonicalDecl());
                        if (ov_canon != recv_canon && !ov_rec->isDerivedFrom(recv_canon)) {
                            continue;
                        }
                    }
                }
                emit(ov_idx);
            }
        }

        void emit_call_edge(unsigned callee_idx, CallExpr* call) {
            CallEdge e;
            e.u = caller_idx;
            e.v = callee_idx;
            e.in_ctor_init = in_ctor_init;
            if (default_arg_anchor) {
                e.call_expr = default_arg_anchor;
                e.is_default_arg = true;
                e.implicit_range = fallback_range;
            } else {
                e.call_expr = call;
                if (in_ctor_init && call->getBeginLoc().isInvalid()) {
                    e.implicit_range = fallback_range;
                }
            }
            edges.push_back(std::move(e));
        }

        bool TraverseFunctionDecl(FunctionDecl*) { return true; }
        bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
        bool TraverseLambdaExpr(LambdaExpr* lam) {
            if (!lam) return true;
            // Capture initializers execute in the enclosing caller; the lambda
            // call operator body is collected and analyzed as its own function.
            for (Expr* init : lam->capture_inits()) {
                if (init && !TraverseStmt(init)) return false;
            }
            return true;
        }
        bool TraverseBlockDecl(BlockDecl*) { return true; }
        bool TraverseTypeLoc(TypeLoc, bool = true) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseCXXRewrittenBinaryOperator(CXXRewrittenBinaryOperator* rbo) {
            return !rbo || TraverseStmt(rbo->getSemanticForm());
        }

        static void collect_static_fn_targets(const Expr* e,
                                              ASTContext& ast_ctx,
                                              llvm::SmallVectorImpl<const FunctionDecl*>& out,
                                              llvm::SmallPtrSetImpl<const VarDecl*>& seen_vars,
                                              llvm::SmallPtrSetImpl<const FunctionDecl*>& seen_fns,
                                              unsigned depth = 0) {
            if (!e || depth > 16) return;
            e = e->IgnoreParens();
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                collect_static_fn_targets(ewc->getSubExpr(), ast_ctx, out, seen_vars, seen_fns,
                                          depth + 1);
                return;
            }
            if (const auto* imp = dyn_cast<ImplicitCastExpr>(e)) {
                const CastKind ck = imp->getCastKind();
                if (ck == CK_UserDefinedConversion) {
                    if (const auto* call = dyn_cast<CXXMemberCallExpr>(
                            imp->getSubExpr()->IgnoreParens())) {
                        if (const auto* conversion =
                                dyn_cast_or_null<CXXConversionDecl>(call->getMethodDecl())) {
                            const CXXMethodDecl* method =
                                lambda_conversion_call_operator(conversion);
                            if (method && seen_fns.insert(method->getCanonicalDecl()).second) {
                                out.push_back(method);
                            }
                        }
                    }
                    return;
                }
                if (ck == CK_LValueToRValue || ck == CK_FunctionToPointerDecay || ck == CK_NoOp ||
                    ck == CK_BaseToDerivedMemberPointer) {
                    collect_static_fn_targets(imp->getSubExpr(), ast_ctx, out, seen_vars, seen_fns,
                                              depth + 1);
                }
                return;
            }
            if (const auto* ec = dyn_cast<ExplicitCastExpr>(e)) {
                const CastKind ck = ec->getCastKind();
                if (ck == CK_NoOp || ck == CK_FunctionToPointerDecay ||
                    ck == CK_BaseToDerivedMemberPointer || ck == CK_DerivedToBaseMemberPointer) {
                    collect_static_fn_targets(ec->getSubExpr(), ast_ctx, out, seen_vars, seen_fns,
                                              depth + 1);
                }
                return;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
                if (uo->getOpcode() == UO_Deref || uo->getOpcode() == UO_AddrOf ||
                    (uo->getOpcode() == UO_Plus && uo->getType()->isFunctionPointerType())) {
                    collect_static_fn_targets(uo->getSubExpr(), ast_ctx, out, seen_vars, seen_fns,
                                              depth + 1);
                }
                return;
            }
            if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
                bool cond_val = false;
                if (eval_const_bool(cond->getCond(), ast_ctx, cond_val)) {
                    collect_static_fn_targets(cond_val ? cond->getTrueExpr() : cond->getFalseExpr(),
                                              ast_ctx, out, seen_vars, seen_fns, depth + 1);
                    return;
                }
                collect_static_fn_targets(cond->getTrueExpr(), ast_ctx, out, seen_vars, seen_fns,
                                          depth + 1);
                collect_static_fn_targets(cond->getFalseExpr(), ast_ctx, out, seen_vars, seen_fns,
                                          depth + 1);
                return;
            }
            if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(e)) {
                bool cond_val = false;
                if (eval_const_bool(bcond->getCommon(), ast_ctx, cond_val)) {
                    collect_static_fn_targets(cond_val ? bcond->getCommon() : bcond->getFalseExpr(),
                                              ast_ctx, out, seen_vars, seen_fns, depth + 1);
                    return;
                }
                collect_static_fn_targets(bcond->getCommon(), ast_ctx, out, seen_vars, seen_fns,
                                          depth + 1);
                collect_static_fn_targets(bcond->getFalseExpr(), ast_ctx, out, seen_vars, seen_fns,
                                          depth + 1);
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e); bo && bo->getOpcode() == BO_Comma) {
                collect_static_fn_targets(bo->getRHS(), ast_ctx, out, seen_vars, seen_fns,
                                          depth + 1);
                return;
            }
            if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
                if (const auto* fn = dyn_cast<FunctionDecl>(dre->getDecl())) {
                    if (seen_fns.insert(fn->getCanonicalDecl()).second) {
                        out.push_back(fn);
                    }
                    return;
                }
                if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                    if (isa<ParmVarDecl>(vd) || !vd->hasInit() || !vd->getInit()) return;
                    const QualType vt = vd->getType();
                    if (vt.isNull()) return;
                    const bool is_immutable =
                        vd->isConstexpr() || vt.isConstQualified() || vt->isReferenceType();
                    if (!is_immutable) return;
                    const auto* vcanon = cast<VarDecl>(vd->getCanonicalDecl());
                    if (!seen_vars.insert(vcanon).second) return;
                    collect_static_fn_targets(vd->getInit(), ast_ctx, out, seen_vars, seen_fns,
                                              depth + 1);
                }
            }
        }

        static void resolve_call_targets(const CallExpr* call,
                                         ASTContext& ast_ctx,
                                         llvm::SmallVectorImpl<const FunctionDecl*>& out) {
            if (!call) return;
            if (const FunctionDecl* direct = call->getDirectCallee()) {
                if (const auto* md = dyn_cast<CXXMethodDecl>(direct)) {
                    if (const CXXMethodDecl* final_ov = resolve_static_final_overrider(call, md)) {
                        out.push_back(final_ov);
                        return;
                    }
                }
                out.push_back(direct);
                return;
            }
            if (call->getCallee()) {
                // A call through a pointer-to-member has a bound-member
                // expression as its callee. Its right operand is the
                // member-function pointer, so resolve immutable initializers
                // there just as for ordinary function pointers.
                if (const auto* pmf = dyn_cast<BinaryOperator>(call->getCallee()->IgnoreParens());
                    pmf && (pmf->getOpcode() == BO_PtrMemD ||
                            pmf->getOpcode() == BO_PtrMemI)) {
                    llvm::SmallPtrSet<const VarDecl*, 8> seen_vars;
                    llvm::SmallPtrSet<const FunctionDecl*, 4> seen_fns;
                    collect_static_fn_targets(pmf->getRHS(), ast_ctx, out, seen_vars, seen_fns, 0);
                    return;
                }
                llvm::SmallPtrSet<const VarDecl*, 8> seen_vars;
                llvm::SmallPtrSet<const FunctionDecl*, 4> seen_fns;
                collect_static_fn_targets(call->getCallee(), ast_ctx, out, seen_vars, seen_fns, 0);
            }
        }

        static bool eval_const_bool(const Expr* e, ASTContext& ast_ctx, bool& val) {
            return e && !e->isValueDependent() && !e->isTypeDependent() &&
                   e->EvaluateAsBooleanCondition(val, ast_ctx);
        }

        static bool is_provably_null_pointer(const Expr* e,
                                             ASTContext& ast_ctx,
                                             unsigned depth = 0) {
            if (!e || depth > 16) return false;
            e = e->IgnoreParens();
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                return is_provably_null_pointer(ewc->getSubExpr(), ast_ctx, depth + 1);
            }
            if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                return is_provably_null_pointer(mte->getSubExpr(), ast_ctx, depth + 1);
            }
            if (e->isNullPointerConstant(ast_ctx, Expr::NPC_ValueDependentIsNotNull) !=
                Expr::NPCK_NotNull) {
                return true;
            }
            if (const auto* ce = dyn_cast<CastExpr>(e)) {
                const CastKind ck = ce->getCastKind();
                if (ck == CK_NullToPointer) return true;
                if (ck == CK_BitCast || ck == CK_NoOp || ck == CK_DerivedToBase ||
                    ck == CK_UncheckedDerivedToBase || ck == CK_BaseToDerived) {
                    if (is_provably_null_pointer(ce->getSubExpr(), ast_ctx, depth + 1)) {
                        return true;
                    }
                }
            }
            if (!e->isTypeDependent() && !e->isValueDependent() && !e->HasSideEffects(ast_ctx) &&
                !e->getType().isNull() && e->getType()->isPointerType()) {
                Expr::EvalResult er;
                if (e->EvaluateAsRValue(er, ast_ctx) && er.Val.isNullPointer()) {
                    return true;
                }
            }
            return false;
        }

        bool TraverseConditionalOperator(ConditionalOperator* cond) {
            if (!cond) return true;
            if (!default_arg_anchor) {
                return RecursiveASTVisitor<CallCollector>::TraverseConditionalOperator(cond);
            }
            if (cond->getCond() && !TraverseStmt(cond->getCond())) return false;
            bool cond_val = false;
            if (eval_const_bool(cond->getCond(), ctx, cond_val)) {
                Expr* taken = cond_val ? cond->getTrueExpr() : cond->getFalseExpr();
                return !taken || TraverseStmt(taken);
            }
            if (cond->getTrueExpr() && !TraverseStmt(cond->getTrueExpr())) return false;
            return !cond->getFalseExpr() || TraverseStmt(cond->getFalseExpr());
        }

        bool TraverseBinaryConditionalOperator(BinaryConditionalOperator* bcond) {
            if (!bcond) return true;
            if (!default_arg_anchor) {
                return RecursiveASTVisitor<CallCollector>::TraverseBinaryConditionalOperator(bcond);
            }
            if (bcond->getCommon() && !TraverseStmt(bcond->getCommon())) return false;
            bool cond_val = false;
            if (eval_const_bool(bcond->getCommon(), ctx, cond_val) && cond_val) {
                return true;
            }
            return !bcond->getFalseExpr() || TraverseStmt(bcond->getFalseExpr());
        }

        bool TraverseBinaryOperator(BinaryOperator* bo) {
            if (!bo) return true;
            if (!default_arg_anchor ||
                (bo->getOpcode() != BO_LAnd && bo->getOpcode() != BO_LOr)) {
                return RecursiveASTVisitor<CallCollector>::TraverseBinaryOperator(bo);
            }
            if (bo->getLHS() && !TraverseStmt(bo->getLHS())) return false;
            bool lhs_val = false;
            if (eval_const_bool(bo->getLHS(), ctx, lhs_val) &&
                ((bo->getOpcode() == BO_LAnd && !lhs_val) ||
                 (bo->getOpcode() == BO_LOr && lhs_val))) {
                return true;
            }
            return !bo->getRHS() || TraverseStmt(bo->getRHS());
        }

        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* e) {
            if (!e) return true;
            if (e->getKind() == UETT_SizeOf || e->getKind() == UETT_AlignOf ||
                e->getKind() == UETT_PreferredAlignOf) {
                return true;
            }
            return RecursiveASTVisitor<CallCollector>::TraverseUnaryExprOrTypeTraitExpr(e);
        }

        bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
            if (!e || !e->isPotentiallyEvaluated()) return true;
            return RecursiveASTVisitor<CallCollector>::TraverseCXXTypeidExpr(e);
        }

        bool TraverseRequiresExpr(RequiresExpr*) { return true; }

        bool TraverseIfStmt(IfStmt* ifs) {
            if (!ifs) return true;
            Stmt* runtime_branch = nullptr;
            if (select_runtime_if_branch(ifs, ctx, runtime_branch)) {
                if (ifs->isConstexpr()) {
                    if (ifs->getInit() && !TraverseStmt(ifs->getInit())) return false;
                    if (ifs->getConditionVariableDeclStmt() &&
                        !TraverseStmt(ifs->getConditionVariableDeclStmt())) {
                        return false;
                    }
                }
                return TraverseStmt(runtime_branch);
            }
            return RecursiveASTVisitor<CallCollector>::TraverseIfStmt(ifs);
        }

        bool traverse_range_for_decl_stmt(Stmt* st) {
            if (!st) return true;
            if (auto* ds = dyn_cast<DeclStmt>(st)) {
                for (Decl* d : ds->decls()) {
                    if (auto* var = dyn_cast<VarDecl>(d); var && !TraverseVarDecl(var)) {
                        return false;
                    }
                }
                return true;
            }
            return TraverseStmt(st);
        }

        bool TraverseCXXForRangeStmt(CXXForRangeStmt* s) {
            if (!s) return true;
            if (s->getInit() && !TraverseStmt(s->getInit())) return false;
            if (!traverse_range_for_decl_stmt(s->getRangeStmt())) return false;
            if (!traverse_range_for_decl_stmt(s->getBeginStmt())) return false;
            if (!traverse_range_for_decl_stmt(s->getEndStmt())) return false;
            if (s->getCond() && !TraverseStmt(s->getCond())) return false;
            if (s->getInc() && !TraverseStmt(s->getInc())) return false;
            if (s->getLoopVarStmt() && !TraverseStmt(s->getLoopVarStmt())) return false;
            if (s->getBody() && !TraverseStmt(s->getBody())) return false;
            return true;
        }

        bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* dae) {
            if (!dae || !dae->getExpr()) return true;
            const ParmVarDecl* param = dae->getParam();
            if (param && !active_default_args.insert(param).second) return true;
            const SourceRange used_range =
                !default_arg_anchor && dae->getUsedLocation().isValid()
                    ? SourceRange(dae->getUsedLocation())
                    : fallback_range;
            llvm::SaveAndRestore<SourceRange> saved_range(fallback_range, used_range);
            llvm::SaveAndRestore<const Expr*> saved_anchor(
                default_arg_anchor, default_arg_anchor ? default_arg_anchor : dae);
            const bool ok = TraverseStmt(dae->getExpr());
            if (param) active_default_args.erase(param);
            return ok;
        }

        static const Stmt* find_throwing_anchor(ASTContext& ctx,
                                                const Stmt* s,
                                                unsigned depth = 0) {
            if (!s || depth > 16 || is_unevaluated_expr(s)) return nullptr;
            if (const auto* lam = dyn_cast<LambdaExpr>(s)) {
                for (const Expr* init : lam->capture_inits()) {
                    if (const Stmt* found = find_throwing_anchor(ctx, init, depth + 1)) {
                        return found;
                    }
                }
                return nullptr;
            }
            if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
                return default_expr_may_throw(ctx, die->getExpr(), depth + 1) ? die : nullptr;
            }
            if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
                return default_expr_may_throw(ctx, dae->getExpr(), depth + 1) ? dae : nullptr;
            }
            if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(s);
                bte && type_dtor_may_throw(ctx, bte->getType())) {
                return bte;
            }
            if (stmt_node_may_throw(ctx, s)) return s;
            if (const auto* ile = dyn_cast<InitListExpr>(s)) {
                const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                if (!sem) sem = ile;
                for (const Stmt* child : sem->inits()) {
                    if (const Stmt* found = find_throwing_anchor(ctx, child, depth + 1)) {
                        return found;
                    }
                }
                return find_throwing_anchor(ctx, sem->getArrayFiller(), depth + 1);
            }
            if (const auto* rbo = dyn_cast<CXXRewrittenBinaryOperator>(s)) {
                return find_throwing_anchor(ctx, rbo->getSemanticForm(), depth + 1);
            }
            for (const Stmt* child : s->children()) {
                if (const Stmt* found = find_throwing_anchor(ctx, child, depth + 1)) {
                    return found;
                }
            }
            return nullptr;
        }

        void emit_partial_agg_cleanups(QualType agg_ty,
                                       llvm::ArrayRef<Expr*> inits,
                                       Expr* array_filler,
                                       SourceRange fallback_sr) {
            if (!ctx.getLangOpts().CXXExceptions || agg_ty.isNull()) return;
            if (const CXXRecordDecl* rec = agg_ty->getAsCXXRecordDecl(); rec && rec->isUnion()) {
                return;
            }
            llvm::SmallVector<QualType, 8> built_types;
            llvm::SmallPtrSet<const CXXRecordDecl*, 8> seen_built;
            auto record_built_dtors = [&](const Expr* throw_init) {
                if (built_types.empty() || !throw_init) return;
                if (!default_expr_may_throw(ctx, throw_init, 0)) return;
                const Stmt* anchor = find_throwing_anchor(ctx, throw_init, 0);
                if (!anchor) return;
                const bool anchor_is_default =
                    isa<CXXDefaultInitExpr>(anchor) || isa<CXXDefaultArgExpr>(anchor);
                const SourceRange sr =
                    default_arg_anchor
                        ? fallback_range
                        : (throw_init->getSourceRange().isValid() ? throw_init->getSourceRange()
                                                                  : fallback_sr);
                if (anchor_is_default && !default_arg_anchor) {
                    const auto* def_expr = cast<Expr>(anchor);
                    const SourceLocation used =
                        isa<CXXDefaultInitExpr>(def_expr)
                            ? cast<CXXDefaultInitExpr>(def_expr)->getUsedLocation()
                            : cast<CXXDefaultArgExpr>(def_expr)->getUsedLocation();
                    llvm::SaveAndRestore<SourceRange> saved_range(
                        fallback_range, used.isValid() ? SourceRange(used) : sr);
                    llvm::SaveAndRestore<const Expr*> saved_anchor(default_arg_anchor, def_expr);
                    for (QualType bt : built_types) {
                        record_implicit_dtor(bt, fallback_range, /*always_live=*/in_ctor_init,
                                             /*anchor_var=*/nullptr, /*anchor_stmt=*/nullptr,
                                             /*anchor_field=*/nullptr, /*anchor_base_rec=*/nullptr,
                                             /*dynamic_dispatch=*/false);
                    }
                } else {
                    for (QualType bt : built_types) {
                        record_implicit_dtor(bt, sr, /*always_live=*/in_ctor_init,
                                             /*anchor_var=*/nullptr, anchor,
                                             /*anchor_field=*/nullptr, /*anchor_base_rec=*/nullptr,
                                             /*dynamic_dispatch=*/false);
                    }
                }
            };
            for (const Expr* init : inits) {
                if (!init) continue;
                record_built_dtors(init);
                const Expr* unwrapped = init->IgnoreParens();
                if (isa<CXXBindTemporaryExpr>(unwrapped)) {
                    // VisitCXXBindTemporaryExpr already records and unwinds this temporary.
                    continue;
                }
                const QualType sub_ty = init->getType();
                if (!sub_ty.isNull()) {
                    const QualType base_ty = ctx.getBaseElementType(sub_ty);
                    if (const CXXRecordDecl* srd = base_ty->getAsCXXRecordDecl();
                        srd && srd->isCompleteDefinition() && !srd->hasTrivialDestructor()) {
                        const auto* scanon = cast<CXXRecordDecl>(srd->getCanonicalDecl());
                        if (seen_built.insert(scanon).second) {
                            built_types.push_back(sub_ty);
                        }
                    }
                }
            }
            if (array_filler) {
                if (!built_types.empty()) {
                    record_built_dtors(array_filler);
                } else if (const auto* cat = ctx.getAsConstantArrayType(agg_ty);
                           cat && cat->getLimitedSize() > inits.size() + 1) {
                    const QualType elem_ty = cat->getElementType();
                    const QualType base_ty = ctx.getBaseElementType(elem_ty);
                    if (const CXXRecordDecl* srd = base_ty->getAsCXXRecordDecl();
                        srd && srd->isCompleteDefinition() && !srd->hasTrivialDestructor()) {
                        built_types.push_back(elem_ty);
                        record_built_dtors(array_filler);
                    }
                }
            }
        }

        void mark_array_new_covered_inits(const Expr* e, unsigned depth = 0) {
            if (!e || depth > 16) return;
            e = e->IgnoreParens();
            const auto* ile = dyn_cast<InitListExpr>(e);
            if (!ile) return;
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            const InitListExpr* syn = ile->isSemanticForm() ? ile->getSyntacticForm() : ile;
            bool newly_added = array_new_covered_inits.insert(ile).second;
            if (sem) newly_added = array_new_covered_inits.insert(sem).second || newly_added;
            if (syn) newly_added = array_new_covered_inits.insert(syn).second || newly_added;
            if (!newly_added) return;
            if (!sem) sem = ile;
            if (sem->getType().isNull() || !sem->getType()->isArrayType()) return;
            auto walk_children = [&](const InitListExpr* list) {
                for (const Expr* child : list->inits()) {
                    if (!child) continue;
                    const Expr* unwrapped = child->IgnoreParens();
                    if (const auto* child_ile = dyn_cast<InitListExpr>(unwrapped);
                        child_ile && !child_ile->getType().isNull() &&
                        child_ile->getType()->isArrayType()) {
                        mark_array_new_covered_inits(child_ile, depth + 1);
                    }
                }
            };
            walk_children(sem);
            if (syn && syn != sem) walk_children(syn);
            if (const Expr* filler = sem->getArrayFiller()) {
                const Expr* unwrapped = filler->IgnoreParens();
                if (const auto* child_ile = dyn_cast<InitListExpr>(unwrapped);
                    child_ile && !child_ile->getType().isNull() &&
                    child_ile->getType()->isArrayType()) {
                    mark_array_new_covered_inits(child_ile, depth + 1);
                }
            }
        }

        bool TraverseCXXNewExpr(CXXNewExpr* ne) {
            if (ne && ne->isArray() && array_new_partial_dtor_may_run(ctx, ne)) {
                mark_array_new_covered_inits(ne->getInitializer());
            }
            return RecursiveASTVisitor<CallCollector>::TraverseCXXNewExpr(ne);
        }

        bool TraverseInitListExpr(InitListExpr* ile) {
            if (!ile) return true;
            // RecursiveASTVisitor traverses the syntactic form, which omits
            // synthesized CXXDefaultInitExprs; walk the semantic form instead.
            InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) sem = ile;
            for (Stmt* child : sem->inits()) {
                if (child && !TraverseStmt(child)) return false;
            }
            if (Expr* filler = sem->getArrayFiller()) {
                if (!TraverseStmt(filler)) return false;
            }
            if (array_new_covered_inits.count(ile) == 0 &&
                array_new_covered_inits.count(sem) == 0) {
                emit_partial_agg_cleanups(sem->getType(), sem->inits(), sem->getArrayFiller(),
                                          ile->getSourceRange());
            }
            return true;
        }

        bool TraverseCXXParenListInitExpr(CXXParenListInitExpr* ple) {
            if (!ple) return true;
            for (Expr* child : ple->getInitExprs()) {
                if (child && !TraverseStmt(child)) return false;
            }
            if (Expr* filler = ple->getArrayFiller()) {
                if (!TraverseStmt(filler)) return false;
            }
            emit_partial_agg_cleanups(ple->getType(), ple->getInitExprs(), ple->getArrayFiller(),
                                      ple->getSourceRange());
            return true;
        }

        bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
            if (!die || !die->getExpr()) return true;
            const FieldDecl* field = die->getField();
            if (field && !active_default_inits.insert(field).second) return true;
            const SourceRange used_range =
                !default_arg_anchor && die->getUsedLocation().isValid()
                    ? SourceRange(die->getUsedLocation())
                    : fallback_range;
            llvm::SaveAndRestore<SourceRange> saved_range(fallback_range, used_range);
            llvm::SaveAndRestore<const Expr*> saved_anchor(
                default_arg_anchor, default_arg_anchor ? default_arg_anchor : die);
            const bool ok = TraverseStmt(die->getExpr());
            if (field) active_default_inits.erase(field);
            return ok;
        }

        static int score_special_member_param(QualType cand_param_ty,
                                              bool src_is_rvalue,
                                              bool src_is_const,
                                              bool src_is_volatile) {
            if (cand_param_ty.isNull()) return -1;
            const QualType cp = cand_param_ty.getCanonicalType();
            if (cp->isLValueReferenceType()) {
                const QualType ci = cp.getNonReferenceType();
                if (src_is_const && !ci.isConstQualified()) return -1;
                if (src_is_volatile && !ci.isVolatileQualified()) return -1;
                if (src_is_rvalue && (!ci.isConstQualified() || ci.isVolatileQualified())) {
                    return -1;
                }
                if (!src_is_rvalue) {
                    const bool exact_c = (ci.isConstQualified() == src_is_const);
                    const bool exact_v = (ci.isVolatileQualified() == src_is_volatile);
                    if (exact_c && exact_v) return 50;
                    if (exact_c) return 40;
                    if (exact_v) return 35;
                    return 30;
                }
                return 20;
            }
            if (cp->isRValueReferenceType()) {
                if (!src_is_rvalue) return -1;
                const QualType ci = cp.getNonReferenceType();
                if (src_is_const && !ci.isConstQualified()) return -1;
                if (src_is_volatile && !ci.isVolatileQualified()) return -1;
                const bool exact_c = (ci.isConstQualified() == src_is_const);
                const bool exact_v = (ci.isVolatileQualified() == src_is_volatile);
                if (exact_c && exact_v) return 50;
                if (exact_c) return 40;
                if (exact_v) return 35;
                return 30;
            }
            // By-value parameter (e.g. operator=(M)).
            return 10;
        }

        static const CXXMethodDecl* find_special_assign(const CXXRecordDecl* rec,
                                                        const CXXMethodDecl* kind_assign,
                                                        bool field_is_mutable = false) {
            if (!rec || !rec->isCompleteDefinition() || !kind_assign ||
                kind_assign->getNumParams() < 1) {
                return nullptr;
            }
            const QualType src_param = kind_assign->getParamDecl(0)->getType().getCanonicalType();
            const bool src_is_rvalue = src_param->isRValueReferenceType();
            const QualType src_inner = src_param.getNonReferenceType();
            const bool src_is_const = src_inner.isConstQualified() && !field_is_mutable;
            const bool src_is_volatile = src_inner.isVolatileQualified();
            const CXXMethodDecl* best = nullptr;
            int best_score = -1;
            for (const CXXMethodDecl* cand : rec->methods()) {
                if (!cand || cand->isDeleted() || cand->getRefQualifier() == RQ_RValue) continue;
                if (cand->getOverloadedOperator() != OO_Equal || cand->getNumParams() < 1 ||
                    cand->getMinRequiredArguments() > 1) {
                    continue;
                }
                const QualType cp = cand->getParamDecl(0)->getType().getCanonicalType();
                const bool by_val_self =
                    !cp->isReferenceType() &&
                    cp.getUnqualifiedType()->getAsCXXRecordDecl() == rec;
                if (!cand->isCopyAssignmentOperator() && !cand->isMoveAssignmentOperator() &&
                    !by_val_self) {
                    continue;
                }
                int score =
                    score_special_member_param(cp, src_is_rvalue, src_is_const, src_is_volatile);
                if (score < 0) continue;
                if (cand->isVolatile() != kind_assign->isVolatile()) score -= 5;
                if (score > best_score) {
                    best_score = score;
                    best = cand;
                }
            }
            return best;
        }

        void emit_implicit_assign_edge(unsigned callee_idx,
                                       const Expr* anchor_expr,
                                       SourceRange range) {
            CallEdge e;
            e.u = caller_idx;
            e.v = callee_idx;
            e.call_expr = default_arg_anchor ? default_arg_anchor : anchor_expr;
            e.in_ctor_init = in_ctor_init;
            e.is_implicit_ctor = true;
            e.is_implicit_assign = true;
            e.is_default_arg = (default_arg_anchor != nullptr);
            e.implicit_range = default_arg_anchor ? fallback_range : range;
            edges.push_back(std::move(e));
        }

        void expand_defaulted_assign(const CXXMethodDecl* md,
                                     const Expr* anchor_expr,
                                     SourceRange range,
                                     llvm::SmallPtrSetImpl<const CXXMethodDecl*>& visited,
                                     unsigned depth) {
            if (!md || depth > 16) return;
            const auto* canon = cast<CXXMethodDecl>(md->getCanonicalDecl());
            if (!visited.insert(canon).second) return;
            const FunctionDecl* def = nullptr;
            if (md->hasBody(def) && def && def->getBody()) {
                struct DefaultedAssignBodyScanner
                    : public RecursiveASTVisitor<DefaultedAssignBodyScanner> {
                    CallCollector& owner;
                    const Expr* anchor_expr;
                    SourceRange range;
                    llvm::SmallPtrSetImpl<const CXXMethodDecl*>& visited;
                    unsigned depth;

                    DefaultedAssignBodyScanner(CallCollector& owner,
                                               const Expr* anchor_expr,
                                               SourceRange range,
                                               llvm::SmallPtrSetImpl<const CXXMethodDecl*>& visited,
                                               unsigned depth)
                        : owner(owner),
                          anchor_expr(anchor_expr),
                          range(range),
                          visited(visited),
                          depth(depth) {}

                    bool TraverseFunctionDecl(FunctionDecl*) { return true; }
                    bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
                    bool TraverseLambdaExpr(LambdaExpr*) { return true; }
                    bool TraverseBlockDecl(BlockDecl*) { return true; }
                    bool TraverseTypeLoc(TypeLoc, bool = true) { return true; }
                    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
                    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* e) {
                        if (!e) return true;
                        if (e->getKind() == UETT_SizeOf || e->getKind() == UETT_AlignOf ||
                            e->getKind() == UETT_PreferredAlignOf) {
                            return true;
                        }
                        return RecursiveASTVisitor<DefaultedAssignBodyScanner>::
                            TraverseUnaryExprOrTypeTraitExpr(e);
                    }
                    bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
                        if (!e || !e->isPotentiallyEvaluated()) return true;
                        return RecursiveASTVisitor<DefaultedAssignBodyScanner>::
                            TraverseCXXTypeidExpr(e);
                    }
                    bool TraverseRequiresExpr(RequiresExpr*) { return true; }

                    bool VisitCallExpr(CallExpr* call) {
                        if (!call) return true;
                        llvm::SmallVector<const FunctionDecl*, 4> callees;
                        CallCollector::resolve_call_targets(call, owner.ctx, callees);
                        for (const FunctionDecl* callee : callees) {
                            auto it = owner.func_index.find(callee->getCanonicalDecl());
                            if (it != owner.func_index.end()) {
                                owner.emit_implicit_assign_edge(it->second, anchor_expr, range);
                            } else if (const auto* cmd = dyn_cast<CXXMethodDecl>(callee);
                                       cmd && cmd->isDefaulted() && !cmd->isDeleted() &&
                                       !cmd->isTrivial() &&
                                       (cmd->isCopyAssignmentOperator() ||
                                        cmd->isMoveAssignmentOperator())) {
                                owner.expand_defaulted_assign(cmd, anchor_expr, range, visited,
                                                              depth + 1);
                            }
                        }
                        return true;
                    }

                    bool VisitCXXConstructExpr(CXXConstructExpr* ce) {
                        const CXXConstructorDecl* ctor = ce ? ce->getConstructor() : nullptr;
                        if (!ctor) return true;
                        auto it = owner.func_index.find(ctor->getCanonicalDecl());
                        if (it != owner.func_index.end()) {
                            owner.emit_implicit_assign_edge(it->second, anchor_expr, range);
                        }
                        return true;
                    }
                };
                DefaultedAssignBodyScanner scanner(*this, anchor_expr, range, visited, depth);
                scanner.TraverseStmt(def->getBody());
                return;
            }
            const CXXRecordDecl* rec = md->getParent();
            if (!rec || !rec->isCompleteDefinition()) return;

            for (const auto& base : rec->bases()) {
                const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl();
                if (const CXXMethodDecl* bassign = find_special_assign(brec, md)) {
                    auto it = func_index.find(bassign->getCanonicalDecl());
                    if (it != func_index.end()) {
                        emit_implicit_assign_edge(it->second, anchor_expr, range);
                    } else if (bassign->isDefaulted() && !bassign->isTrivial()) {
                        expand_defaulted_assign(bassign, anchor_expr, range, visited, depth + 1);
                    }
                }
            }
            for (const FieldDecl* field : rec->fields()) {
                if (field->isUnnamedBitField()) continue;
                const QualType bt =
                    ctx.getBaseElementType(field->getType()).getCanonicalType().getUnqualifiedType();
                if (bt->isDependentType() || bt->isIncompleteType() || bt->isPointerType() ||
                    bt->isReferenceType()) {
                    continue;
                }
                const CXXRecordDecl* frec = bt->getAsCXXRecordDecl();
                if (const CXXMethodDecl* fassign =
                        find_special_assign(frec, md, field->isMutable())) {
                    auto it = func_index.find(fassign->getCanonicalDecl());
                    if (it != func_index.end()) {
                        emit_implicit_assign_edge(it->second, anchor_expr, range);
                    } else if (fassign->isDefaulted() && !fassign->isTrivial()) {
                        expand_defaulted_assign(fassign, anchor_expr, range, visited, depth + 1);
                    }
                }
            }
        }

        bool VisitCallExpr(CallExpr* call) {
            if (!call) return true;
            llvm::SmallVector<const FunctionDecl*, 4> callees;
            resolve_call_targets(call, ctx, callees);
            for (const FunctionDecl* callee : callees) {
                if (const auto* md = dyn_cast<CXXMethodDecl>(callee);
                    md && is_dynamically_dispatched_call(call, md)) {
                    if (const CXXRecordDecl* cdtor_target =
                            get_cdtor_dispatch_record(call, md, cdtor_canon)) {
                        const CXXMethodDecl* target = resolve_cdtor_method(md, cdtor_target);
                        auto tit = func_index.find(target->getCanonicalDecl());
                        if (tit != func_index.end()) {
                            emit_call_edge(tit->second, call);
                        } else if (const auto* dtor = dyn_cast<CXXDestructorDecl>(target);
                                   dtor && dtor->isDefaulted() && !dtor->isDeleted() &&
                                   !dtor->isTrivial()) {
                            const CXXRecordDecl* rec = dtor->getParent();
                            if (rec && rec->isCompleteDefinition() && !rec->isUnion()) {
                                const SourceRange range =
                                    default_arg_anchor
                                        ? fallback_range
                                        : ((in_ctor_init && call->getBeginLoc().isInvalid())
                                               ? fallback_range
                                               : call->getSourceRange());
                                llvm::SmallPtrSet<const CXXRecordDecl*, 16> visited;
                                record_defaulted_dtor_members(rec, range,
                                                              /*always_live=*/in_ctor_init,
                                                              /*anchor_var=*/nullptr, call,
                                                              /*anchor_field=*/nullptr,
                                                              /*anchor_base_rec=*/nullptr, visited,
                                                              0);
                            }
                        }
                        continue;
                    }
                }
                auto it = func_index.find(callee->getCanonicalDecl());
                if (it != func_index.end()) {
                    emit_call_edge(it->second, call);
                } else if (const auto* dtor = dyn_cast<CXXDestructorDecl>(callee);
                           dtor && dtor->isDefaulted() && !dtor->isDeleted() &&
                           !dtor->isTrivial()) {
                    const CXXRecordDecl* rec = dtor->getParent();
                    if (rec && rec->isCompleteDefinition() && !rec->isUnion()) {
                        const SourceRange range =
                            default_arg_anchor
                                ? fallback_range
                                : ((in_ctor_init && call->getBeginLoc().isInvalid())
                                       ? fallback_range
                                       : call->getSourceRange());
                        llvm::SmallPtrSet<const CXXRecordDecl*, 16> visited;
                        record_defaulted_dtor_members(rec, range, /*always_live=*/in_ctor_init,
                                                      /*anchor_var=*/nullptr, call,
                                                      /*anchor_field=*/nullptr,
                                                      /*anchor_base_rec=*/nullptr, visited, 0);
                    }
                } else if (const auto* md = dyn_cast<CXXMethodDecl>(callee);
                           md && md->isDefaulted() && !md->isDeleted() && !md->isTrivial() &&
                           (md->isCopyAssignmentOperator() || md->isMoveAssignmentOperator())) {
                    const SourceRange range =
                        default_arg_anchor
                            ? fallback_range
                            : ((in_ctor_init && call->getBeginLoc().isInvalid())
                                   ? fallback_range
                                   : call->getSourceRange());
                    llvm::SmallPtrSet<const CXXMethodDecl*, 16> visited;
                    expand_defaulted_assign(md, call, range, visited, 0);
                }
                if (const auto* md = dyn_cast<CXXMethodDecl>(callee);
                    md && is_dynamically_dispatched_call(call, md)) {
                    const CXXRecordDecl* recv_rec = get_receiver_record(call, md);
                    emit_virtual_overrides(md, recv_rec,
                                           [&](unsigned ov_idx) { emit_call_edge(ov_idx, call); });
                    if (isa<CXXDestructorDecl>(md) && recv_rec) {
                        const auto* recv_canon = cast<CXXRecordDecl>(recv_rec->getCanonicalDecl());
                        if (auto dit = virtual_dtor_overrides.find(recv_canon);
                            dit != virtual_dtor_overrides.end()) {
                            const SourceRange range =
                                default_arg_anchor
                                    ? fallback_range
                                    : ((in_ctor_init && call->getBeginLoc().isInvalid())
                                           ? fallback_range
                                           : call->getSourceRange());
                            for (const CXXRecordDecl* drec : dit->second) {
                                llvm::SmallPtrSet<const CXXRecordDecl*, 16> dvisited;
                                dvisited.insert(recv_rec);
                                record_defaulted_dtor_members(drec, range,
                                                              /*always_live=*/in_ctor_init,
                                                              /*anchor_var=*/nullptr, call,
                                                              /*anchor_field=*/nullptr,
                                                              /*anchor_base_rec=*/nullptr, dvisited,
                                                              1);
                            }
                        }
                    }
                }
            }
            return true;
        }

        static const CXXConstructorDecl* find_special_ctor(const CXXRecordDecl* rec,
                                                           const CXXConstructorDecl* kind_ctor) {
            if (!rec || !rec->isCompleteDefinition() || !kind_ctor) return nullptr;
            for (const CXXConstructorDecl* cand : rec->ctors()) {
                if (!cand || cand->isDeleted()) continue;
                if (kind_ctor->isDefaultConstructor() && cand->isDefaultConstructor()) return cand;
                if (kind_ctor->isCopyConstructor() && cand->isCopyConstructor()) return cand;
                if (kind_ctor->isMoveConstructor() && cand->isMoveConstructor()) return cand;
            }
            return nullptr;
        }

        void emit_implicit_ctor_edge(unsigned callee_idx,
                                     const Expr* anchor_expr,
                                     SourceRange range) {
            CallEdge e;
            e.u = caller_idx;
            e.v = callee_idx;
            e.call_expr = default_arg_anchor ? default_arg_anchor : anchor_expr;
            e.in_ctor_init = in_ctor_init;
            e.is_implicit_ctor = true;
            e.is_default_arg = (default_arg_anchor != nullptr);
            e.implicit_range = default_arg_anchor ? fallback_range : range;
            edges.push_back(std::move(e));
        }

        void expand_in_class_init(Expr* init,
                                  const Expr* anchor_expr,
                                  SourceRange range,
                                  const CXXRecordDecl* init_cdtor_canon,
                                  llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& visited,
                                  unsigned depth) {
            if (!init || depth > 16) return;
            struct InitScanner : public RecursiveASTVisitor<InitScanner> {
                CallCollector& owner;
                const Expr* anchor_expr;
                SourceRange range;
                const CXXRecordDecl* init_cdtor_canon;
                llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& visited;
                unsigned depth;

                InitScanner(CallCollector& owner,
                            const Expr* anchor_expr,
                            SourceRange range,
                            const CXXRecordDecl* init_cdtor_canon,
                            llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& visited,
                            unsigned depth)
                    : owner(owner),
                      anchor_expr(anchor_expr),
                      range(range),
                      init_cdtor_canon(init_cdtor_canon),
                      visited(visited),
                      depth(depth) {}

                bool TraverseFunctionDecl(FunctionDecl*) { return true; }
                bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
                bool TraverseLambdaExpr(LambdaExpr* lam) {
                    if (!lam) return true;
                    for (Expr* cap_init : lam->capture_inits()) {
                        if (cap_init && !TraverseStmt(cap_init)) return false;
                    }
                    return true;
                }
                bool TraverseBlockDecl(BlockDecl*) { return true; }
                bool TraverseTypeLoc(TypeLoc, bool = true) { return true; }
                bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
                bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* e) {
                    if (!e) return true;
                    if (e->getKind() == UETT_SizeOf || e->getKind() == UETT_AlignOf ||
                        e->getKind() == UETT_PreferredAlignOf) {
                        return true;
                    }
                    return RecursiveASTVisitor<InitScanner>::TraverseUnaryExprOrTypeTraitExpr(e);
                }
                bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
                    if (!e || !e->isPotentiallyEvaluated()) return true;
                    return RecursiveASTVisitor<InitScanner>::TraverseCXXTypeidExpr(e);
                }
                bool TraverseRequiresExpr(RequiresExpr*) { return true; }
                bool TraverseCXXRewrittenBinaryOperator(CXXRewrittenBinaryOperator* rbo) {
                    return !rbo || TraverseStmt(rbo->getSemanticForm());
                }
                bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* dae) {
                    if (!dae || !dae->getExpr()) return true;
                    const ParmVarDecl* param = dae->getParam();
                    if (param && !owner.active_default_args.insert(param).second) return true;
                    const bool ok = TraverseStmt(dae->getExpr());
                    if (param) owner.active_default_args.erase(param);
                    return ok;
                }
                bool TraverseInitListExpr(InitListExpr* ile) {
                    if (!ile) return true;
                    InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                    if (!sem) sem = ile;
                    for (Stmt* child : sem->inits()) {
                        if (child && !TraverseStmt(child)) return false;
                    }
                    if (Expr* filler = sem->getArrayFiller()) {
                        if (!TraverseStmt(filler)) return false;
                    }
                    return true;
                }
                bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
                    if (!die || !die->getExpr()) return true;
                    const FieldDecl* field = die->getField();
                    if (field && !owner.active_default_inits.insert(field).second) return true;
                    const bool ok = TraverseStmt(die->getExpr());
                    if (field) owner.active_default_inits.erase(field);
                    return ok;
                }
                bool TraverseConditionalOperator(ConditionalOperator* cond) {
                    if (!cond) return true;
                    if (cond->getCond() && !TraverseStmt(cond->getCond())) return false;
                    bool cond_val = false;
                    if (CallCollector::eval_const_bool(cond->getCond(), owner.ctx, cond_val)) {
                        Expr* taken = cond_val ? cond->getTrueExpr() : cond->getFalseExpr();
                        return !taken || TraverseStmt(taken);
                    }
                    if (cond->getTrueExpr() && !TraverseStmt(cond->getTrueExpr())) return false;
                    return !cond->getFalseExpr() || TraverseStmt(cond->getFalseExpr());
                }
                bool TraverseBinaryConditionalOperator(BinaryConditionalOperator* bcond) {
                    if (!bcond) return true;
                    if (bcond->getCommon() && !TraverseStmt(bcond->getCommon())) return false;
                    bool cond_val = false;
                    if (CallCollector::eval_const_bool(bcond->getCommon(), owner.ctx, cond_val) &&
                        cond_val) {
                        return true;
                    }
                    return !bcond->getFalseExpr() || TraverseStmt(bcond->getFalseExpr());
                }
                bool TraverseBinaryOperator(BinaryOperator* bo) {
                    if (!bo) return true;
                    if (bo->getOpcode() != BO_LAnd && bo->getOpcode() != BO_LOr) {
                        return RecursiveASTVisitor<InitScanner>::TraverseBinaryOperator(bo);
                    }
                    if (bo->getLHS() && !TraverseStmt(bo->getLHS())) return false;
                    bool lhs_val = false;
                    if (CallCollector::eval_const_bool(bo->getLHS(), owner.ctx, lhs_val) &&
                        ((bo->getOpcode() == BO_LAnd && !lhs_val) ||
                         (bo->getOpcode() == BO_LOr && lhs_val))) {
                        return true;
                    }
                    return !bo->getRHS() || TraverseStmt(bo->getRHS());
                }

                bool VisitCallExpr(CallExpr* call) {
                    if (!call) return true;
                    llvm::SmallVector<const FunctionDecl*, 4> callees;
                    CallCollector::resolve_call_targets(call, owner.ctx, callees);
                    for (const FunctionDecl* callee : callees) {
                        if (const auto* md = dyn_cast<CXXMethodDecl>(callee);
                            md && CallCollector::is_dynamically_dispatched_call(call, md)) {
                            if (const CXXRecordDecl* cdtor_target =
                                    CallCollector::get_cdtor_dispatch_record(call, md,
                                                                             init_cdtor_canon)) {
                                const CXXMethodDecl* target =
                                    CallCollector::resolve_cdtor_method(md, cdtor_target);
                                auto tit = owner.func_index.find(target->getCanonicalDecl());
                                if (tit != owner.func_index.end()) {
                                    owner.emit_implicit_ctor_edge(tit->second, anchor_expr, range);
                                } else if (const auto* dtor = dyn_cast<CXXDestructorDecl>(target);
                                           dtor && dtor->isDefaulted() && !dtor->isDeleted() &&
                                           !dtor->isTrivial()) {
                                    const CXXRecordDecl* rec = dtor->getParent();
                                    if (rec && rec->isCompleteDefinition() && !rec->isUnion()) {
                                        llvm::SmallPtrSet<const CXXRecordDecl*, 16> seen_recs;
                                        emit_defaulted_dtor_members(rec, seen_recs, 0);
                                    }
                                }
                                continue;
                            }
                        }
                        auto it = owner.func_index.find(callee->getCanonicalDecl());
                        if (it != owner.func_index.end()) {
                            owner.emit_implicit_ctor_edge(it->second, anchor_expr, range);
                        } else if (const auto* dtor = dyn_cast<CXXDestructorDecl>(callee);
                                   dtor && dtor->isDefaulted() && !dtor->isDeleted() &&
                                   !dtor->isTrivial()) {
                            const CXXRecordDecl* rec = dtor->getParent();
                            if (rec && rec->isCompleteDefinition() && !rec->isUnion()) {
                                llvm::SmallPtrSet<const CXXRecordDecl*, 16> seen_recs;
                                emit_defaulted_dtor_members(rec, seen_recs, 0);
                            }
                        } else if (const auto* md = dyn_cast<CXXMethodDecl>(callee);
                                   md && md->isDefaulted() && !md->isDeleted() &&
                                   !md->isTrivial() &&
                                   (md->isCopyAssignmentOperator() ||
                                    md->isMoveAssignmentOperator())) {
                            llvm::SmallPtrSet<const CXXMethodDecl*, 16> assign_visited;
                            owner.expand_defaulted_assign(md, anchor_expr, range, assign_visited,
                                                          0);
                        }
                        if (const auto* md = dyn_cast<CXXMethodDecl>(callee);
                            md && CallCollector::is_dynamically_dispatched_call(call, md)) {
                            const CXXRecordDecl* recv_rec =
                                CallCollector::get_receiver_record(call, md);
                            owner.emit_virtual_overrides(
                                md, recv_rec,
                                [&](unsigned ov_idx) {
                                    owner.emit_implicit_ctor_edge(ov_idx, anchor_expr, range);
                                });
                            if (isa<CXXDestructorDecl>(md) && recv_rec) {
                                const auto* recv_canon =
                                    cast<CXXRecordDecl>(recv_rec->getCanonicalDecl());
                                if (auto dit = owner.virtual_dtor_overrides.find(recv_canon);
                                    dit != owner.virtual_dtor_overrides.end()) {
                                    for (const CXXRecordDecl* drec : dit->second) {
                                        llvm::SmallPtrSet<const CXXRecordDecl*, 16> dseen;
                                        dseen.insert(recv_rec);
                                        emit_defaulted_dtor_members(drec, dseen, 1);
                                    }
                                }
                            }
                        }
                    }
                    return true;
                }

                bool VisitCXXConstructExpr(CXXConstructExpr* ce) {
                    const CXXConstructorDecl* c = ce ? ce->getConstructor() : nullptr;
                    if (!c) return true;
                    if (c->isInheritingConstructor()) {
                        const CXXConstructorDecl* base_ctor =
                            c->getInheritedConstructor().getConstructor();
                        auto base_it = base_ctor
                                           ? owner.func_index.find(base_ctor->getCanonicalDecl())
                                           : owner.func_index.end();
                        if (base_it != owner.func_index.end()) {
                            owner.emit_implicit_ctor_edge(base_it->second, anchor_expr, range);
                        }
                        // An inherited constructor also initializes members declared by
                        // the derived class. Those synthesized initializers are not part
                        // of the underlying base constructor's body.
                        for (const CXXCtorInitializer* init : c->inits()) {
                            if (init && init->isMemberInitializer() && init->getInit()) {
                                owner.expand_in_class_init(init->getInit(), anchor_expr, range,
                                                           cast<CXXRecordDecl>(c->getParent()
                                                               ->getCanonicalDecl()),
                                                           visited, depth + 1);
                            }
                        }
                    }
                    auto it = owner.func_index.find(c->getCanonicalDecl());
                    if (it != owner.func_index.end()) {
                        owner.emit_implicit_ctor_edge(it->second, anchor_expr, range);
                        return true;
                    }
                    if (c->isDefaulted() && !c->isTrivial() && !c->isDeleted()) {
                        owner.expand_defaulted_ctor(c, anchor_expr, range, visited, depth + 1);
                    }
                    return true;
                }

                bool VisitCXXInheritedCtorInitExpr(CXXInheritedCtorInitExpr* init) {
                    const CXXConstructorDecl* c = init ? init->getConstructor() : nullptr;
                    if (!c) return true;
                    auto it = owner.func_index.find(c->getCanonicalDecl());
                    if (it != owner.func_index.end()) {
                        owner.emit_implicit_ctor_edge(it->second, anchor_expr, range);
                    }
                    return true;
                }

                void emit_defaulted_dtor_members(
                    const CXXRecordDecl* rec,
                    llvm::SmallPtrSetImpl<const CXXRecordDecl*>& seen_recs,
                    unsigned dtor_depth) {
                    if (!rec || rec->isUnion() || !seen_recs.insert(rec).second) return;
                    for (const auto& base : rec->bases()) {
                        emit_temp_dtor_edges(base.getType(), seen_recs, dtor_depth + 1);
                    }
                    for (const FieldDecl* field : rec->fields()) {
                        if (field->isUnnamedBitField()) continue;
                        emit_temp_dtor_edges(field->getType(), seen_recs, dtor_depth + 1);
                    }
                }

                void emit_temp_dtor_edges(QualType type,
                                          llvm::SmallPtrSetImpl<const CXXRecordDecl*>& seen_recs,
                                          unsigned dtor_depth,
                                          bool dynamic_dispatch = false) {
                    if (type.isNull() || dtor_depth > 16) return;
                    type = owner.ctx.getBaseElementType(type)
                               .getCanonicalType()
                               .getUnqualifiedType();
                    if (type->isDependentType() || type->isIncompleteType() ||
                        type->isPointerType() || type->isReferenceType()) {
                        return;
                    }
                    const CXXRecordDecl* rec = type->getAsCXXRecordDecl();
                    if (!rec || !rec->isCompleteDefinition() || rec->hasTrivialDestructor()) {
                        return;
                    }
                    if (const CXXDestructorDecl* dtor = rec->getDestructor()) {
                        auto it = owner.func_index.find(dtor->getCanonicalDecl());
                        if (it != owner.func_index.end()) {
                            owner.emit_implicit_ctor_edge(it->second, anchor_expr, range);
                        }
                        if (dynamic_dispatch && dtor->isVirtual() && !rec->isEffectivelyFinal()) {
                            owner.emit_virtual_overrides(dtor, rec, [&](unsigned ov_idx) {
                                owner.emit_implicit_ctor_edge(ov_idx, anchor_expr, range);
                            });
                            const auto* rec_canon = cast<CXXRecordDecl>(rec->getCanonicalDecl());
                            if (auto dit = owner.virtual_dtor_overrides.find(rec_canon);
                                dit != owner.virtual_dtor_overrides.end()) {
                                for (const CXXRecordDecl* drec : dit->second) {
                                    llvm::SmallPtrSet<const CXXRecordDecl*, 16> dseen;
                                    dseen.insert(rec);
                                    emit_defaulted_dtor_members(drec, dseen, dtor_depth + 1);
                                }
                            }
                        }
                        if (it != owner.func_index.end()) {
                            return;
                        }
                    }
                    emit_defaulted_dtor_members(rec, seen_recs, dtor_depth);
                }

                bool VisitCXXBindTemporaryExpr(CXXBindTemporaryExpr* temp) {
                    if (!temp || !temp->getTemporary()) return true;
                    llvm::SmallPtrSet<const CXXRecordDecl*, 16> seen_recs;
                    emit_temp_dtor_edges(temp->getType(), seen_recs, 0);
                    return true;
                }

                bool VisitCXXDeleteExpr(CXXDeleteExpr* del) {
                    if (!del) return true;
                    if (!CallCollector::is_provably_null_pointer(del->getArgument(), owner.ctx)) {
                        llvm::SmallPtrSet<const CXXRecordDecl*, 16> seen_recs;
                        emit_temp_dtor_edges(del->getDestroyedType(), seen_recs, 0,
                                             /*dynamic_dispatch=*/true);
                        owner.for_each_virtual_delete_operator(
                            del, [&](const FunctionDecl* op_del) {
                                auto it = owner.func_index.find(op_del->getCanonicalDecl());
                                if (it != owner.func_index.end()) {
                                    owner.emit_implicit_ctor_edge(it->second, anchor_expr, range);
                                }
                            });
                    }
                    if (del->getOperatorDelete()) {
                        auto it =
                            owner.func_index.find(del->getOperatorDelete()->getCanonicalDecl());
                        if (it != owner.func_index.end()) {
                            owner.emit_implicit_ctor_edge(it->second, anchor_expr, range);
                        }
                    }
                    return true;
                }

                bool VisitCXXNewExpr(CXXNewExpr* ne) {
                    if (!ne) return true;
                    if (CallCollector::array_new_partial_dtor_may_run(owner.ctx, ne)) {
                        llvm::SmallPtrSet<const CXXRecordDecl*, 16> seen_recs;
                        emit_temp_dtor_edges(owner.ctx.getBaseElementType(ne->getAllocatedType()),
                                             seen_recs, 0, /*dynamic_dispatch=*/false);
                    }
                    if (ne->getOperatorNew()) {
                        auto it = owner.func_index.find(ne->getOperatorNew()->getCanonicalDecl());
                        if (it != owner.func_index.end()) {
                            owner.emit_implicit_ctor_edge(it->second, anchor_expr, range);
                        }
                    }
                    if (CallCollector::new_init_may_throw(owner.ctx, ne) &&
                        ne->getOperatorDelete()) {
                        auto it =
                            owner.func_index.find(ne->getOperatorDelete()->getCanonicalDecl());
                        if (it != owner.func_index.end()) {
                            owner.emit_implicit_ctor_edge(it->second, anchor_expr, range);
                        }
                    }
                    return true;
                }
            };
            InitScanner scanner(*this, anchor_expr, range, init_cdtor_canon, visited, depth);
            scanner.TraverseStmt(init);
        }

        static bool ctor_decl_may_throw(const CXXConstructorDecl* c) {
            if (!c) return false;
            if (const auto* fpt = c->getType()->getAs<FunctionProtoType>()) {
                return !fpt->isNothrow();
            }
            return true;
        }

        void emit_defaulted_ctor_unwind_dtor(
            QualType type,
            const Expr* anchor_expr,
            SourceRange range,
            llvm::SmallPtrSetImpl<const CXXRecordDecl*>& seen_recs,
            unsigned dtor_depth) {
            if (type.isNull() || dtor_depth > 16) return;
            type = ctx.getBaseElementType(type).getCanonicalType().getUnqualifiedType();
            if (type->isDependentType() || type->isIncompleteType() || type->isPointerType() ||
                type->isReferenceType()) {
                return;
            }
            const CXXRecordDecl* rec = type->getAsCXXRecordDecl();
            if (!rec || !rec->isCompleteDefinition() || rec->hasTrivialDestructor()) return;
            if (const CXXDestructorDecl* dtor = rec->getDestructor()) {
                auto it = func_index.find(dtor->getCanonicalDecl());
                if (it != func_index.end()) {
                    emit_implicit_ctor_edge(it->second, anchor_expr, range);
                    return;
                }
            }
            if (rec->isUnion() || !seen_recs.insert(rec).second) return;
            for (const auto& base : rec->bases()) {
                emit_defaulted_ctor_unwind_dtor(base.getType(), anchor_expr, range, seen_recs,
                                                dtor_depth + 1);
            }
            for (const FieldDecl* field : rec->fields()) {
                if (field->isUnnamedBitField()) continue;
                emit_defaulted_ctor_unwind_dtor(field->getType(), anchor_expr, range, seen_recs,
                                                dtor_depth + 1);
            }
        }

        void expand_defaulted_ctor(const CXXConstructorDecl* ctor,
                                   const Expr* anchor_expr,
                                   SourceRange range,
                                   llvm::SmallPtrSetImpl<const CXXConstructorDecl*>& visited,
                                   unsigned depth) {
            if (!ctor || !ctor->isDefaulted() || depth > 16) return;
            const auto* canon = cast<CXXConstructorDecl>(ctor->getCanonicalDecl());
            if (!visited.insert(canon).second) return;
            const CXXRecordDecl* ctor_rec = ctor->getParent();
            const CXXRecordDecl* ctor_canon =
                ctor_rec ? cast<CXXRecordDecl>(ctor_rec->getCanonicalDecl()) : nullptr;

            if (ctor->getNumCtorInitializers() > 0) {
                struct CtorInitEntry {
                    QualType sub_ty;
                    bool may_throw = false;
                };
                llvm::SmallVector<CtorInitEntry, 8> entries;
                for (const CXXCtorInitializer* init : ctor->inits()) {
                    if (!init || !init->getInit()) continue;
                    expand_in_class_init(init->getInit(), anchor_expr, range, ctor_canon, visited,
                                         depth + 1);
                    if (ctx.getLangOpts().CXXExceptions && ctor_rec && !ctor_rec->isUnion()) {
                        QualType sub_ty;
                        if (init->isBaseInitializer()) {
                            sub_ty = QualType(init->getBaseClass(), 0);
                        } else if (init->isMemberInitializer() && init->getMember() &&
                                   !init->getMember()->isUnnamedBitField()) {
                            sub_ty = init->getMember()->getType();
                        }
                        if (!sub_ty.isNull()) {
                            entries.push_back(
                                {sub_ty, default_expr_may_throw(ctx, init->getInit(), 0)});
                        }
                    }
                }
                if (ctx.getLangOpts().CXXExceptions) {
                    bool any_later_throws = false;
                    for (size_t i = entries.size(); i > 0; --i) {
                        const auto& ent = entries[i - 1];
                        if (any_later_throws) {
                            llvm::SmallPtrSet<const CXXRecordDecl*, 16> seen_recs;
                            emit_defaulted_ctor_unwind_dtor(ent.sub_ty, anchor_expr, range,
                                                            seen_recs, 0);
                        }
                        if (ent.may_throw) any_later_throws = true;
                    }
                }
                return;
            }

            const CXXRecordDecl* rec = ctor->getParent();
            if (!rec || !rec->isCompleteDefinition()) return;

            struct SubobjEntry {
                QualType sub_ty;
                bool may_throw = false;
            };
            llvm::SmallVector<SubobjEntry, 8> subobjs;
            auto handle_base = [&](const CXXBaseSpecifier& base) {
                const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl();
                bool may_throw = false;
                if (const CXXConstructorDecl* bctor = find_special_ctor(brec, ctor)) {
                    may_throw = ctor_decl_may_throw(bctor);
                    auto it = func_index.find(bctor->getCanonicalDecl());
                    if (it != func_index.end()) {
                        emit_implicit_ctor_edge(it->second, anchor_expr, range);
                    } else if (bctor->isDefaulted() && !bctor->isTrivial()) {
                        expand_defaulted_ctor(bctor, anchor_expr, range, visited, depth + 1);
                    }
                }
                if (ctx.getLangOpts().CXXExceptions && !rec->isUnion()) {
                    subobjs.push_back({base.getType(), may_throw});
                }
            };
            for (const auto& base : rec->vbases()) {
                handle_base(base);
            }
            for (const auto& base : rec->bases()) {
                if (!base.isVirtual()) handle_base(base);
            }
            for (const FieldDecl* field : rec->fields()) {
                if (field->isUnnamedBitField()) continue;
                bool may_throw = false;
                if (ctor->isDefaultConstructor() && field->hasInClassInitializer() &&
                    field->getInClassInitializer()) {
                    may_throw = default_expr_may_throw(ctx, field->getInClassInitializer(), 0);
                    expand_in_class_init(field->getInClassInitializer(), anchor_expr, range,
                                         ctor_canon, visited, depth + 1);
                } else {
                    const QualType bt = ctx.getBaseElementType(field->getType())
                                            .getCanonicalType()
                                            .getUnqualifiedType();
                    if (!bt->isDependentType() && !bt->isIncompleteType() &&
                        !bt->isPointerType() && !bt->isReferenceType()) {
                        const CXXRecordDecl* frec = bt->getAsCXXRecordDecl();
                        if (const CXXConstructorDecl* fctor = find_special_ctor(frec, ctor)) {
                            may_throw = ctor_decl_may_throw(fctor);
                            auto it = func_index.find(fctor->getCanonicalDecl());
                            if (it != func_index.end()) {
                                emit_implicit_ctor_edge(it->second, anchor_expr, range);
                            } else if (fctor->isDefaulted() && !fctor->isTrivial()) {
                                expand_defaulted_ctor(fctor, anchor_expr, range, visited,
                                                      depth + 1);
                            }
                        }
                    }
                }
                if (ctx.getLangOpts().CXXExceptions && !rec->isUnion()) {
                    subobjs.push_back({field->getType(), may_throw});
                }
            }
            if (ctx.getLangOpts().CXXExceptions && !rec->isUnion()) {
                bool any_later_throws = false;
                for (size_t i = subobjs.size(); i > 0; --i) {
                    const auto& sub = subobjs[i - 1];
                    if (any_later_throws) {
                        llvm::SmallPtrSet<const CXXRecordDecl*, 16> seen_recs;
                        emit_defaulted_ctor_unwind_dtor(sub.sub_ty, anchor_expr, range, seen_recs,
                                                        0);
                    }
                    if (sub.may_throw) any_later_throws = true;
                }
            }
        }

        bool VisitCXXConstructExpr(CXXConstructExpr* ctor_expr) {
            const CXXConstructorDecl* ctor = ctor_expr ? ctor_expr->getConstructor() : nullptr;
            if (!ctor) return true;
            if (ctor->isInheritingConstructor()) {
                const CXXConstructorDecl* base_ctor =
                    ctor->getInheritedConstructor().getConstructor();
                auto base_it = base_ctor ? func_index.find(base_ctor->getCanonicalDecl())
                                         : func_index.end();
                if (base_it != func_index.end()) {
                    CallEdge edge;
                    edge.u = caller_idx;
                    edge.v = base_it->second;
                    edge.call_expr = ctor_expr;
                    edge.in_ctor_init = in_ctor_init;
                    edges.push_back(std::move(edge));
                }
                // The inherited constructor's synthesized member initializers must
                // contribute their constructor calls just like defaulted constructors.
                for (const CXXCtorInitializer* init : ctor->inits()) {
                    if (init && init->isMemberInitializer() && init->getInit()) {
                        const CXXRecordDecl* rec = ctor->getParent();
                        const auto* canon = rec
                            ? cast<CXXRecordDecl>(rec->getCanonicalDecl()) : nullptr;
                        llvm::SmallPtrSet<const CXXConstructorDecl*, 16> visited;
                        expand_in_class_init(init->getInit(), ctor_expr,
                                             ctor_expr->getSourceRange(), canon, visited, 0);
                    }
                }
            }
            auto it = func_index.find(ctor->getCanonicalDecl());
            if (it != func_index.end()) {
                CallEdge e;
                e.u = caller_idx;
                e.v = it->second;
                e.in_ctor_init = in_ctor_init;
                if (default_arg_anchor) {
                    e.call_expr = default_arg_anchor;
                    e.is_default_arg = true;
                    e.implicit_range = fallback_range;
                } else {
                    e.call_expr = ctor_expr;
                    if (in_ctor_init && ctor_expr->getBeginLoc().isInvalid()) {
                        e.implicit_range = fallback_range;
                    }
                }
                edges.push_back(std::move(e));
                return true;
            }
            // Defaulted / implicitly-declared non-trivial constructors are not in func_index;
            // expand their direct base/member constructors and in-class initializers.
            if (ctor->isDefaulted() && !ctor->isTrivial() && !ctor->isDeleted()) {
                const SourceRange range =
                    (in_ctor_init && ctor_expr->getBeginLoc().isInvalid())
                        ? fallback_range
                        : ctor_expr->getSourceRange();
                llvm::SmallPtrSet<const CXXConstructorDecl*, 16> visited;
                expand_defaulted_ctor(ctor, ctor_expr, range, visited, 0);
            }
            return true;
        }

        bool VisitCXXInheritedCtorInitExpr(CXXInheritedCtorInitExpr* init) {
            const CXXConstructorDecl* ctor = init ? init->getConstructor() : nullptr;
            if (!ctor) return true;
            auto it = func_index.find(ctor->getCanonicalDecl());
            if (it != func_index.end()) {
                emit_implicit_ctor_edge(it->second, init, init->getSourceRange());
            }
            return true;
        }

        void record_implicit_dtor(QualType type,
                                  SourceRange range,
                                  bool always_live,
                                  const VarDecl* anchor_var = nullptr,
                                  const Stmt* anchor_stmt = nullptr,
                                  const FieldDecl* anchor_field = nullptr,
                                  const CXXRecordDecl* anchor_base_rec = nullptr,
                                  bool dynamic_dispatch = false,
                                  bool is_ctor_unwind = false) {
            llvm::SmallPtrSet<const CXXRecordDecl*, 16> visited;
            record_implicit_dtor_impl(type, range, always_live, anchor_var, anchor_stmt,
                                      anchor_field, anchor_base_rec, dynamic_dispatch,
                                      is_ctor_unwind, visited, 0);
        }

        void record_record_dtor(const CXXRecordDecl* rec,
                                SourceRange range,
                                bool always_live,
                                bool is_ctor_unwind = false) {
            if (!rec || !rec->isCompleteDefinition() || rec->hasTrivialDestructor()) return;
            llvm::SmallPtrSet<const CXXRecordDecl*, 16> visited;
            record_cxx_record_dtor_impl(rec, range, always_live, /*anchor_var=*/nullptr,
                                        /*anchor_stmt=*/nullptr, /*anchor_field=*/nullptr,
                                        /*anchor_base_rec=*/nullptr, /*dynamic_dispatch=*/false,
                                        is_ctor_unwind, visited, 0);
        }

        void record_defaulted_dtor_members(const CXXRecordDecl* rec,
                                           SourceRange range,
                                           bool always_live,
                                           const VarDecl* anchor_var,
                                           const Stmt* anchor_stmt,
                                           const FieldDecl* anchor_field,
                                           const CXXRecordDecl* anchor_base_rec,
                                           llvm::SmallPtrSetImpl<const CXXRecordDecl*>& visited,
                                           unsigned depth,
                                           bool is_ctor_unwind = false) {
            // Implicitly defaulted/synthesized destructors are not in func_index;
            // walk their direct bases and fields to expose nested user destructors.
            // Unions never implicitly destroy members.
            if (!rec || rec->isUnion() || !visited.insert(rec).second) return;
            for (const auto& base : rec->bases()) {
                record_implicit_dtor_impl(base.getType(), range, always_live, anchor_var,
                                          anchor_stmt, anchor_field, anchor_base_rec,
                                          /*dynamic_dispatch=*/false, is_ctor_unwind, visited,
                                          depth + 1);
            }
            for (const FieldDecl* field : rec->fields()) {
                if (field->isUnnamedBitField()) continue;
                record_implicit_dtor_impl(field->getType(), range, always_live, anchor_var,
                                          anchor_stmt, anchor_field, anchor_base_rec,
                                          /*dynamic_dispatch=*/false, is_ctor_unwind, visited,
                                          depth + 1);
            }
        }

        void emit_implicit_dtor_edge(unsigned callee_idx,
                                     SourceRange range,
                                     bool always_live,
                                     const VarDecl* anchor_var,
                                     const Stmt* anchor_stmt,
                                     const FieldDecl* anchor_field,
                                     const CXXRecordDecl* anchor_base_rec,
                                     bool is_ctor_unwind = false) {
            CallEdge e;
            e.u = caller_idx;
            e.v = callee_idx;
            e.in_ctor_init = in_ctor_init;
            if (default_arg_anchor) {
                e.call_expr = default_arg_anchor;
                e.is_default_arg = true;
                e.implicit_range = fallback_range;
            } else {
                e.is_implicit_dtor = true;
                e.is_ctor_unwind_dtor = is_ctor_unwind;
                e.implicit_dtor_always_live = always_live;
                e.implicit_dtor_var = anchor_var;
                e.implicit_dtor_stmt = anchor_stmt;
                e.implicit_dtor_field = anchor_field;
                e.implicit_dtor_base_rec = anchor_base_rec;
                e.implicit_range = range;
            }
            edges.push_back(std::move(e));
        }

        void record_cxx_record_dtor_impl(const CXXRecordDecl* rec,
                                         SourceRange range,
                                         bool always_live,
                                         const VarDecl* anchor_var,
                                         const Stmt* anchor_stmt,
                                         const FieldDecl* anchor_field,
                                         const CXXRecordDecl* anchor_base_rec,
                                         bool dynamic_dispatch,
                                         bool is_ctor_unwind,
                                         llvm::SmallPtrSetImpl<const CXXRecordDecl*>& visited,
                                         unsigned depth) {
            if (!rec || !rec->isCompleteDefinition() || rec->hasTrivialDestructor()) return;
            const CXXDestructorDecl* dtor = rec->getDestructor();
            if (dtor) {
                auto it = func_index.find(dtor->getCanonicalDecl());
                if (it != func_index.end()) {
                    emit_implicit_dtor_edge(it->second, range, always_live, anchor_var, anchor_stmt,
                                            anchor_field, anchor_base_rec, is_ctor_unwind);
                }
                if (dynamic_dispatch && dtor->isVirtual() && !rec->isEffectivelyFinal()) {
                    emit_virtual_overrides(dtor, rec, [&](unsigned ov_idx) {
                        emit_implicit_dtor_edge(ov_idx, range, always_live, anchor_var, anchor_stmt,
                                                anchor_field, anchor_base_rec, is_ctor_unwind);
                    });
                    const auto* rec_canon = cast<CXXRecordDecl>(rec->getCanonicalDecl());
                    if (auto dit = virtual_dtor_overrides.find(rec_canon);
                        dit != virtual_dtor_overrides.end()) {
                        for (const CXXRecordDecl* drec : dit->second) {
                            llvm::SmallPtrSet<const CXXRecordDecl*, 16> dvisited;
                            dvisited.insert(rec);
                            record_defaulted_dtor_members(drec, range, always_live, anchor_var,
                                                          anchor_stmt, anchor_field,
                                                          anchor_base_rec, dvisited, depth + 1,
                                                          is_ctor_unwind);
                        }
                    }
                }
                if (it != func_index.end()) {
                    return;
                }
            }
            record_defaulted_dtor_members(rec, range, always_live, anchor_var, anchor_stmt,
                                          anchor_field, anchor_base_rec, visited, depth,
                                          is_ctor_unwind);
        }

        void record_implicit_dtor_impl(QualType type,
                                       SourceRange range,
                                       bool always_live,
                                       const VarDecl* anchor_var,
                                       const Stmt* anchor_stmt,
                                       const FieldDecl* anchor_field,
                                       const CXXRecordDecl* anchor_base_rec,
                                       bool dynamic_dispatch,
                                       bool is_ctor_unwind,
                                       llvm::SmallPtrSetImpl<const CXXRecordDecl*>& visited,
                                       unsigned depth) {
            if (type.isNull() || depth > 16) return;
            type = ctx.getBaseElementType(type).getCanonicalType().getUnqualifiedType();
            if (type->isDependentType() || type->isIncompleteType() || type->isPointerType() ||
                type->isReferenceType()) {
                return;
            }
            record_cxx_record_dtor_impl(type->getAsCXXRecordDecl(), range, always_live, anchor_var,
                                        anchor_stmt, anchor_field, anchor_base_rec,
                                        dynamic_dispatch, is_ctor_unwind, visited, depth);
        }

        void record_cleanup_attr(const CleanupAttr* attr, const VarDecl* anchor_var) {
            if (!attr || !anchor_var) return;
            const FunctionDecl* fn = attr->getFunctionDecl();
            if (!fn) return;
            auto it = func_index.find(fn->getCanonicalDecl());
            if (it == func_index.end()) return;
            CallEdge e;
            e.u = caller_idx;
            e.v = it->second;
            e.in_ctor_init = in_ctor_init;
            if (default_arg_anchor) {
                e.call_expr = default_arg_anchor;
                e.is_default_arg = true;
                e.implicit_range = fallback_range;
            } else {
                e.is_implicit_dtor = true;
                e.is_cleanup_fn = true;
                e.implicit_dtor_always_live = false;
                e.implicit_dtor_var = anchor_var;
                e.implicit_range = anchor_var->getSourceRange();
            }
            edges.push_back(std::move(e));
        }

        bool VisitVarDecl(VarDecl* var) {
            if (!var || !var->hasLocalStorage() || isa<ParmVarDecl>(var)) return true;
            record_implicit_dtor(var->getType(), var->getSourceRange(), /*always_live=*/false, var);
            if (const auto* ca = var->getAttr<CleanupAttr>()) {
                record_cleanup_attr(ca, var);
            }
            return true;
        }

        bool VisitCXXBindTemporaryExpr(CXXBindTemporaryExpr* temp) {
            if (!temp || !temp->getTemporary()) return true;
            record_implicit_dtor(temp->getType(), temp->getSourceRange(),
                                 /*always_live=*/in_ctor_init, /*anchor_var=*/nullptr, temp);
            return true;
        }

        void record_implicit_alloc_decl(const FunctionDecl* fn,
                                        SourceRange range,
                                        const Stmt* anchor_stmt) {
            if (!fn) return;
            auto it = func_index.find(fn->getCanonicalDecl());
            if (it == func_index.end()) return;
            CallEdge e;
            e.u = caller_idx;
            e.v = it->second;
            e.in_ctor_init = in_ctor_init;
            if (default_arg_anchor) {
                e.call_expr = default_arg_anchor;
                e.is_default_arg = true;
                e.implicit_range = fallback_range;
            } else {
                e.is_implicit_dtor = true;
                e.is_implicit_alloc = true;
                e.implicit_dtor_always_live = in_ctor_init;
                e.implicit_dtor_stmt = anchor_stmt;
                e.implicit_range = range;
            }
            edges.push_back(std::move(e));
        }

        template <typename EmitFn>
        static void collect_class_operator_deletes(
            const CXXRecordDecl* cand_rec,
            llvm::SmallPtrSetImpl<const FunctionDecl*>& seen_fns,
            EmitFn&& emit) {
            if (!cand_rec || !cand_rec->isCompleteDefinition()) return;
            const CXXDestructorDecl* dtor = cand_rec->getDestructor();
            if (!dtor) return;
            // Clang has already performed usual deallocation function lookup and
            // selected the overload used by this destructor. Emitting every
            // overload declared on the class invents call edges (for example, to
            // a sized delete when the unsized delete is selected).
            if (const FunctionDecl* op_del = dtor->getOperatorDelete()) {
                const auto* fcanon = cast<FunctionDecl>(op_del->getCanonicalDecl());
                if (seen_fns.insert(fcanon).second) emit(op_del);
            }
        }

        template <typename EmitFn>
        void for_each_virtual_delete_operator(const CXXDeleteExpr* del, EmitFn&& emit) {
            if (!del || del->isArrayForm() || del->isGlobalDelete()) return;
            QualType ty = del->getDestroyedType();
            if (ty.isNull()) return;
            ty = ty.getCanonicalType().getUnqualifiedType();
            const CXXRecordDecl* rec = ty->getAsCXXRecordDecl();
            if (!rec || !rec->isCompleteDefinition() || rec->isUnion()) return;
            const CXXDestructorDecl* dtor = rec->getDestructor();
            if (!dtor || !dtor->isVirtual() || rec->isEffectivelyFinal()) return;
            llvm::SmallPtrSet<const FunctionDecl*, 8> seen_fns;
            if (const FunctionDecl* direct_del = del->getOperatorDelete()) {
                seen_fns.insert(cast<FunctionDecl>(direct_del->getCanonicalDecl()));
            }
            collect_class_operator_deletes(rec, seen_fns, emit);
            emit_virtual_overrides(dtor, rec, [&](unsigned ov_idx) {
                if (ov_idx < funcs.size()) {
                    if (const auto* ov_md = dyn_cast<CXXMethodDecl>(funcs[ov_idx])) {
                        collect_class_operator_deletes(ov_md->getParent(), seen_fns, emit);
                    }
                }
            });
            const auto* rec_canon = cast<CXXRecordDecl>(rec->getCanonicalDecl());
            if (auto dit = virtual_dtor_overrides.find(rec_canon);
                dit != virtual_dtor_overrides.end()) {
                for (const CXXRecordDecl* drec : dit->second) {
                    collect_class_operator_deletes(drec, seen_fns, emit);
                }
            }
        }

        bool VisitCXXDeleteExpr(CXXDeleteExpr* del) {
            if (!del) return true;
            if (!is_provably_null_pointer(del->getArgument(), ctx)) {
                record_implicit_dtor(del->getDestroyedType(), del->getSourceRange(),
                                     /*always_live=*/in_ctor_init, /*anchor_var=*/nullptr, del,
                                     /*anchor_field=*/nullptr, /*anchor_base_rec=*/nullptr,
                                     /*dynamic_dispatch=*/true);
                for_each_virtual_delete_operator(del, [&](const FunctionDecl* op_del) {
                    record_implicit_alloc_decl(op_del, del->getSourceRange(), del);
                });
            }
            record_implicit_alloc_decl(del->getOperatorDelete(), del->getSourceRange(), del);
            return true;
        }

        static bool array_new_partial_dtor_may_run(ASTContext& ctx, const CXXNewExpr* ne) {
            if (!ne || !ne->isArray() || !ctx.getLangOpts().CXXExceptions) return false;
            const QualType elem_ty = ctx.getBaseElementType(ne->getAllocatedType());
            if (elem_ty.isNull()) return false;
            const CXXRecordDecl* elem_rec = elem_ty->getAsCXXRecordDecl();
            if (!elem_rec || !elem_rec->isCompleteDefinition() ||
                elem_rec->hasTrivialDestructor()) {
                return false;
            }
            if (std::optional<const Expr*> sz_opt = ne->getArraySize()) {
                if (const Expr* sz = *sz_opt; sz && !sz->isValueDependent() &&
                    !ne->getAllocatedType()->isConstantArrayType()) {
                    Expr::EvalResult res;
                    if (sz->EvaluateAsInt(res, ctx) && res.Val.isInt() &&
                        res.Val.getInt().ule(1)) {
                        return false;
                    }
                }
            } else if (!ne->getAllocatedType()->isConstantArrayType()) {
                if (const auto* ile = dyn_cast_or_null<InitListExpr>(ne->getInitializer())) {
                    const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                    if (sem && sem->getNumInits() <= 1 && !sem->getArrayFiller()) {
                        return false;
                    }
                }
            }
            if (const CXXConstructExpr* ce = ne->getConstructExpr()) {
                if (ctor_decl_may_throw(ce->getConstructor())) return true;
            }
            if (const Expr* init = ne->getInitializer()) {
                return default_expr_may_throw(ctx, init, 0);
            }
            return false;
        }

        static bool new_init_may_throw(ASTContext& ctx, const CXXNewExpr* ne) {
            if (!ne || !ctx.getLangOpts().CXXExceptions) return false;
            if (const CXXConstructExpr* ce = ne->getConstructExpr()) {
                if (ctor_decl_may_throw(ce->getConstructor())) return true;
            }
            if (const Expr* init = ne->getInitializer()) {
                return default_expr_may_throw(ctx, init, 0);
            }
            return false;
        }

        bool VisitCXXNewExpr(CXXNewExpr* ne) {
            if (!ne) return true;
            if (array_new_partial_dtor_may_run(ctx, ne)) {
                record_implicit_dtor(ctx.getBaseElementType(ne->getAllocatedType()),
                                     ne->getSourceRange(), /*always_live=*/in_ctor_init,
                                     /*anchor_var=*/nullptr, ne, /*anchor_field=*/nullptr,
                                     /*anchor_base_rec=*/nullptr, /*dynamic_dispatch=*/false);
            }
            record_implicit_alloc_decl(ne->getOperatorNew(), ne->getSourceRange(), ne);
            if (new_init_may_throw(ctx, ne)) {
                record_implicit_alloc_decl(ne->getOperatorDelete(), ne->getSourceRange(), ne);
            }
            return true;
        }
    };

    class FrameSizeCollector : public RecursiveASTVisitor<FrameSizeCollector> {
        static constexpr uint64_t kBaseStackAlign = 16;

        ASTContext& ctx;
        llvm::DenseSet<const VarDecl*> seen;
        llvm::DenseSet<std::pair<const MaterializeTemporaryExpr*, uint64_t>> seen_temps;
        uint64_t next_eval_instance_id = 1;
        uint64_t current_eval_instance_id = 0;
        SourceRange default_arg_range;
        const Expr* current_ctor_init_root = nullptr;
        bool has_sysv_va_start = false;
        bool sysv_x86_64 = false;
        bool function_is_variadic = false;
        llvm::SmallPtrSet<const ParmVarDecl*, 8> active_default_args;
        llvm::SmallPtrSet<const FieldDecl*, 8> active_default_inits;

        static uint64_t saturating_add_u64(uint64_t a, uint64_t b) {
            const uint64_t max_u64 = std::numeric_limits<uint64_t>::max();
            return b > max_u64 - a ? max_u64 : a + b;
        }

        static uint64_t align_up_saturating(uint64_t size, uint64_t align) {
            if (align <= 1) return size;
            const uint64_t rem = size % align;
            if (rem == 0) return size;
            return saturating_add_u64(size, align - rem);
        }

        bool size_and_align_for_type(QualType t, uint64_t& bytes_out) {
            if (t.isNull() || t->isDependentType() || t->isIncompleteType() ||
                t->isReferenceType() || t->isVariablyModifiedType() || type_contains_vla(t)) {
                return false;
            }
            uint64_t bytes = 0;
            if (const auto sz = ctx.getTypeSizeInCharsIfKnown(t)) {
                bytes = static_cast<uint64_t>(sz->getQuantity());
            } else {
                return false;
            }
            const int64_t raw_align = ctx.getTypeAlignInChars(t).getQuantity();
            if (raw_align > 0) {
                const uint64_t align = static_cast<uint64_t>(raw_align);
                if (align > kBaseStackAlign) {
                    bytes = align_up_saturating(bytes, align);
                    if (align > max_align) max_align = align;
                }
            }
            bytes_out = bytes;
            return true;
        }

        static const FunctionProtoType* resolve_indirect_proto(const Expr* callee_expr) {
            callee_expr = strip_wrappers(callee_expr);
            if (!callee_expr) return nullptr;
            if (const auto* pmf = dyn_cast<BinaryOperator>(callee_expr);
                pmf && (pmf->getOpcode() == BO_PtrMemD || pmf->getOpcode() == BO_PtrMemI)) {
                if (const auto* mpt = pmf->getRHS()
                                          ->getType()
                                          .getCanonicalType()
                                          ->getAs<MemberPointerType>()) {
                    return mpt->getPointeeType().getCanonicalType()->getAs<FunctionProtoType>();
                }
                return nullptr;
            }
            QualType ct = callee_expr->getType().getCanonicalType();
            if (ct->isPointerType() || ct->isReferenceType()) {
                ct = ct->getPointeeType().getCanonicalType();
            }
            return ct->getAs<FunctionProtoType>();
        }

        bool is_elided_prvalue_result(const Expr* e) const {
            const Expr* cur = e;
            for (unsigned depth = 0; depth < 16; ++depth) {
                if (current_ctor_init_root && cur == current_ctor_init_root) return true;
                const auto parents = ctx.getParents(*cur);
                if (parents.size() != 1) return false;
                const auto& parent = parents[0];
                if (const auto* paren = parent.get<ParenExpr>()) {
                    cur = paren;
                    continue;
                }
                if (const auto* ewc = parent.get<ExprWithCleanups>()) {
                    cur = ewc;
                    continue;
                }
                if (const auto* bind = parent.get<CXXBindTemporaryExpr>()) {
                    cur = bind;
                    continue;
                }
                if (const auto* imp = parent.get<ImplicitCastExpr>();
                    imp && imp->getCastKind() == CK_NoOp) {
                    cur = imp;
                    continue;
                }
                if (const auto* ec = parent.get<ExplicitCastExpr>();
                    ec && (ec->getCastKind() == CK_NoOp ||
                           ec->getCastKind() == CK_ConstructorConversion)) {
                    cur = ec;
                    continue;
                }
                if (ctx.getLangOpts().CPlusPlus17) {
                    if (const auto* co = parent.get<ConditionalOperator>();
                        co && co->isPRValue() &&
                        (co->getTrueExpr() == cur || co->getFalseExpr() == cur)) {
                        cur = co;
                        continue;
                    }
                    if (const auto* bco = parent.get<BinaryConditionalOperator>();
                        bco && bco->isPRValue() && bco->getFalseExpr() == cur) {
                        cur = bco;
                        continue;
                    }
                    if (const auto* bo = parent.get<BinaryOperator>();
                        bo && bo->getOpcode() == BO_Comma && bo->isPRValue() &&
                        bo->getRHS() == cur) {
                        cur = bo;
                        continue;
                    }
                }
                if (const auto* ne = parent.get<CXXNewExpr>()) {
                    if (ne->getInitializer() == cur) return true;
                    for (unsigned i = 0; i < ne->getNumPlacementArgs(); ++i) {
                        if (ne->getPlacementArg(i) == cur) return true;
                    }
                    return false;
                }
                if (const auto* te = parent.get<CXXThrowExpr>()) {
                    return te->getSubExpr() == cur;
                }
                if (parent.get<VarDecl>() || parent.get<ReturnStmt>() ||
                    parent.get<MaterializeTemporaryExpr>() || parent.get<CXXDefaultArgExpr>() ||
                    parent.get<CXXDefaultInitExpr>() || parent.get<CXXCtorInitializer>() ||
                    parent.get<InitListExpr>() || parent.get<CXXParenListInitExpr>()) {
                    return true;
                }
                if (const auto* outer_call = parent.get<CallExpr>()) {
                    for (const Expr* arg : outer_call->arguments()) {
                        if (arg == cur) return true;
                    }
                    return false;
                }
                if (const auto* outer_ctor = parent.get<CXXConstructExpr>()) {
                    for (const Expr* arg : outer_ctor->arguments()) {
                        if (arg == cur) return true;
                    }
                    return false;
                }
                return false;
            }
            return false;
        }

        SourceRange effective_range(const Expr* e, const Expr* fallback = nullptr) const {
            if (default_arg_range.isValid()) return default_arg_range;
            if (const auto* dae = dyn_cast_or_null<CXXDefaultArgExpr>(e);
                dae && dae->getUsedLocation().isValid()) {
                return SourceRange(dae->getUsedLocation());
            }
            if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(e);
                die && die->getUsedLocation().isValid()) {
                return SourceRange(die->getUsedLocation());
            }
            if (e && e->getSourceRange().isValid()) return e->getSourceRange();
            return fallback ? fallback->getSourceRange() : SourceRange();
        }

        void record_prvalue_temp(const Expr* e) {
            if (!e || e->getType().isNull() || e->getType()->isVoidType()) return;
            uint64_t bytes = 0;
            if (!size_and_align_for_type(e->getType(), bytes)) return;
            if (!e->getType()->isRecordType() && !e->getType()->isArrayType() &&
                bytes <= kBaseStackAlign) {
                return;
            }
            temporaries.emplace_back(effective_range(e), bytes);
            full_expr_outgoing_bytes = saturating_add_u64(full_expr_outgoing_bytes, bytes);
            if (full_expr_outgoing_bytes > max_outgoing_bytes) {
                max_outgoing_bytes = full_expr_outgoing_bytes;
            }
        }

        struct CallArgRegs {
            static constexpr unsigned kMaxGprArgs = 6;
            static constexpr unsigned kMaxFpArgs = 8;
            static constexpr uint64_t kStackSlotBytes = 8;

            unsigned gpr_used = 0;
            unsigned fp_used = 0;
        };

        void record_conservative_hidden_args(const Expr* call,
                                             unsigned count,
                                             uint64_t& call_bytes) {
            if (count == 0) return;
            const uint64_t bytes =
                static_cast<uint64_t>(count) * CallArgRegs::kStackSlotBytes;
            outgoing_args.emplace_back(effective_range(call), bytes);
            call_bytes = saturating_add_u64(call_bytes, bytes);
        }

        enum class AbiClass : unsigned char {
            NoClass = 0,
            Sse = 1,
            Integer = 2,
            Memory = 3,
            X87 = 4,
        };

        static AbiClass merge_abi_class(AbiClass a, AbiClass b) {
            if (a == b) return a;
            if (a == AbiClass::NoClass) return b;
            if (b == AbiClass::NoClass) return a;
            if (a == AbiClass::Memory || b == AbiClass::Memory) return AbiClass::Memory;
            // On System V x86-64 (AMD64 psABI 3.2.3p4(e)), merging X87 with any
            // non-NO_CLASS/non-X87 class yields MEMORY.
            if (a == AbiClass::X87 || b == AbiClass::X87) return AbiClass::Memory;
            if (a == AbiClass::Integer || b == AbiClass::Integer) return AbiClass::Integer;
            return AbiClass::Sse;
        }

        void classify_eightbytes(QualType ty,
                                 uint64_t bit_offset,
                                 AbiClass (&classes)[2],
                                 unsigned depth = 0) {
            if (depth > 16 || ty.isNull() || ty->isDependentType() || ty->isIncompleteType()) {
                classes[0] = classes[1] = AbiClass::Memory;
                return;
            }
            ty = ty.getCanonicalType().getUnqualifiedType();
            if (ty->isArrayType()) {
                const auto* cat = ctx.getAsConstantArrayType(ty);
                if (!cat) {
                    classes[0] = classes[1] = AbiClass::Memory;
                    return;
                }
                const auto elem_sz = ctx.getTypeSizeInCharsIfKnown(cat->getElementType());
                if (!elem_sz) {
                    classes[0] = classes[1] = AbiClass::Memory;
                    return;
                }
                const uint64_t elem_bits = static_cast<uint64_t>(elem_sz->getQuantity()) * 8;
                const uint64_t count = cat->getLimitedSize();
                if (count > 16 && elem_bits > 0) {
                    classes[0] = classes[1] = AbiClass::Memory;
                    return;
                }
                for (uint64_t i = 0; i < count; ++i) {
                    if (elem_bits > 0 && (i >= 128 || elem_bits * i >= 128 - bit_offset)) {
                        classes[0] = classes[1] = AbiClass::Memory;
                        return;
                    }
                    classify_eightbytes(cat->getElementType(), bit_offset + elem_bits * i, classes,
                                        depth + 1);
                    if (classes[0] == AbiClass::Memory || classes[1] == AbiClass::Memory) return;
                }
                return;
            }
            if (const RecordDecl* rd = ty->getAsRecordDecl()) {
                if (!rd->isCompleteDefinition() || !rd->canPassInRegisters() ||
                    rd->hasAttr<PackedAttr>()) {
                    classes[0] = classes[1] = AbiClass::Memory;
                    return;
                }
                const ASTRecordLayout& layout = ctx.getASTRecordLayout(rd);
                if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
                    if (cxx->isDynamicClass() || cxx->getNumVBases() > 0) {
                        classes[0] = classes[1] = AbiClass::Memory;
                        return;
                    }
                    for (const CXXBaseSpecifier& base : cxx->bases()) {
                        const CXXRecordDecl* base_rd = base.getType()->getAsCXXRecordDecl();
                        if (!base_rd || !base_rd->isCompleteDefinition()) {
                            classes[0] = classes[1] = AbiClass::Memory;
                            return;
                        }
                        const CharUnits base_off = layout.getBaseClassOffset(base_rd);
                        if (base_off.isNegative()) {
                            classes[0] = classes[1] = AbiClass::Memory;
                            return;
                        }
                        const uint64_t base_bits =
                            static_cast<uint64_t>(base_off.getQuantity()) * 8;
                        if (base_bits > 128 || bit_offset > 128 - base_bits) {
                            classes[0] = classes[1] = AbiClass::Memory;
                            return;
                        }
                        classify_eightbytes(base.getType(), bit_offset + base_bits, classes,
                                            depth + 1);
                        if (classes[0] == AbiClass::Memory || classes[1] == AbiClass::Memory) {
                            return;
                        }
                    }
                }
                unsigned fidx = 0;
                for (const FieldDecl* field : rd->fields()) {
                    const uint64_t field_off = layout.getFieldOffset(fidx++);
                    if (field->isUnnamedBitField()) continue;
                    if (field->hasAttr<PackedAttr>() || field->getType().isNull() ||
                        field->getType()->isIncompleteType()) {
                        classes[0] = classes[1] = AbiClass::Memory;
                        return;
                    }
                    if (field_off > 128 || bit_offset > 128 - field_off) {
                        classes[0] = classes[1] = AbiClass::Memory;
                        return;
                    }
                    const uint64_t field_bit_off = bit_offset + field_off;
                    if (field->isBitField()) {
                        const uint64_t width = field->getBitWidthValue();
                        if (width == 0) continue;
                        const QualType fty = field->getType().getCanonicalType();
                        if (!fty->isIntegralType(ctx) && !fty->isEnumeralType()) {
                            classes[0] = classes[1] = AbiClass::Memory;
                            return;
                        }
                        if (width > 128 || field_bit_off > 128 - width) {
                            classes[0] = classes[1] = AbiClass::Memory;
                            return;
                        }
                        const uint64_t start_eb = field_bit_off / 64;
                        const uint64_t end_eb = (field_bit_off + width - 1) / 64;
                        if (start_eb >= 2 || end_eb >= 2 || start_eb != end_eb) {
                            classes[0] = classes[1] = AbiClass::Memory;
                            return;
                        }
                        classes[start_eb] = merge_abi_class(classes[start_eb], AbiClass::Integer);
                    } else {
                        const uint64_t falign = ctx.getTypeAlign(field->getType());
                        if (falign > 0 && field_bit_off % falign != 0) {
                            classes[0] = classes[1] = AbiClass::Memory;
                            return;
                        }
                        classify_eightbytes(field->getType(), field_bit_off, classes, depth + 1);
                    }
                    if (classes[0] == AbiClass::Memory || classes[1] == AbiClass::Memory) return;
                }
                return;
            }
            const auto sz_opt = ctx.getTypeSizeInCharsIfKnown(ty);
            if (!sz_opt) {
                classes[0] = classes[1] = AbiClass::Memory;
                return;
            }
            const uint64_t size_bits = static_cast<uint64_t>(sz_opt->getQuantity()) * 8;
            if (size_bits == 0) return;
            if (bit_offset % 8 != 0 || bit_offset >= 128 || size_bits > 128 - bit_offset) {
                classes[0] = classes[1] = AbiClass::Memory;
                return;
            }
            const uint64_t align_bytes =
                static_cast<uint64_t>(ctx.getTypeAlignInChars(ty).getQuantity());
            if (align_bytes > 0 && (bit_offset / 8) % align_bytes != 0) {
                classes[0] = classes[1] = AbiClass::Memory;
                return;
            }
            AbiClass cls = AbiClass::Memory;
            if (ty->isPointerType() || ty->isNullPtrType() || ty->isEnumeralType() ||
                ty->isIntegralType(ctx)) {
                cls = AbiClass::Integer;
            } else if (const auto* bt = ty->getAs<BuiltinType>();
                       bt && (bt->getKind() == BuiltinType::Float ||
                              bt->getKind() == BuiltinType::Double)) {
                cls = AbiClass::Sse;
            } else if (const auto* bt = ty->getAs<BuiltinType>();
                       bt && bt->getKind() == BuiltinType::LongDouble) {
                cls = AbiClass::X87;
            }
            if (cls == AbiClass::Memory) {
                classes[0] = classes[1] = AbiClass::Memory;
                return;
            }
            const uint64_t start_eb = bit_offset / 64;
            const uint64_t end_eb = (bit_offset + size_bits - 1) / 64;
            if (start_eb >= 2 || end_eb >= 2) {
                classes[0] = classes[1] = AbiClass::Memory;
                return;
            }
            for (uint64_t eb = start_eb; eb <= end_eb; ++eb) {
                classes[eb] = merge_abi_class(classes[eb], cls);
            }
        }

        bool returns_indirectly(QualType ret_ty) {
            if (ret_ty.isNull() || ret_ty->isVoidType() || ret_ty->isReferenceType() ||
                ret_ty->isDependentType() || ret_ty->isIncompleteType()) {
                return false;
            }
            ret_ty = ret_ty.getCanonicalType().getUnqualifiedType();
            if (!ret_ty->isRecordType() && !ret_ty->isBitIntType()) return false;
            uint64_t bytes = 0;
            if (!size_and_align_for_type(ret_ty, bytes)) return false;
            const RecordDecl* rd = ret_ty->getAsRecordDecl();
            if (rd && rd->isCompleteDefinition() && !rd->canPassInRegisters()) {
                return true;
            }
            if (bytes > kBaseStackAlign) {
                return true;
            }
            AbiClass classes[2] = {AbiClass::NoClass, AbiClass::NoClass};
            if (ret_ty.isTriviallyCopyableType(ctx)) {
                classify_eightbytes(ret_ty, 0, classes, 0);
            } else {
                classes[0] = classes[1] = AbiClass::Memory;
            }
            return classes[0] == AbiClass::Memory || classes[1] == AbiClass::Memory;
        }

        void record_outgoing_arg(const Expr* arg,
                                 QualType param_ty,
                                 CallArgRegs& regs,
                                 uint64_t& call_bytes,
                                 const Expr* fallback = nullptr) {
            if (!arg) return;
            if (!param_ty.isNull() && param_ty->isReferenceType()) {
                if (regs.gpr_used < CallArgRegs::kMaxGprArgs) {
                    ++regs.gpr_used;
                    return;
                }
                const uint64_t slot_bytes = CallArgRegs::kStackSlotBytes;
                outgoing_args.emplace_back(effective_range(arg, fallback), slot_bytes);
                call_bytes = saturating_add_u64(align_up_saturating(call_bytes, slot_bytes),
                                                slot_bytes);
                return;
            }
            const QualType obj_ty = !param_ty.isNull() ? param_ty : arg->getType();
            uint64_t bytes = 0;
            if (!size_and_align_for_type(obj_ty, bytes)) return;
            const int64_t raw_align = ctx.getTypeAlignInChars(obj_ty).getQuantity();
            const uint64_t slot_align =
                raw_align > 0 ? std::max<uint64_t>(CallArgRegs::kStackSlotBytes,
                                                   static_cast<uint64_t>(raw_align))
                              : CallArgRegs::kStackSlotBytes;
            const RecordDecl* obj_rec = obj_ty->getAsRecordDecl();
            const bool is_indirect_record =
                obj_rec && obj_rec->isCompleteDefinition() && !obj_rec->canPassInRegisters();
            uint64_t total_arg_bytes = bytes;
            if (is_indirect_record) {
                // On System V x86-64, any non-trivial record (!canPassInRegisters())
                // regardless of size is passed indirectly via a hidden pointer in a GPR
                // (or an 8-byte outgoing stack slot once GPRs are exhausted), while the
                // caller still owns its argument-object stack slot (`bytes`).
                uint64_t ptr_stack_bytes = 0;
                if (regs.gpr_used < CallArgRegs::kMaxGprArgs) {
                    ++regs.gpr_used;
                } else {
                    ptr_stack_bytes = CallArgRegs::kStackSlotBytes;
                }
                total_arg_bytes = saturating_add_u64(bytes, ptr_stack_bytes);
            } else if (bytes <= kBaseStackAlign) {
                const uint64_t stack_bytes = std::max<uint64_t>(
                    CallArgRegs::kStackSlotBytes, align_up_saturating(bytes, slot_align));
                if (obj_ty->isRecordType()) {
                    AbiClass classes[2] = {AbiClass::NoClass, AbiClass::NoClass};
                    if (obj_ty.isTriviallyCopyableType(ctx)) {
                        classify_eightbytes(obj_ty, 0, classes, 0);
                    } else {
                        classes[0] = classes[1] = AbiClass::Memory;
                    }
                    if (classes[0] != AbiClass::Memory && classes[1] != AbiClass::Memory &&
                        classes[0] != AbiClass::X87 && classes[1] != AbiClass::X87) {
                        unsigned need_gpr = 0;
                        unsigned need_sse = 0;
                        for (AbiClass cls : classes) {
                            if (cls == AbiClass::Integer) ++need_gpr;
                            else if (cls == AbiClass::Sse) ++need_sse;
                        }
                        if (need_gpr == 0 && need_sse == 0) {
                            // Empty C++ class (NO_CLASS in both eightbytes) takes no
                            // registers or stack slot on SysV x86-64.
                            return;
                        }
                        if (regs.gpr_used + need_gpr <= CallArgRegs::kMaxGprArgs &&
                            regs.fp_used + need_sse <= CallArgRegs::kMaxFpArgs) {
                            regs.gpr_used += need_gpr;
                            regs.fp_used += need_sse;
                            return;
                        }
                    }
                    total_arg_bytes = stack_bytes;
                } else if (const auto* complex_ty = obj_ty->getAs<ComplexType>()) {
                    const QualType element_ty = complex_ty->getElementType();
                    if (element_ty->isRealFloatingType() && bytes <= kBaseStackAlign) {
                        // SysV complex float occupies one SSE eightbyte and
                        // complex double occupies two. Reserve both atomically.
                        const unsigned need_sse = static_cast<unsigned>(
                            align_up_saturating(bytes, CallArgRegs::kStackSlotBytes) /
                            CallArgRegs::kStackSlotBytes);
                        if (regs.fp_used + need_sse <= CallArgRegs::kMaxFpArgs) {
                            regs.fp_used += need_sse;
                            return;
                        }
                    } else if (!element_ty->isRealFloatingType() && bytes <= kBaseStackAlign) {
                        const unsigned need_gpr = static_cast<unsigned>(
                            align_up_saturating(bytes, CallArgRegs::kStackSlotBytes) /
                            CallArgRegs::kStackSlotBytes);
                        if (regs.gpr_used + need_gpr <= CallArgRegs::kMaxGprArgs) {
                            regs.gpr_used += need_gpr;
                            return;
                        }
                    }
                    total_arg_bytes = stack_bytes;
                } else if (obj_ty->isVectorType()) {
                    if (bytes <= kBaseStackAlign && regs.fp_used < CallArgRegs::kMaxFpArgs) {
                        ++regs.fp_used;
                        return;
                    }
                    total_arg_bytes = stack_bytes;
                } else if (!obj_ty->isArrayType() && obj_ty->isRealFloatingType()) {
                    if (bytes <= CallArgRegs::kStackSlotBytes) {
                        if (regs.fp_used < CallArgRegs::kMaxFpArgs) {
                            ++regs.fp_used;
                            return;
                        }
                        total_arg_bytes = CallArgRegs::kStackSlotBytes;
                    } else {
                        // x87 long double (16 bytes on SysV x86-64) is passed on the stack.
                        total_arg_bytes = align_up_saturating(bytes, CallArgRegs::kStackSlotBytes);
                    }
                } else {
                    const unsigned regs_needed =
                        bytes <= CallArgRegs::kStackSlotBytes ? 1 : 2;
                    if (regs.gpr_used + regs_needed <= CallArgRegs::kMaxGprArgs) {
                        regs.gpr_used += regs_needed;
                        return;
                    }
                    total_arg_bytes = stack_bytes;
                }
            } else {
                // On System V / Itanium ABIs, a large record that canPassInRegisters()
                // (trivial copy/move/dtor) is passed in caller stack memory, so a
                // non-local source (prvalue, call result, global, reference) also
                // needs its own source/temp slot in addition to the outgoing ABI copy.
                const VarDecl* arg_var = extract_local_var(strip_budget_wrappers(arg));
                const bool already_local_value =
                    arg_var && arg_var->hasLocalStorage() && !arg_var->getType().isNull() &&
                    !arg_var->getType()->isReferenceType();
                if (!already_local_value && obj_rec && obj_rec->isCompleteDefinition() &&
                    obj_rec->canPassInRegisters()) {
                    total_arg_bytes = saturating_add_u64(bytes, bytes);
                }
            }
            outgoing_args.emplace_back(effective_range(arg, fallback), total_arg_bytes);
            call_bytes = saturating_add_u64(align_up_saturating(call_bytes, slot_align),
                                            total_arg_bytes);
        }

        static bool has_hidden_object_size_arg(const ParmVarDecl* param) {
            return param && param->hasAttr<PassObjectSizeAttr>();
        }

        void record_hidden_size_arg(const Expr* arg,
                                    CallArgRegs& regs,
                                    uint64_t& call_bytes,
                                    const Expr* fallback = nullptr) {
            if (regs.gpr_used < CallArgRegs::kMaxGprArgs) {
                ++regs.gpr_used;
                return;
            }
            const uint64_t slot_bytes = CallArgRegs::kStackSlotBytes;
            outgoing_args.emplace_back(effective_range(arg, fallback), slot_bytes);
            call_bytes = saturating_add_u64(align_up_saturating(call_bytes, slot_bytes),
                                            slot_bytes);
        }

        void record_win64_arg(QualType arg_ty,
                              unsigned slot_index,
                              unsigned hidden_slots,
                              uint64_t& call_bytes) {
            if (!arg_ty.isNull() && arg_ty->isReferenceType()) {
                if (hidden_slots + slot_index >= 4) {
                    call_bytes = saturating_add_u64(call_bytes, 8);
                }
                return;
            }
            uint64_t bytes = 0;
            const bool has_size = !arg_ty.isNull() && size_and_align_for_type(arg_ty, bytes);
            bool indirect_record = false;
            bool indirect_vector = false;
            bool indirect_scalar = false;
            bool indirect_member_pointer = false;
            if (has_size) {
                const RecordDecl* rd = arg_ty->getAsRecordDecl();
                indirect_record = rd &&
                    ((bytes != 1 && bytes != 2 && bytes != 4 && bytes != 8) ||
                     !rd->canPassInRegisters());
                // Microsoft x64 passes vectors wider than one eightbyte by
                // pointer, with a caller-owned temporary even in a register slot.
                indirect_vector = arg_ty->isVectorType() && bytes > 8;
                // Clang also passes wide arithmetic scalars by pointer for
                // Win64 calls (for example __int128, _Float128, _Complex
                // double, and x87 long double on non-Windows x86-64 targets).
                indirect_scalar =
                    arg_ty->isArithmeticType() && bytes > 8 &&
                    !arg_ty->isVectorType();
                // On Win64, member pointers wider than one slot are passed
                // through a caller-owned temporary just like wide scalars.
                indirect_member_pointer = arg_ty->isMemberPointerType() && bytes > 8;
                if (indirect_record || indirect_vector || indirect_scalar ||
                    indirect_member_pointer) {
                    // Microsoft x64 passes large records, vectors, and arithmetic
                    // values through a caller-owned temporary and puts only its
                    // pointer in the ABI slot. The temporary remains necessary
                    // even when the pointer itself fits in one of the four slots.
                    call_bytes = saturating_add_u64(call_bytes, bytes);
                }
            }
            if (hidden_slots + slot_index >= 4) {
                const bool indirect =
                    indirect_record || indirect_vector || indirect_scalar ||
                    indirect_member_pointer || !has_size;
                const uint64_t slot_bytes =
                    indirect ? 8 : std::max<uint64_t>(8, align_up_saturating(bytes, 8));
                call_bytes = saturating_add_u64(call_bytes, slot_bytes);
            }
        }

        void record_win64_call(const CallExpr* call,
                               const FunctionDecl* callee,
                               const FunctionProtoType* indirect_proto) {
            uint64_t call_bytes = 32;  // Microsoft x64 shadow space.
            unsigned hidden_slots = 0;
            const auto* member_call = dyn_cast<CXXMemberCallExpr>(call);
            const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
            const bool has_implicit_object =
                (method && !method->isStatic() && !method->isExplicitObjectMemberFunction()) ||
                (!callee && member_call);
            if (has_implicit_object && !isa<CXXOperatorCallExpr>(call)) {
                ++hidden_slots;
            }
            QualType return_ty = callee ? callee->getReturnType()
                                        : (indirect_proto ? indirect_proto->getReturnType()
                                                          : QualType());
            if (!return_ty.isNull() && !return_ty->isVoidType() &&
                (return_ty->isDependentType() || return_ty->isIncompleteType())) {
                ++hidden_slots;
            } else if (!return_ty.isNull() && !return_ty->isVoidType() &&
                       (return_ty->isRecordType() || return_ty->isBitIntType())) {
                uint64_t return_bytes = 0;
                const RecordDecl* rd = return_ty->getAsRecordDecl();
                const auto* cxx_rd = dyn_cast_or_null<CXXRecordDecl>(rd);
                const bool ms_implicit_object_method = has_implicit_object;
                // Microsoft C++ returns small UDTs indirectly if they have
                // non-trivial special members, non-public data members, or a
                // base class. Member functions also use an indirect result for
                // small UDTs even when the returned record itself is trivial.
                // The generic AST register-passability flag does not encode
                // these target ABI rules.
                const bool ms_nontrivial_return =
                    ctx.getTargetInfo().getTriple().isWindowsMSVCEnvironment() && cxx_rd &&
                    (!cxx_rd->isTrivial() || cxx_rd->hasPrivateFields() ||
                     cxx_rd->hasProtectedFields() || cxx_rd->getNumBases() != 0 ||
                     ms_implicit_object_method);
                if (!size_and_align_for_type(return_ty, return_bytes) ||
                    ((return_bytes != 1 && return_bytes != 2 && return_bytes != 4 &&
                      return_bytes != 8) ||
                     (rd && !rd->canPassInRegisters()) || ms_nontrivial_return)) {
                    ++hidden_slots;
                }
            } else if (!return_ty.isNull() && return_ty->isMemberPointerType()) {
                // Only wide member pointers use a hidden result slot. Clang
                // returns data-member pointers and single-inheritance member
                // function pointers directly on the supported Win64 targets.
                uint64_t return_bytes = 0;
                if (!size_and_align_for_type(return_ty, return_bytes) || return_bytes > 8) {
                    ++hidden_slots;
                }
            } else if (!return_ty.isNull() && return_ty->isAnyComplexType()) {
                // Clang lowers wide complex results to an sret pointer for
                // Win64, even though the source type is not a record.
                uint64_t return_bytes = 0;
                if (size_and_align_for_type(return_ty, return_bytes) && return_bytes > 8) {
                    ++hidden_slots;
                }
            }
            unsigned hidden_object_size_slots = 0;
            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                QualType arg_ty = call->getArg(i)->getType();
                unsigned pidx = i;
                const auto* op_call = dyn_cast<CXXOperatorCallExpr>(call);
                const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
                const bool is_member_operator = op_call && method && !method->isStatic() &&
                    !method->isExplicitObjectMemberFunction();
                const bool is_static_subscript = op_call && method && method->isStatic() &&
                    op_call->getOperator() == OO_Subscript;
                const bool has_param = !op_call ||
                    operator_call_param_index(op_call, callee, i, pidx);
                if (!has_param && is_static_subscript) {
                    // C++23 keeps the syntactic object in the AST, but a static
                    // operator[] has no implicit object parameter in the ABI.
                    continue;
                }
                if (is_member_operator) {
                    if (!has_param) {
                        // The explicit object argument occupies the first Win64 slot.
                        if (hidden_slots + i >= 4) call_bytes = saturating_add_u64(call_bytes, 8);
                        continue;
                    }
                }
                const ParmVarDecl* param = nullptr;
                if (callee && pidx < callee->getNumParams()) {
                    param = callee->getParamDecl(pidx);
                    arg_ty = param->getType();
                } else if (indirect_proto && pidx < indirect_proto->getNumParams()) {
                    arg_ty = indirect_proto->getParamType(pidx);
                }
                const unsigned slot_index =
                    (is_static_subscript ? pidx : i) + hidden_object_size_slots;
                record_win64_arg(arg_ty, slot_index, hidden_slots, call_bytes);
                if (has_hidden_object_size_arg(param)) {
                    record_win64_arg(ctx.getSizeType(), slot_index + 1, hidden_slots, call_bytes);
                    ++hidden_object_size_slots;
                }
            }
            outgoing_args.emplace_back(effective_range(call), call_bytes);
            full_expr_outgoing_bytes = saturating_add_u64(full_expr_outgoing_bytes, call_bytes);
            if (full_expr_outgoing_bytes > max_outgoing_bytes) {
                max_outgoing_bytes = full_expr_outgoing_bytes;
            }
        }

        void record_win64_delete(const CXXDeleteExpr* del) {
            if (!del) return;
            const FunctionDecl* callee = del->getOperatorDelete();
            uint64_t call_bytes = 32;  // Microsoft x64 shadow space.
            if (callee) {
                for (unsigned i = 0; i < callee->getNumParams(); ++i) {
                    record_win64_arg(callee->getParamDecl(i)->getType(), i, 0, call_bytes);
                }
            }
            outgoing_args.emplace_back(effective_range(del), call_bytes);
            full_expr_outgoing_bytes = saturating_add_u64(full_expr_outgoing_bytes, call_bytes);
            if (full_expr_outgoing_bytes > max_outgoing_bytes) {
                max_outgoing_bytes = full_expr_outgoing_bytes;
            }
        }

        void record_win64_destructor(QualType type, SourceRange range) {
            if (type.isNull()) return;
            type = ctx.getBaseElementType(type).getCanonicalType().getUnqualifiedType();
            const CXXRecordDecl* rec = type->getAsCXXRecordDecl();
            if (!rec || !rec->isCompleteDefinition() || rec->hasTrivialDestructor()) return;
            const CXXDestructorDecl* dtor = rec->getDestructor();
            if (!dtor) return;
            const auto& target = ctx.getTargetInfo().getTriple();
            if (dtor->getType()->castAs<FunctionType>()->getCallConv() != CC_Win64 &&
                !(target.getArch() == llvm::Triple::x86_64 && target.isOSWindows() &&
                  dtor->getType()->castAs<FunctionType>()->getCallConv() != CC_X86_64SysV)) {
                return;
            }
            constexpr uint64_t call_bytes = 32;  // Microsoft x64 shadow space.
            outgoing_args.emplace_back(range, call_bytes);
            // Destructors run sequentially, and their outgoing area can reuse
            // the same shadow space as any constructor or call in the expression.
            max_outgoing_bytes = std::max(max_outgoing_bytes, call_bytes);
        }

        void record_win64_cleanup(const CleanupAttr* attr, SourceRange range) {
            if (!attr) return;
            const FunctionDecl* fn = attr->getFunctionDecl();
            if (!fn) return;
            const auto& target = ctx.getTargetInfo().getTriple();
            if (fn->getType()->castAs<FunctionType>()->getCallConv() != CC_Win64 &&
                !(target.getArch() == llvm::Triple::x86_64 && target.isOSWindows() &&
                  fn->getType()->castAs<FunctionType>()->getCallConv() != CC_X86_64SysV)) {
                return;
            }
            constexpr uint64_t call_bytes = 32;  // Microsoft x64 shadow space.
            outgoing_args.emplace_back(range, call_bytes);
            max_outgoing_bytes = std::max(max_outgoing_bytes, call_bytes);
        }

        void record_var(const VarDecl* var, bool is_param) {
            if (!var || var->isInvalidDecl() || !seen.insert(var).second) return;
            const QualType t = var->getType();
            if (t.isNull() || t->isDependentType() || t->isIncompleteType() ||
                t->isVariablyModifiedType() || type_contains_vla(t)) {
                return;
            }
            uint64_t bytes = 0;
            if (t->isReferenceType()) {
                if (const auto sz = ctx.getTypeSizeInCharsIfKnown(ctx.VoidPtrTy)) {
                    bytes = static_cast<uint64_t>(sz->getQuantity());
                }
            } else {
                if (const auto sz = ctx.getTypeSizeInCharsIfKnown(t)) {
                    bytes = static_cast<uint64_t>(sz->getQuantity());
                } else {
                    return;
                }
                const int64_t raw_align = ctx.getDeclAlign(var).getQuantity();
                if (raw_align > 0) {
                    const uint64_t align = static_cast<uint64_t>(raw_align);
                    bytes = align_up_saturating(bytes, align);
                    if (align > max_align) max_align = align;
                }
            }
            locals.emplace_back(var, bytes);
            if (is_param) params.insert(var);
            total_bytes = saturating_add_u64(total_bytes, bytes);
        }

    public:
        std::vector<std::pair<const VarDecl*, uint64_t>> locals;
        std::vector<std::pair<SourceRange, uint64_t>> temporaries;
        std::vector<std::pair<SourceRange, uint64_t>> outgoing_args;
        std::vector<const CXXConstructorDecl*> nested_defaulted_ctors;
        llvm::DenseSet<const VarDecl*> params;
        uint64_t total_bytes = 0;
        uint64_t full_expr_outgoing_bytes = 0;
        uint64_t max_outgoing_bytes = 0;
        uint64_t max_align = 0;
        bool in_full_expr = false;

        uint64_t effective_total_bytes() const {
            const uint64_t realign_pad =
                max_align > kBaseStackAlign ? (max_align - kBaseStackAlign) : 0;
            uint64_t total = saturating_add_u64(total_bytes, max_outgoing_bytes);
            total = saturating_add_u64(total, realign_pad);
            // The SysV x86-64 ABI reserves 176 bytes for the general-purpose
            // and vector argument register save areas when va_start is used.
            if (sysv_x86_64 && has_sysv_va_start) {
                total = saturating_add_u64(total, 176);
            }
            return total;
        }

        explicit FrameSizeCollector(ASTContext& ctx, bool sysv_x86_64, bool function_is_variadic)
            : ctx(ctx), sysv_x86_64(sysv_x86_64), function_is_variadic(function_is_variadic) {}

        void record_win64_subobject_destructors(const CXXDestructorDecl* dtor) {
            if (!dtor) return;
            const CXXRecordDecl* rec = dtor->getParent();
            if (!rec || !rec->isCompleteDefinition() || rec->isUnion()) return;
            for (const auto& base : rec->bases()) {
                if (!base.isVirtual()) {
                    record_win64_destructor(base.getType(), dtor->getLocation());
                }
            }
            for (const auto& base : rec->vbases()) {
                record_win64_destructor(base.getType(), dtor->getLocation());
            }
            for (const FieldDecl* field : rec->fields()) {
                if (!field->isUnnamedBitField()) {
                    record_win64_destructor(field->getType(), dtor->getLocation());
                }
            }
        }

        bool TraverseStmt(Stmt* s) {
            if (!s) return true;
            if (isa<Expr>(s) && !in_full_expr) {
                llvm::SaveAndRestore<bool> saved_in(in_full_expr, true);
                llvm::SaveAndRestore<uint64_t> saved_bytes(full_expr_outgoing_bytes, 0);
                return RecursiveASTVisitor<FrameSizeCollector>::TraverseStmt(s);
            }
            return RecursiveASTVisitor<FrameSizeCollector>::TraverseStmt(s);
        }

        bool TraverseConstantExpr(ConstantExpr* expr) {
            if (!expr || expr->isImmediateInvocation()) return true;
            return RecursiveASTVisitor<FrameSizeCollector>::TraverseConstantExpr(expr);
        }

        bool TraverseStaticAssertDecl(StaticAssertDecl*) { return true; }

        bool TraverseVarDecl(VarDecl* var) {
            if (var && var->isConstexpr() && var->hasInit()) {
                // A constexpr initializer is evaluated at compile time. Keep
                // VisitVarDecl's accounting for the declared object's storage,
                // but do not count its initializer's temporary objects or calls.
                return WalkUpFromVarDecl(var);
            }
            return RecursiveASTVisitor<FrameSizeCollector>::TraverseVarDecl(var);
        }

        bool TraverseIfStmt(IfStmt* ifs) {
            if (!ifs) return true;
            Stmt* runtime_branch = nullptr;
            if (select_runtime_if_branch(ifs, ctx, runtime_branch)) {
                if (ifs->isConstexpr()) {
                    if (ifs->getInit() && !TraverseStmt(ifs->getInit())) return false;
                    if (ifs->getConditionVariableDeclStmt() &&
                        !TraverseStmt(ifs->getConditionVariableDeclStmt())) {
                        return false;
                    }
                }
                return TraverseStmt(runtime_branch);
            }
            return RecursiveASTVisitor<FrameSizeCollector>::TraverseIfStmt(ifs);
        }

        bool TraverseConditionalOperator(ConditionalOperator* cond) {
            if (!cond) return true;
            if (cond->getCond() && !TraverseStmt(cond->getCond())) return false;
            bool cond_val = false;
            if (CallCollector::eval_const_bool(cond->getCond(), ctx, cond_val)) {
                Expr* taken = cond_val ? cond->getTrueExpr() : cond->getFalseExpr();
                return !taken || TraverseStmt(taken);
            }
            if (cond->getTrueExpr() && !TraverseStmt(cond->getTrueExpr())) return false;
            return !cond->getFalseExpr() || TraverseStmt(cond->getFalseExpr());
        }

        bool TraverseBinaryConditionalOperator(BinaryConditionalOperator* bcond) {
            if (!bcond) return true;
            if (bcond->getCommon() && !TraverseStmt(bcond->getCommon())) return false;
            bool cond_val = false;
            if (CallCollector::eval_const_bool(bcond->getCommon(), ctx, cond_val) && cond_val) {
                return true;
            }
            return !bcond->getFalseExpr() || TraverseStmt(bcond->getFalseExpr());
        }

        bool TraverseBinaryOperator(BinaryOperator* bo) {
            if (!bo) return true;
            if (bo->getOpcode() != BO_LAnd && bo->getOpcode() != BO_LOr) {
                return RecursiveASTVisitor<FrameSizeCollector>::TraverseBinaryOperator(bo);
            }
            if (bo->getLHS() && !TraverseStmt(bo->getLHS())) return false;
            bool lhs_val = false;
            if (CallCollector::eval_const_bool(bo->getLHS(), ctx, lhs_val) &&
                ((bo->getOpcode() == BO_LAnd && !lhs_val) ||
                 (bo->getOpcode() == BO_LOr && lhs_val))) {
                return true;
            }
            return !bo->getRHS() || TraverseStmt(bo->getRHS());
        }

        bool TraverseFunctionDecl(FunctionDecl*) { return true; }
        bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
        bool TraverseLambdaExpr(LambdaExpr* lam) {
            if (!lam) return true;
            // Capture initializers execute in the enclosing caller; the lambda
            // call operator body is analyzed as its own function.
            for (Expr* init : lam->capture_inits()) {
                if (init) traverse_ctor_init(init);
            }
            if (lam->isPRValue() && !lam->getType().isNull() && !is_elided_prvalue_result(lam)) {
                record_prvalue_temp(lam);
            }
            return true;
        }
        bool TraverseBlockDecl(BlockDecl*) { return true; }
        bool TraverseTypeLoc(TypeLoc, bool = true) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseCXXRewrittenBinaryOperator(CXXRewrittenBinaryOperator* rbo) {
            return !rbo || TraverseStmt(rbo->getSemanticForm());
        }
        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* e) {
            if (!e) return true;
            if (e->getKind() == UETT_SizeOf || e->getKind() == UETT_AlignOf ||
                e->getKind() == UETT_PreferredAlignOf) {
                return true;
            }
            return RecursiveASTVisitor<FrameSizeCollector>::TraverseUnaryExprOrTypeTraitExpr(e);
        }
        bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
            if (!e || !e->isPotentiallyEvaluated()) return true;
            return RecursiveASTVisitor<FrameSizeCollector>::TraverseCXXTypeidExpr(e);
        }
        bool TraverseRequiresExpr(RequiresExpr*) { return true; }
        bool traverse_range_for_decl_stmt(Stmt* st) {
            if (!st) return true;
            if (auto* ds = dyn_cast<DeclStmt>(st)) {
                for (Decl* d : ds->decls()) {
                    if (auto* var = dyn_cast<VarDecl>(d)) {
                        if (var->hasLocalStorage() && !isa<ParmVarDecl>(var)) {
                            record_var(var, /*is_param=*/false);
                        }
                        if (var->getInit() && !TraverseStmt(var->getInit())) return false;
                    }
                }
                return true;
            }
            return TraverseStmt(st);
        }
        bool TraverseCXXForRangeStmt(CXXForRangeStmt* s) {
            if (!s) return true;
            if (s->getInit() && !TraverseStmt(s->getInit())) return false;
            if (!traverse_range_for_decl_stmt(s->getRangeStmt())) return false;
            if (!traverse_range_for_decl_stmt(s->getBeginStmt())) return false;
            if (!traverse_range_for_decl_stmt(s->getEndStmt())) return false;
            if (s->getCond() && !TraverseStmt(s->getCond())) return false;
            if (s->getInc() && !TraverseStmt(s->getInc())) return false;
            if (s->getLoopVarStmt() && !TraverseStmt(s->getLoopVarStmt())) return false;
            if (s->getBody() && !TraverseStmt(s->getBody())) return false;
            return true;
        }
        bool TraverseInitListExpr(InitListExpr* ile) {
            if (!ile) return true;
            InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) sem = ile;
            for (Stmt* child : sem->inits()) {
                if (child && !TraverseStmt(child)) return false;
            }
            if (Expr* filler = sem->getArrayFiller()) {
                if (!TraverseStmt(filler)) return false;
            }
            if (ile->isPRValue() && !ile->getType().isNull() &&
                (ile->getType()->isRecordType() || ile->getType()->isArrayType()) &&
                !is_elided_prvalue_result(ile)) {
                record_prvalue_temp(ile);
            }
            return true;
        }
        bool TraverseCXXParenListInitExpr(CXXParenListInitExpr* ple) {
            if (!ple) return true;
            for (Expr* child : ple->getInitExprs()) {
                if (child && !TraverseStmt(child)) return false;
            }
            if (Expr* filler = ple->getArrayFiller()) {
                if (!TraverseStmt(filler)) return false;
            }
            if (ple->isPRValue() && !ple->getType().isNull() &&
                (ple->getType()->isRecordType() || ple->getType()->isArrayType()) &&
                !is_elided_prvalue_result(ple)) {
                record_prvalue_temp(ple);
            }
            return true;
        }
        bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* dae) {
            if (!dae || !dae->getExpr()) return true;
            const ParmVarDecl* param = dae->getParam();
            if (param && !active_default_args.insert(param).second) return true;
            const SourceRange used_range =
                !default_arg_range.isValid() && dae->getUsedLocation().isValid()
                    ? SourceRange(dae->getUsedLocation())
                    : default_arg_range;
            llvm::SaveAndRestore<SourceRange> saved_range(default_arg_range, used_range);
            llvm::SaveAndRestore<uint64_t> saved_instance(current_eval_instance_id,
                                                          next_eval_instance_id++);
            llvm::SaveAndRestore<const Expr*> saved_root(current_ctor_init_root, dae->getExpr());
            const bool ok = TraverseStmt(dae->getExpr());
            if (param) active_default_args.erase(param);
            return ok;
        }
        bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
            if (!die || !die->getExpr()) return true;
            const FieldDecl* field = die->getField();
            if (field && !active_default_inits.insert(field).second) return true;
            const SourceRange used_range =
                !default_arg_range.isValid() && die->getUsedLocation().isValid()
                    ? SourceRange(die->getUsedLocation())
                    : default_arg_range;
            llvm::SaveAndRestore<SourceRange> saved_range(default_arg_range, used_range);
            llvm::SaveAndRestore<uint64_t> saved_instance(current_eval_instance_id,
                                                          next_eval_instance_id++);
            llvm::SaveAndRestore<const Expr*> saved_root(current_ctor_init_root, die->getExpr());
            const bool ok = TraverseStmt(die->getExpr());
            if (field) active_default_inits.erase(field);
            return ok;
        }

        void add_param(const ParmVarDecl* param) {
            record_var(param, /*is_param=*/true);
            if (ctx.getTargetInfo().getCXXABI().areArgsDestroyedLeftToRightInCallee()) {
                record_win64_destructor(param->getType(), param->getSourceRange());
            }
        }

        void traverse_ctor_init(Expr* init_expr) {
            if (!init_expr) return;
            llvm::SaveAndRestore<const Expr*> saved(current_ctor_init_root, init_expr);
            TraverseStmt(init_expr);
        }

        bool VisitVarDecl(VarDecl* var) {
            if (!var || isa<ParmVarDecl>(var) || !var->hasLocalStorage() ||
                var->getStorageDuration() != SD_Automatic) {
                return true;
            }
            record_var(var, /*is_param=*/false);
            record_win64_destructor(var->getType(), var->getSourceRange());
            record_win64_cleanup(var->getAttr<CleanupAttr>(), var->getSourceRange());
            return true;
        }

        bool VisitMaterializeTemporaryExpr(MaterializeTemporaryExpr* mte) {
            if (!mte || !seen_temps.insert({mte, current_eval_instance_id}).second) return true;
            const StorageDuration sd = mte->getStorageDuration();
            if (sd != SD_FullExpression && sd != SD_Automatic) return true;
            // Full-expression temporaries with non-trivial destructors are
            // represented by CXXBindTemporaryExpr, visited below. Materialized
            // automatic temporaries need accounting here for lifetime extension.
            if (sd == SD_Automatic) {
                record_win64_destructor(mte->getType(), mte->getSourceRange());
            }
            uint64_t bytes = 0;
            if (!size_and_align_for_type(mte->getType(), bytes)) return true;
            temporaries.emplace_back(effective_range(mte), bytes);
            if (sd == SD_FullExpression) {
                full_expr_outgoing_bytes = saturating_add_u64(full_expr_outgoing_bytes, bytes);
                if (full_expr_outgoing_bytes > max_outgoing_bytes) {
                    max_outgoing_bytes = full_expr_outgoing_bytes;
                }
            } else {
                total_bytes = saturating_add_u64(total_bytes, bytes);
            }
            return true;
        }

        bool VisitCXXBindTemporaryExpr(CXXBindTemporaryExpr* bind) {
            if (!bind) return true;
            record_win64_destructor(bind->getType(), bind->getSourceRange());
            return true;
        }

        bool VisitCallExpr(CallExpr* call) {
            if (!call) return true;
            const FunctionDecl* callee = call->getDirectCallee();
            if (sysv_x86_64 && function_is_variadic && callee &&
                callee->getBuiltinID() == Builtin::BI__builtin_va_start) {
                has_sysv_va_start = true;
            }
            const FunctionProtoType* indirect_proto =
                callee ? nullptr : resolve_indirect_proto(call->getCallee());
            const CallingConv call_conv =
                callee ? callee->getType()->castAs<FunctionType>()->getCallConv()
                       : (indirect_proto ? indirect_proto->getCallConv() : CC_C);
            const auto& target = ctx.getTargetInfo().getTriple();
            const bool is_win64_abi = call_conv == CC_Win64 ||
                (target.getArch() == llvm::Triple::x86_64 && target.isOSWindows() &&
                 call_conv != CC_X86_64SysV);
            if (is_win64_abi) {
                record_win64_call(call, callee, indirect_proto);
                if (call->isPRValue() && !call->getType().isNull() &&
                    !call->getType()->isVoidType() && !is_elided_prvalue_result(call)) {
                    record_prvalue_temp(call);
                }
                return true;
            }
            CallArgRegs regs;
            const bool is_unsupported_abi = target.getArch() != llvm::Triple::x86_64;
            uint64_t call_bytes = 0;
            unsigned hidden_stack_args = 0;
            const QualType return_ty = call->getCallReturnType(ctx);
            const bool has_indirect_result = !call->isTypeDependent() &&
                (is_unsupported_abi
                    ? (!return_ty.isNull() && return_ty->isRecordType())
                    : returns_indirectly(return_ty));
            if (has_indirect_result) {
                regs.gpr_used = 1;  // Hidden indirect-result pointer.
                if (is_unsupported_abi) ++hidden_stack_args;
            }
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                const CXXMethodDecl* md = mcall->getMethodDecl();
                if (!md || !md->isStatic()) {
                    ++regs.gpr_used;
                    if (is_unsupported_abi) ++hidden_stack_args;
                }
            }
            if (is_unsupported_abi) {
                if (const auto* op_call = dyn_cast<CXXOperatorCallExpr>(call)) {
                    const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
                    unsigned object_param_idx = 0;
                    if (method && !method->isStatic() &&
                        !method->isExplicitObjectMemberFunction() &&
                        op_call->getNumArgs() > 0 &&
                        !operator_call_param_index(op_call, callee, 0, object_param_idx)) {
                        ++hidden_stack_args;
                    }
                }
            }
            if (is_unsupported_abi) {
                // The register estimator below models the System V x86-64 ABI.
                // For other targets, conservatively place every argument on the
                // outgoing stack rather than assuming x86-64 register budgets.
                regs.gpr_used = CallArgRegs::kMaxGprArgs;
                regs.fp_used = CallArgRegs::kMaxFpArgs;
                record_conservative_hidden_args(call, hidden_stack_args, call_bytes);
            }
            unsigned hidden_object_size_args = 0;
            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                const Expr* arg = call->getArg(i);
                QualType param_ty;
                const ParmVarDecl* param = nullptr;
                if (callee) {
                    unsigned pidx = i;
                    const auto* op_call = dyn_cast<CXXOperatorCallExpr>(call);
                    const auto* method = dyn_cast<CXXMethodDecl>(callee);
                    const bool is_static_subscript = op_call && method && method->isStatic() &&
                        op_call->getOperator() == OO_Subscript;
                    if (op_call &&
                        !operator_call_param_index(op_call, callee, i, pidx)) {
                        if (is_static_subscript) continue;
                        if (method && !method->isStatic()) {
                            if (regs.gpr_used < CallArgRegs::kMaxGprArgs) ++regs.gpr_used;
                        }
                        continue;
                    }
                    if (pidx < callee->getNumParams()) {
                        param = callee->getParamDecl(pidx);
                        param_ty = param->getType();
                    }
                } else if (indirect_proto && i < indirect_proto->getNumParams()) {
                    param_ty = indirect_proto->getParamType(i);
                }
                record_outgoing_arg(arg, param_ty, regs, call_bytes, call);
                if (has_hidden_object_size_arg(param)) {
                    if (is_unsupported_abi) {
                        ++hidden_object_size_args;
                    } else {
                        record_hidden_size_arg(arg, regs, call_bytes, call);
                    }
                }
            }
            if (is_unsupported_abi && hidden_object_size_args != 0) {
                record_conservative_hidden_args(call, hidden_object_size_args, call_bytes);
            }
            full_expr_outgoing_bytes =
                saturating_add_u64(full_expr_outgoing_bytes, call_bytes);
            if (full_expr_outgoing_bytes > max_outgoing_bytes) {
                max_outgoing_bytes = full_expr_outgoing_bytes;
            }
            if (call->isPRValue() && !call->getType().isNull() && !call->getType()->isVoidType() &&
                !is_elided_prvalue_result(call)) {
                record_prvalue_temp(call);
            }
            return true;
        }

        bool VisitCXXDeleteExpr(CXXDeleteExpr* del) {
            if (!del) return true;
            // A deleted object's destructor and its deallocation function can
            // use different calling conventions. Account for the destructor
            // independently; its outgoing area can be reused by operator delete.
            if (!del->getOperatorDelete() ||
                !del->getOperatorDelete()->isDestroyingOperatorDelete()) {
                record_win64_destructor(del->getDestroyedType(), effective_range(del));
            }
            const CallingConv call_conv = del->getOperatorDelete()
                ? del->getOperatorDelete()->getType()->castAs<FunctionType>()->getCallConv()
                : CC_C;
            const auto& target = ctx.getTargetInfo().getTriple();
            if (call_conv == CC_Win64 ||
                (target.getArch() == llvm::Triple::x86_64 && target.isOSWindows() &&
                 call_conv != CC_X86_64SysV)) {
                record_win64_delete(del);
            }
            return true;
        }

        bool VisitCXXNewExpr(CXXNewExpr* ne) {
            if (!ne) return true;
            const FunctionDecl* op_new = ne->getOperatorNew();
            const unsigned first_placement_param = 1 + (ne->passAlignment() ? 1 : 0);
            const CallingConv call_conv = op_new
                ? op_new->getType()->castAs<FunctionType>()->getCallConv() : CC_C;
            const auto& target = ctx.getTargetInfo().getTriple();
            const bool is_win64_abi = call_conv == CC_Win64 ||
                (target.getArch() == llvm::Triple::x86_64 && target.isOSWindows() &&
                 call_conv != CC_X86_64SysV);
            if (op_new && is_win64_abi) {
                uint64_t call_bytes = 32;  // Microsoft x64 shadow space.
                unsigned hidden_object_size_slots = 0;
                for (unsigned i = 0; i < ne->getNumPlacementArgs(); ++i) {
                    const unsigned pidx = first_placement_param + i;
                    const QualType param_ty = pidx < op_new->getNumParams()
                        ? op_new->getParamDecl(pidx)->getType()
                        : ne->getPlacementArg(i)->getType();
                    const unsigned slot_index = pidx + hidden_object_size_slots;
                    record_win64_arg(param_ty, slot_index, 0, call_bytes);
                    const ParmVarDecl* param = pidx < op_new->getNumParams()
                        ? op_new->getParamDecl(pidx) : nullptr;
                    if (has_hidden_object_size_arg(param)) {
                        record_win64_arg(ctx.getSizeType(), slot_index + 1, 0, call_bytes);
                        ++hidden_object_size_slots;
                    }
                }
                outgoing_args.emplace_back(effective_range(ne), call_bytes);
                full_expr_outgoing_bytes =
                    saturating_add_u64(full_expr_outgoing_bytes, call_bytes);
                if (full_expr_outgoing_bytes > max_outgoing_bytes) {
                    max_outgoing_bytes = full_expr_outgoing_bytes;
                }
                return true;
            }
            const bool is_unsupported_abi =
                ctx.getTargetInfo().getTriple().getArch() != llvm::Triple::x86_64;
            if (ne->getNumPlacementArgs() == 0 && !is_unsupported_abi) return true;
            CallArgRegs regs;
            regs.gpr_used = !is_unsupported_abi
                ? first_placement_param : CallArgRegs::kMaxGprArgs;
            if (is_unsupported_abi) {
                regs.fp_used = CallArgRegs::kMaxFpArgs;
            }
            uint64_t call_bytes = 0;
            if (is_unsupported_abi) {
                // Allocation calls always pass size, and over-aligned calls also
                // pass alignment, before any placement arguments.
                record_conservative_hidden_args(ne, first_placement_param, call_bytes);
            }
            unsigned hidden_object_size_args = 0;
            for (unsigned i = 0; i < ne->getNumPlacementArgs(); ++i) {
                const Expr* arg = ne->getPlacementArg(i);
                const unsigned pidx = first_placement_param + i;
                const QualType param_ty =
                    (op_new && pidx < op_new->getNumParams())
                        ? op_new->getParamDecl(pidx)->getType()
                        : QualType();
                record_outgoing_arg(arg, param_ty, regs, call_bytes, ne);
                if (op_new && pidx < op_new->getNumParams() &&
                    has_hidden_object_size_arg(op_new->getParamDecl(pidx))) {
                    if (is_unsupported_abi) ++hidden_object_size_args;
                    else record_hidden_size_arg(arg, regs, call_bytes, ne);
                }
            }
            if (is_unsupported_abi && hidden_object_size_args != 0) {
                record_conservative_hidden_args(ne, hidden_object_size_args, call_bytes);
            }
            full_expr_outgoing_bytes =
                saturating_add_u64(full_expr_outgoing_bytes, call_bytes);
            if (full_expr_outgoing_bytes > max_outgoing_bytes) {
                max_outgoing_bytes = full_expr_outgoing_bytes;
            }
            return true;
        }

        bool VisitCXXConstructExpr(CXXConstructExpr* ce) {
            if (!ce) return true;
            const CXXConstructorDecl* ctor = ce->getConstructor();
            if (!ctor) return true;
            if (ctor->isDefaulted() && !ctor->isTrivial() && !ctor->isDeleted()) {
                nested_defaulted_ctors.push_back(ctor);
            }
            if (ce->isPRValue() && !is_elided_prvalue_result(ce)) {
                record_prvalue_temp(ce);
            }
            // Itanium base-subobject constructors for classes with virtual
            // bases receive a hidden VTT pointer after `this`.
            const CXXConstructionKind construction_kind = ce->getConstructionKind();
            const bool has_vtt = ctx.getTargetInfo().getCXXABI().isItaniumFamily() &&
                (construction_kind == CXXConstructionKind::NonVirtualBase ||
                 construction_kind == CXXConstructionKind::VirtualBase) &&
                ctor->getParent()->getNumVBases() != 0;
            if (ctor->getType()->castAs<FunctionType>()->getCallConv() == CC_Win64 ||
                (ctx.getTargetInfo().getTriple().getArch() == llvm::Triple::x86_64 &&
                 ctx.getTargetInfo().getTriple().isOSWindows() &&
                 ctor->getType()->castAs<FunctionType>()->getCallConv() != CC_X86_64SysV)) {
                uint64_t call_bytes = 32;  // Microsoft x64 shadow space.
                unsigned hidden_object_size_slots = 0;
                // Constructors pass `this` in the first Win64 argument slot.
                for (unsigned i = 0; i < ce->getNumArgs(); ++i) {
                    const QualType param_ty = i < ctor->getNumParams()
                        ? ctor->getParamDecl(i)->getType() : ce->getArg(i)->getType();
                    const unsigned slot_index = i + hidden_object_size_slots;
                    record_win64_arg(param_ty, slot_index,
                                     1 + static_cast<unsigned>(has_vtt), call_bytes);
                    const ParmVarDecl* param = i < ctor->getNumParams()
                        ? ctor->getParamDecl(i) : nullptr;
                    if (has_hidden_object_size_arg(param)) {
                        record_win64_arg(ctx.getSizeType(), slot_index + 1,
                                         1 + static_cast<unsigned>(has_vtt), call_bytes);
                        ++hidden_object_size_slots;
                    }
                }
                // Microsoft x64 adds a hidden most-derived flag after the
                // explicit arguments of constructors for classes with virtual
                // bases. It occupies the next ABI slot and can spill to the
                // caller's stack even though it is not present in the AST.
                if (ctx.getTargetInfo().getTriple().isWindowsMSVCEnvironment() &&
                    ctor->getParent()->getNumVBases() != 0) {
                    record_win64_arg(ctx.IntTy,
                                     ce->getNumArgs() + hidden_object_size_slots,
                                     1, call_bytes);
                }
                full_expr_outgoing_bytes =
                    saturating_add_u64(full_expr_outgoing_bytes, call_bytes);
                if (full_expr_outgoing_bytes > max_outgoing_bytes) {
                    max_outgoing_bytes = full_expr_outgoing_bytes;
                }
                return true;
            }
            const bool is_unsupported_abi =
                ctx.getTargetInfo().getTriple().getArch() != llvm::Triple::x86_64;
            if (!is_unsupported_abi && ctor->isCopyOrMoveConstructor() && !ctor->isVariadic() &&
                ctor->getNumParams() <= 1 && ce->getNumArgs() <= 1) {
                return true;
            }
            CallArgRegs regs;
            regs.gpr_used = 1;  // Implicit `this` pointer.
            if (has_vtt) ++regs.gpr_used;
            uint64_t call_bytes = 0;
            if (is_unsupported_abi) {
                regs.gpr_used = CallArgRegs::kMaxGprArgs;
                regs.fp_used = CallArgRegs::kMaxFpArgs;
                record_conservative_hidden_args(ce, 1 + static_cast<unsigned>(has_vtt), call_bytes);
            }
            unsigned hidden_object_size_args = 0;
            for (unsigned i = 0; i < ce->getNumArgs(); ++i) {
                const Expr* arg = ce->getArg(i);
                const QualType param_ty =
                    i < ctor->getNumParams() ? ctor->getParamDecl(i)->getType() : QualType();
                record_outgoing_arg(arg, param_ty, regs, call_bytes, ce);
                if (i < ctor->getNumParams() &&
                    has_hidden_object_size_arg(ctor->getParamDecl(i))) {
                    if (is_unsupported_abi) ++hidden_object_size_args;
                    else record_hidden_size_arg(arg, regs, call_bytes, ce);
                }
            }
            if (is_unsupported_abi && hidden_object_size_args != 0) {
                record_conservative_hidden_args(ce, hidden_object_size_args, call_bytes);
            }
            full_expr_outgoing_bytes =
                saturating_add_u64(full_expr_outgoing_bytes, call_bytes);
            if (full_expr_outgoing_bytes > max_outgoing_bytes) {
                max_outgoing_bytes = full_expr_outgoing_bytes;
            }
            return true;
        }
    };

    static void compute_sccs_iterative(unsigned n,
                                       const std::vector<std::vector<unsigned>>& adj,
                                       std::vector<int>& scc_id,
                                       std::vector<std::vector<unsigned>>& sccs) {
        scc_id.assign(n, -1);
        std::vector<int> disc(n, -1);
        std::vector<int> low(n, -1);
        std::vector<bool> on_stack(n, false);
        std::vector<unsigned> tarjan_stack;
        int timer = 0;

        struct Frame {
            unsigned v;
            size_t next_idx;
        };
        std::vector<Frame> call_stack;

        for (unsigned start = 0; start < n; ++start) {
            if (disc[start] != -1) continue;
            disc[start] = low[start] = timer++;
            tarjan_stack.push_back(start);
            on_stack[start] = true;
            call_stack.push_back({start, 0});

            while (!call_stack.empty()) {
                Frame& f = call_stack.back();
                const unsigned v = f.v;
                if (f.next_idx < adj[v].size()) {
                    const unsigned w = adj[v][f.next_idx++];
                    if (disc[w] == -1) {
                        disc[w] = low[w] = timer++;
                        tarjan_stack.push_back(w);
                        on_stack[w] = true;
                        call_stack.push_back({w, 0});
                    } else if (on_stack[w]) {
                        low[v] = std::min(low[v], disc[w]);
                    }
                } else {
                    if (low[v] == disc[v]) {
                        const int id = static_cast<int>(sccs.size());
                        std::vector<unsigned> comp;
                        while (true) {
                            const unsigned w = tarjan_stack.back();
                            tarjan_stack.pop_back();
                            on_stack[w] = false;
                            scc_id[w] = id;
                            comp.push_back(w);
                            if (w == v) break;
                        }
                        sccs.push_back(std::move(comp));
                    }
                    call_stack.pop_back();
                    if (!call_stack.empty()) {
                        low[call_stack.back().v] = std::min(low[call_stack.back().v], low[v]);
                    }
                }
            }
        }
    }

    static bool has_cycle_iterative(unsigned n, const std::vector<std::vector<unsigned>>& adj) {
        // 0 = unvisited, 1 = on current path, 2 = finished.
        std::vector<unsigned char> color(n, 0);
        std::vector<std::pair<unsigned, size_t>> st;
        for (unsigned start = 0; start < n; ++start) {
            if (color[start] != 0) continue;
            color[start] = 1;
            st.emplace_back(start, 0);
            while (!st.empty()) {
                auto& [v, idx] = st.back();
                if (idx < adj[v].size()) {
                    const unsigned w = adj[v][idx++];
                    if (color[w] == 1) return true;
                    if (color[w] == 0) {
                        color[w] = 1;
                        st.emplace_back(w, 0);
                    }
                } else {
                    color[v] = 2;
                    st.pop_back();
                }
            }
        }
        return false;
    }

    static bool func_decl_may_throw(const FunctionDecl* fn) {
        if (!fn) return false;
        if (const auto* fpt = fn->getType()->getAs<FunctionProtoType>()) {
            return !fpt->isNothrow();
        }
        return true;
    }

    static bool type_has_auto_dtor(ASTContext& ctx, QualType type) {
        if (type.isNull()) return false;
        type = ctx.getBaseElementType(type).getCanonicalType().getUnqualifiedType();
        if (type->isDependentType() || type->isIncompleteType() || type->isPointerType() ||
            type->isReferenceType()) {
            return false;
        }
        const CXXRecordDecl* rec = type->getAsCXXRecordDecl();
        return rec && rec->isCompleteDefinition() && !rec->hasTrivialDestructor();
    }

    static bool type_dtor_may_throw(ASTContext& ctx, QualType type) {
        if (type.isNull()) return false;
        type = ctx.getBaseElementType(type).getCanonicalType().getUnqualifiedType();
        if (type->isDependentType() || type->isIncompleteType() || type->isPointerType() ||
            type->isReferenceType()) {
            return false;
        }
        const CXXRecordDecl* rec = type->getAsCXXRecordDecl();
        if (!rec || !rec->isCompleteDefinition() || rec->hasTrivialDestructor()) {
            return false;
        }
        const CXXDestructorDecl* dtor = rec->getDestructor();
        if (!dtor) return false;
        if (const auto* fpt = dtor->getType()->getAs<FunctionProtoType>()) {
            return !fpt->isNothrow();
        }
        return true;
    }

    static bool delete_expr_may_throw(ASTContext& ctx, const CXXDeleteExpr* del) {
        if (!del) return false;
        if (const FunctionDecl* op_del = del->getOperatorDelete()) {
            if (const auto* fpt = op_del->getType()->getAs<FunctionProtoType>()) {
                if (!fpt->isNothrow()) return true;
            } else {
                return true;
            }
        }
        return !CallCollector::is_provably_null_pointer(del->getArgument(), ctx) &&
               type_dtor_may_throw(ctx, del->getDestroyedType());
    }

    static bool stmt_node_may_throw(ASTContext& ctx, const Stmt* s) {
        if (!s) return false;
        if (isa<CXXThrowExpr>(s)) return true;
        if (const auto* dc = dyn_cast<CXXDynamicCastExpr>(s);
            dc && !dc->getTypeAsWritten().isNull() &&
            dc->getTypeAsWritten()->isReferenceType()) {
            return true;
        }
        if (const auto* ti = dyn_cast<CXXTypeidExpr>(s);
            ti && !ti->isTypeOperand() && ti->isPotentiallyEvaluated()) {
            return true;
        }
        if (const auto* call = dyn_cast<CallExpr>(s)) {
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (const auto* fpt = callee->getType()->getAs<FunctionProtoType>()) {
                    return !fpt->isNothrow();
                }
                return true;
            }
            if (const Expr* ce = call->getCallee()) {
                QualType ct = ce->getType().getCanonicalType();
                if (ct->isPointerType() || ct->isReferenceType()) {
                    ct = ct->getPointeeType().getCanonicalType();
                }
                if (const auto* fpt = ct->getAs<FunctionProtoType>()) {
                    return !fpt->isNothrow();
                }
            }
            return true;
        }
        if (const auto* ctor_expr = dyn_cast<CXXConstructExpr>(s)) {
            if (const CXXConstructorDecl* ctor = ctor_expr->getConstructor()) {
                if (const auto* fpt = ctor->getType()->getAs<FunctionProtoType>()) {
                    return !fpt->isNothrow();
                }
            }
            return true;
        }
        if (const auto* ne = dyn_cast<CXXNewExpr>(s)) {
            if (const FunctionDecl* op_new = ne->getOperatorNew()) {
                if (const auto* fpt = op_new->getType()->getAs<FunctionProtoType>()) {
                    if (!fpt->isNothrow()) return true;
                } else {
                    return true;
                }
            } else {
                return true;
            }
            if (const CXXConstructExpr* ce = ne->getConstructExpr()) {
                if (const CXXConstructorDecl* ctor = ce->getConstructor()) {
                    if (const auto* fpt = ctor->getType()->getAs<FunctionProtoType>()) {
                        if (!fpt->isNothrow()) return true;
                    } else {
                        return true;
                    }
                }
            }
            return false;
        }
        if (const auto* del = dyn_cast<CXXDeleteExpr>(s)) {
            return delete_expr_may_throw(ctx, del);
        }
        return false;
    }

    static bool is_unevaluated_expr(const Stmt* s) {
        if (!s) return false;
        if (isa<CXXNoexceptExpr>(s) || isa<RequiresExpr>(s)) return true;
        if (const auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(s)) {
            return uett->getKind() == UETT_SizeOf || uett->getKind() == UETT_AlignOf ||
                   uett->getKind() == UETT_PreferredAlignOf;
        }
        if (const auto* ti = dyn_cast<CXXTypeidExpr>(s)) {
            return !ti->isPotentiallyEvaluated();
        }
        return false;
    }

    static bool default_expr_may_throw(ASTContext& ctx, const Stmt* s, unsigned depth) {
        if (!s || depth > 16 || is_unevaluated_expr(s)) return false;
        if (const auto* lam = dyn_cast<LambdaExpr>(s)) {
            for (const Expr* init : lam->capture_inits()) {
                if (default_expr_may_throw(ctx, init, depth + 1)) return true;
            }
            return false;
        }
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            return default_expr_may_throw(ctx, dae->getExpr(), depth + 1);
        }
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
            return default_expr_may_throw(ctx, die->getExpr(), depth + 1);
        }
        if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(s);
            bte && type_dtor_may_throw(ctx, bte->getType())) {
            return true;
        }
        if (stmt_node_may_throw(ctx, s)) return true;
        if (const auto* ile = dyn_cast<InitListExpr>(s)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) sem = ile;
            for (const Stmt* child : sem->inits()) {
                if (default_expr_may_throw(ctx, child, depth + 1)) return true;
            }
            return default_expr_may_throw(ctx, sem->getArrayFiller(), depth + 1);
        }
        if (const auto* rbo = dyn_cast<CXXRewrittenBinaryOperator>(s)) {
            return default_expr_may_throw(ctx, rbo->getSemanticForm(), depth + 1);
        }
        for (const Stmt* child : s->children()) {
            if (default_expr_may_throw(ctx, child, depth + 1)) return true;
        }
        return false;
    }

    static bool stmt_has_throwing_default(ASTContext& ctx, const Stmt* s, unsigned depth = 0) {
        if (!s || depth > 16 || is_unevaluated_expr(s)) return false;
        if (const auto* dae = dyn_cast<CXXDefaultArgExpr>(s)) {
            return default_expr_may_throw(ctx, dae->getExpr(), depth + 1);
        }
        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
            return default_expr_may_throw(ctx, die->getExpr(), depth + 1);
        }
        if (const auto* call = dyn_cast<CallExpr>(s)) {
            for (const Expr* arg : call->arguments()) {
                if (stmt_has_throwing_default(ctx, arg, depth + 1)) return true;
            }
            return false;
        }
        if (const auto* ctor_expr = dyn_cast<CXXConstructExpr>(s)) {
            for (const Expr* arg : ctor_expr->arguments()) {
                if (stmt_has_throwing_default(ctx, arg, depth + 1)) return true;
            }
            return false;
        }
        if (const auto* ile = dyn_cast<InitListExpr>(s)) {
            const InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
            if (!sem) sem = ile;
            for (const Stmt* child : sem->inits()) {
                if (stmt_has_throwing_default(ctx, child, depth + 1)) return true;
            }
            return stmt_has_throwing_default(ctx, sem->getArrayFiller(), depth + 1);
        }
        if (const auto* e = dyn_cast<Expr>(s)) {
            const Expr* stripped = strip_wrappers(e);
            if (stripped && stripped != e) {
                return stmt_has_throwing_default(ctx, stripped, depth + 1);
            }
        }
        return false;
    }

    static bool stmt_may_throw(ASTContext& ctx, const Stmt* s) {
        if (!s || is_unevaluated_expr(s)) return false;
        return stmt_node_may_throw(ctx, s) || stmt_has_throwing_default(ctx, s);
    }

    void analyze_function_calls(unsigned u,
                                const std::vector<CallEdge*>& out_edges) {
        const FunctionDecl* fn = funcs[u];
        Stmt* body = fn->getBody();
        if (!body) return;

        const std::optional<uint64_t> annot_max_depth = get_max_recursion_depth_annot(fn);
        if (annot_max_depth) {
            for (const ParmVarDecl* p : fn->parameters()) {
                uint64_t max_d = 0;
                if (is_recursion_budget_type(p->getType(), &max_d) && max_d > *annot_max_depth) {
                    report(fn->getLocation(),
                           "recursion_budget max depth " + std::to_string(max_d) +
                               " exceeds SAFECPP_MAX_RECURSION_DEPTH(" +
                               std::to_string(*annot_max_depth) + ")");
                }
            }
        }

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.AddInitializers = true;
        opts.AddStaticInitBranches = true;
        opts.setAlwaysAdd(Stmt::UnaryOperatorClass);
        opts.setAlwaysAdd(Stmt::CallExprClass);
        opts.setAlwaysAdd(Stmt::CXXMemberCallExprClass);
        opts.setAlwaysAdd(Stmt::CXXOperatorCallExprClass);
        opts.setAlwaysAdd(Stmt::CXXConstructExprClass);
        opts.setAlwaysAdd(Stmt::CXXBindTemporaryExprClass);
        opts.setAlwaysAdd(Stmt::CXXDynamicCastExprClass);
        opts.setAlwaysAdd(Stmt::CXXTypeidExprClass);
        std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, body, &context, opts);
        if (!cfg || cfg->size() > 4096) {
            for (CallEdge* e : out_edges) {
                e->failure_reason = "incomplete stack-safety CFG analysis (exceeded 4096 blocks)";
            }
            return;
        }

        FlowState entry_state;
        for (const ParmVarDecl* p : fn->parameters()) {
            if (is_recursion_budget_type(p->getType())) {
                BudgetFact bf;
                bf.origin = p;
                bf.strictly_smaller = false;
                bf.equals_origin = true;
                entry_state.budgets[p] = bf;
            } else if (is_tracked_int_param_type(p->getType())) {
                ParamIntState ist;
                const QualType qt = p->getType().getCanonicalType();
                ist.is_unsigned = qt->isUnsignedIntegerType();
                ist.bit_width = context.getIntWidth(qt);
                if (ist.is_unsigned) ist.proven_min = 0;
                ist.equals_entry = true;
                entry_state.param_ints[p] = ist;
            }
        }

        llvm::DenseSet<const Stmt*> cfg_stmts;
        llvm::DenseSet<const Expr*> exempted_addrof_exprs;
        for (const CFGBlock* block : *cfg) {
            if (!block) continue;
            for (const CFGElement& elem : *block) {
                if (auto cs = elem.getAs<CFGStmt>()) {
                    if (const Stmt* s = cs->getStmt()) {
                        cfg_stmts.insert(s);
                        const Expr* base = nullptr;
                        const Expr* arg = nullptr;
                        if (const auto* e = dyn_cast<Expr>(s);
                            e && is_try_descend_call(e, &base, &arg)) {
                            if (const Expr* unwrapped = strip_wrappers(arg)) {
                                exempted_addrof_exprs.insert(unwrapped);
                            }
                        }
                    }
                }
            }
        }

        const unsigned num_blocks = cfg->getNumBlockIDs();
        std::vector<const CFGBlock*> blocks_by_id(num_blocks, nullptr);
        llvm::DenseMap<const CXXTryStmt*, const CFGBlock*> try_dispatch_blocks;
        llvm::DenseMap<const CXXBindTemporaryExpr*, llvm::SmallVector<const CFGBlock*, 1>>
            temp_dtor_blocks;
        for (const CFGBlock* block : *cfg) {
            if (!block) continue;
            blocks_by_id[block->getBlockID()] = block;
            if (const auto* ts = dyn_cast_or_null<CXXTryStmt>(block->getTerminator().getStmt())) {
                try_dispatch_blocks[ts] = block;
            }
            if (context.getLangOpts().CXXExceptions) {
                for (const CFGElement& elem : *block) {
                    if (auto tdtor = elem.getAs<CFGTemporaryDtor>()) {
                        if (const CXXBindTemporaryExpr* temp = tdtor->getBindTemporaryExpr()) {
                            temp_dtor_blocks[temp].push_back(block);
                        }
                    }
                }
            }
        }
        llvm::DenseMap<const Stmt*, llvm::SmallVector<const CXXTryStmt*, 2>> stmt_enclosing_tries;
        llvm::DenseMap<const VarDecl*, llvm::SmallVector<const CXXTryStmt*, 2>> var_enclosing_tries;
        if (context.getLangOpts().CXXExceptions && !try_dispatch_blocks.empty()) {
            struct TryScopeCollector : public RecursiveASTVisitor<TryScopeCollector> {
                llvm::DenseMap<const Stmt*, llvm::SmallVector<const CXXTryStmt*, 2>>& out;
                llvm::DenseMap<const VarDecl*, llvm::SmallVector<const CXXTryStmt*, 2>>& var_out;
                llvm::SmallVector<const CXXTryStmt*, 4> active_tries;

                TryScopeCollector(
                    llvm::DenseMap<const Stmt*, llvm::SmallVector<const CXXTryStmt*, 2>>& out,
                    llvm::DenseMap<const VarDecl*, llvm::SmallVector<const CXXTryStmt*, 2>>&
                        var_out)
                    : out(out), var_out(var_out) {}

                bool TraverseFunctionDecl(FunctionDecl*) { return true; }
                bool TraverseCXXRecordDecl(CXXRecordDecl*) { return true; }
                bool TraverseBlockDecl(BlockDecl*) { return true; }
                bool TraverseTypeLoc(TypeLoc, bool = true) { return true; }
                bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
                bool TraverseRequiresExpr(RequiresExpr*) { return true; }
                bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* e) {
                    if (!e) return true;
                    if (e->getKind() == UETT_SizeOf || e->getKind() == UETT_AlignOf ||
                        e->getKind() == UETT_PreferredAlignOf) {
                        return true;
                    }
                    return RecursiveASTVisitor<TryScopeCollector>::TraverseUnaryExprOrTypeTraitExpr(
                        e);
                }
                bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
                    if (!e || !e->isPotentiallyEvaluated()) return true;
                    return RecursiveASTVisitor<TryScopeCollector>::TraverseCXXTypeidExpr(e);
                }
                bool TraverseLambdaExpr(LambdaExpr* lam) {
                    if (!lam) return true;
                    for (Expr* init : lam->capture_inits()) {
                        if (init && !TraverseStmt(init)) return false;
                    }
                    return true;
                }
                bool TraverseCXXTryStmt(CXXTryStmt* ts) {
                    if (!ts) return true;
                    active_tries.push_back(ts);
                    if (ts->getTryBlock() && !TraverseStmt(ts->getTryBlock())) return false;
                    active_tries.pop_back();
                    for (unsigned i = 0; i < ts->getNumHandlers(); ++i) {
                        if (ts->getHandler(i) && !TraverseStmt(ts->getHandler(i))) return false;
                    }
                    return true;
                }
                bool VisitDeclStmt(DeclStmt* ds) {
                    if (!ds || active_tries.empty()) return true;
                    for (const Decl* d : ds->decls()) {
                        if (const auto* var = dyn_cast<VarDecl>(d)) {
                            auto& vec = var_out[cast<VarDecl>(var->getCanonicalDecl())];
                            vec.assign(active_tries.begin(), active_tries.end());
                        }
                    }
                    return true;
                }
                bool TraverseStmt(Stmt* s) {
                    if (!s) return true;
                    if (!active_tries.empty() && !is_unevaluated_expr(s)) {
                        auto& vec = out[s];
                        vec.assign(active_tries.begin(), active_tries.end());
                    }
                    return RecursiveASTVisitor<TryScopeCollector>::TraverseStmt(s);
                }
            };
            TryScopeCollector try_collector(stmt_enclosing_tries, var_enclosing_tries);
            try_collector.TraverseStmt(body);
        }
        std::vector<std::vector<unsigned>> feasible_succs(num_blocks);
        std::vector<FlowState> in_states(num_blocks);
        std::vector<bool> visited(num_blocks, false);
        llvm::DenseSet<const CXXBindTemporaryExpr*> wl_constructed_temps;
        std::deque<const CFGBlock*> worklist;

        const CFGBlock& entry = cfg->getEntry();
        in_states[entry.getBlockID()] = entry_state;
        visited[entry.getBlockID()] = true;
        worklist.push_back(&entry);

        const size_t step_limit = static_cast<size_t>(num_blocks) * 16 + 256;
        size_t steps = 0;
        bool overflowed = false;

        auto dispatch_eh_to_tries = [&](const llvm::SmallVector<const CXXTryStmt*, 2>& tries,
                                        const FlowState& eh_state,
                                        std::vector<unsigned>* eh_targets) {
            for (const CXXTryStmt* ts : tries) {
                auto dit = try_dispatch_blocks.find(ts);
                if (dit == try_dispatch_blocks.end() || !dit->second) continue;
                const CFGBlock* dispatch = dit->second;
                const unsigned did = dispatch->getBlockID();
                bool seen_did = false;
                for (unsigned existing : *eh_targets) {
                    if (existing == did) {
                        seen_did = true;
                        break;
                    }
                }
                if (!seen_did) eh_targets->push_back(did);
                const bool first = !visited[did];
                if (merge_state_into(in_states[did], eh_state, first)) {
                    visited[did] = true;
                    worklist.push_back(dispatch);
                }
            }
        };

        auto run_block = [&](const CFGBlock* block,
                             FlowState& state,
                             llvm::DenseMap<const CallExpr*, PendingTryDescend>& try_calls,
                             llvm::DenseMap<const UnaryOperator*, LocalIntFact>& post_ops,
                             std::vector<unsigned>* eh_targets) {
            for (const CFGElement& elem : *block) {
                if (auto ci = elem.getAs<CFGInitializer>()) {
                    if (eh_targets && context.getLangOpts().CXXExceptions && body &&
                        isa<CXXTryStmt>(body)) {
                        if (const CXXCtorInitializer* init = ci->getInitializer();
                            init && init->getInit() &&
                            default_expr_may_throw(context, init->getInit(), 0)) {
                            FlowState eh_state;
                            eh_state.const_aliases = state.const_aliases;
                            eh_state.escaped_vars = state.escaped_vars;
                            llvm::SmallVector<const CXXTryStmt*, 2> tries;
                            tries.push_back(cast<CXXTryStmt>(body));
                            dispatch_eh_to_tries(tries, eh_state, eh_targets);
                        }
                    }
                    continue;
                }
                if (auto ddtor = elem.getAs<CFGDeleteDtor>()) {
                    if (eh_targets && context.getLangOpts().CXXExceptions &&
                        !stmt_enclosing_tries.empty()) {
                        if (const CXXDeleteExpr* del = ddtor->getDeleteExpr();
                            del && delete_expr_may_throw(context, del)) {
                            auto tit = stmt_enclosing_tries.find(del);
                            if (tit != stmt_enclosing_tries.end()) {
                                FlowState eh_state;
                                eh_state.const_aliases = state.const_aliases;
                                eh_state.escaped_vars = state.escaped_vars;
                                dispatch_eh_to_tries(tit->second, eh_state, eh_targets);
                            }
                        }
                    }
                    continue;
                }
                if (auto mdtor = elem.getAs<CFGMemberDtor>()) {
                    if (eh_targets && context.getLangOpts().CXXExceptions && body &&
                        isa<CXXTryStmt>(body)) {
                        if (const FieldDecl* field = mdtor->getFieldDecl();
                            field && type_dtor_may_throw(context, field->getType())) {
                            FlowState eh_state;
                            eh_state.const_aliases = state.const_aliases;
                            eh_state.escaped_vars = state.escaped_vars;
                            llvm::SmallVector<const CXXTryStmt*, 2> tries;
                            tries.push_back(cast<CXXTryStmt>(body));
                            dispatch_eh_to_tries(tries, eh_state, eh_targets);
                        }
                    }
                    continue;
                }
                if (auto bdtor = elem.getAs<CFGBaseDtor>()) {
                    if (eh_targets && context.getLangOpts().CXXExceptions && body &&
                        isa<CXXTryStmt>(body)) {
                        if (const CXXBaseSpecifier* bs = bdtor->getBaseSpecifier();
                            bs && type_dtor_may_throw(context, bs->getType())) {
                            FlowState eh_state;
                            eh_state.const_aliases = state.const_aliases;
                            eh_state.escaped_vars = state.escaped_vars;
                            llvm::SmallVector<const CXXTryStmt*, 2> tries;
                            tries.push_back(cast<CXXTryStmt>(body));
                            dispatch_eh_to_tries(tries, eh_state, eh_targets);
                        }
                    }
                    continue;
                }
                if (auto dtor = elem.getAs<CFGAutomaticObjDtor>()) {
                    if (eh_targets && context.getLangOpts().CXXExceptions &&
                        !var_enclosing_tries.empty()) {
                        if (const VarDecl* var = dtor->getVarDecl()) {
                            const QualType destroyed_ty =
                                var->getType()->isReferenceType()
                                    ? var->getType()->getPointeeType()
                                    : var->getType();
                            if (type_dtor_may_throw(context, destroyed_ty)) {
                                auto tit = var_enclosing_tries.find(
                                    cast<VarDecl>(var->getCanonicalDecl()));
                                if (tit != var_enclosing_tries.end()) {
                                    FlowState eh_state;
                                    eh_state.const_aliases = state.const_aliases;
                                    eh_state.escaped_vars = state.escaped_vars;
                                    dispatch_eh_to_tries(tit->second, eh_state, eh_targets);
                                }
                            }
                        }
                    }
                    continue;
                }
                if (auto cf = elem.getAs<CFGCleanupFunction>()) {
                    // A cleanup callback receives the address of its local,
                    // and may also mutate anything reachable through aliases
                    // stored in that local. Treat the cleanup local as an
                    // escape before later CFG elements use value proofs.
                    if (const VarDecl* var = cf->getVarDecl()) {
                        escape_var(state, var);
                    }
                    if (eh_targets && context.getLangOpts().CXXExceptions &&
                        !var_enclosing_tries.empty()) {
                        if (const VarDecl* var = cf->getVarDecl();
                            var && func_decl_may_throw(cf->getFunctionDecl())) {
                            auto tit = var_enclosing_tries.find(
                                cast<VarDecl>(var->getCanonicalDecl()));
                            if (tit != var_enclosing_tries.end()) {
                                FlowState eh_state;
                                eh_state.const_aliases = state.const_aliases;
                                eh_state.escaped_vars = state.escaped_vars;
                                dispatch_eh_to_tries(tit->second, eh_state, eh_targets);
                            }
                        }
                    }
                    continue;
                }
                if (auto tdtor = elem.getAs<CFGTemporaryDtor>()) {
                    if (eh_targets && context.getLangOpts().CXXExceptions &&
                        !stmt_enclosing_tries.empty()) {
                        if (const CXXBindTemporaryExpr* temp = tdtor->getBindTemporaryExpr();
                            temp && wl_constructed_temps.count(temp) != 0 &&
                            type_dtor_may_throw(context, temp->getType())) {
                            auto tit = stmt_enclosing_tries.find(temp);
                            if (tit != stmt_enclosing_tries.end()) {
                                FlowState eh_state;
                                eh_state.const_aliases = state.const_aliases;
                                eh_state.escaped_vars = state.escaped_vars;
                                dispatch_eh_to_tries(tit->second, eh_state, eh_targets);
                            }
                        }
                    }
                    continue;
                }
                if (auto cs = elem.getAs<CFGStmt>()) {
                    const Stmt* s = cs->getStmt();
                    if (!s) continue;
                    if (const auto* temp = dyn_cast<CXXBindTemporaryExpr>(s)) {
                        if (wl_constructed_temps.insert(temp).second &&
                            context.getLangOpts().CXXExceptions &&
                            !stmt_enclosing_tries.empty() &&
                            stmt_enclosing_tries.count(temp) != 0 &&
                            type_dtor_may_throw(context, temp->getType())) {
                            auto tdit = temp_dtor_blocks.find(temp);
                            if (tdit != temp_dtor_blocks.end()) {
                                for (const CFGBlock* td_block : tdit->second) {
                                    if (td_block && td_block != block &&
                                        visited[td_block->getBlockID()]) {
                                        worklist.push_back(td_block);
                                    }
                                }
                            }
                        }
                    }
                    const bool may_dispatch_eh =
                        eh_targets && context.getLangOpts().CXXExceptions &&
                        !stmt_enclosing_tries.empty() && stmt_may_throw(context, s);
                    decltype(stmt_enclosing_tries.end()) tit = stmt_enclosing_tries.end();
                    FlowState eh_state;
                    if (may_dispatch_eh) {
                        tit = stmt_enclosing_tries.find(s);
                        if (tit != stmt_enclosing_tries.end()) {
                            eh_state.const_aliases = state.const_aliases;
                            eh_state.escaped_vars = state.escaped_vars;
                        }
                    }
                    StmtFlow flow(context, state, cfg_stmts, s, try_calls, post_ops,
                                  exempted_addrof_exprs);
                    flow.TraverseStmt(const_cast<Stmt*>(s));
                    if (tit != stmt_enclosing_tries.end()) {
                        // Union pre- and post-statement alias/escape state so escapes
                        // created by the throwing statement itself reach catch handlers.
                        for (const auto& [v, targets] : state.const_aliases) {
                            eh_state.const_aliases[v].insert(targets.begin(), targets.end());
                        }
                        eh_state.escaped_vars.insert(state.escaped_vars.begin(),
                                                     state.escaped_vars.end());
                        dispatch_eh_to_tries(tit->second, eh_state, eh_targets);
                    }
                }
            }
        };

        while (!worklist.empty()) {
            if (++steps > step_limit) {
                overflowed = true;
                break;
            }
            const CFGBlock* block = worklist.front();
            worklist.pop_front();
            const unsigned bid = block->getBlockID();
            feasible_succs[bid].clear();
            FlowState state = in_states[bid];
            llvm::DenseMap<const CallExpr*, PendingTryDescend> try_calls;
            llvm::DenseMap<const UnaryOperator*, LocalIntFact> post_ops;
            run_block(block, state, try_calls, post_ops, &feasible_succs[bid]);

            const CFGTerminator term = block->getTerminator();
            const auto* sw = dyn_cast_or_null<SwitchStmt>(term.getStmt());
            const bool has_two_branch = term.isStmtBranch() && !term.isTemporaryDtorsBranch() &&
                                        !sw && block->succ_size() == 2;
            const Expr* cond =
                has_two_branch
                    ? dyn_cast_or_null<Expr>(block->getTerminatorCondition(/*StripParens=*/true))
                    : nullptr;

            unsigned idx = 0;
            for (const CFGBlock::AdjacentBlock& adj : block->succs()) {
                const unsigned edge_idx = idx++;
                const CFGBlock* succ = adj.getReachableBlock();
                if (!succ) continue;
                FlowState edge_state = state;
                bool feasible = true;
                if (cond) {
                    refine_condition(context, cond, edge_idx == 0, try_calls, edge_state, feasible);
                } else if (sw && succ->pred_size() == 1) {
                    if (const auto* var = extract_local_var(sw->getCond());
                        var && edge_state.escaped_vars.count(var) == 0) {
                        if (ParamIntState* st = get_mutable_int_state(edge_state, var)) {
                            if (const auto* cs = dyn_cast_or_null<CaseStmt>(succ->getLabel())) {
                                bool neg = false;
                                uint64_t mag = 0;
                                if (!cs->getRHS() &&
                                    eval_const_int(context, cs->getLHS(), neg, mag)) {
                                    feasible = refine_int_cmp(*st, BO_EQ, neg, mag);
                                }
                            } else if (isa_and_nonnull<DefaultStmt>(succ->getLabel())) {
                                // Exclude constant case values that definitely return/do not fall
                                // through (succ->pred_size() == 1 ensures no fallthrough into
                                // default).
                                for (const SwitchCase* sc = sw->getSwitchCaseList(); sc;
                                     sc = sc->getNextSwitchCase()) {
                                    const auto* cstmt = dyn_cast<CaseStmt>(sc);
                                    if (!cstmt || cstmt->getRHS()) continue;
                                    bool neg = false;
                                    uint64_t mag = 0;
                                    if (eval_const_int(context, cstmt->getLHS(), neg, mag)) {
                                        feasible = refine_int_cmp(*st, BO_NE, neg, mag) && feasible;
                                    }
                                }
                            }
                        }
                    }
                }
                if (!feasible) continue;
                const unsigned sid = succ->getBlockID();
                feasible_succs[bid].push_back(sid);
                const bool first = !visited[sid];
                if (merge_state_into(in_states[sid], edge_state, first)) {
                    visited[sid] = true;
                    worklist.push_back(succ);
                }
            }
        }

        if (overflowed) {
            for (CallEdge* e : out_edges) {
                e->failure_reason = "incomplete stack-safety CFG analysis (iteration limit)";
            }
            return;
        }

        // Map call_expr -> CallEdge* list for final converged evaluation pass.
        llvm::DenseMap<const Expr*, llvm::SmallVector<CallEdge*, 2>> edges_by_expr;
        for (CallEdge* e : out_edges) {
            if (!e->is_implicit_dtor && e->call_expr) {
                edges_by_expr[e->call_expr].push_back(e);
            }
        }
        llvm::DenseSet<const Expr*> seen_calls;
        llvm::DenseSet<const VarDecl*> seen_dtor_vars;
        llvm::DenseSet<const Stmt*> seen_dtor_stmts;
        llvm::DenseSet<const FieldDecl*> seen_dtor_fields;
        llvm::DenseSet<const CXXRecordDecl*> seen_dtor_bases;
        const unsigned exit_id = cfg->getExit().getBlockID();
        bool normal_return_reachable = false;
        bool fn_may_unwind = false;
        bool ctor_body_may_unwind = false;
        llvm::DenseSet<const CXXBindTemporaryExpr*> seen_constructed_temps;
        llvm::DenseSet<const CXXBindTemporaryExpr*> seen_temp_dtors;
        llvm::DenseSet<const Expr*> seen_default_args;
        llvm::DenseMap<const VarDecl*, llvm::SmallVector<const CXXBindTemporaryExpr*, 2>>
            ref_var_extended_temps;

        std::function<void(const Expr*, llvm::SmallVectorImpl<const CXXBindTemporaryExpr*>&,
                           unsigned)>
            collect_extended_temps =
                [&](const Expr* e, llvm::SmallVectorImpl<const CXXBindTemporaryExpr*>& out,
                    unsigned depth) {
                    if (!e || depth > 16) return;
                    e = e->IgnoreParens();
                    if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                        collect_extended_temps(ewc->getSubExpr(), out, depth + 1);
                        return;
                    }
                    if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                        collect_extended_temps(mte->getSubExpr(), out, depth + 1);
                        return;
                    }
                    if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                        out.push_back(bte);
                        return;
                    }
                    if (const auto* ce = dyn_cast<CastExpr>(e)) {
                        const CastKind ck = ce->getCastKind();
                        if (ck == CK_NoOp || ck == CK_DerivedToBase ||
                            ck == CK_UncheckedDerivedToBase) {
                            collect_extended_temps(ce->getSubExpr(), out, depth + 1);
                        }
                        return;
                    }
                    if (const auto* cond = dyn_cast<ConditionalOperator>(e)) {
                        collect_extended_temps(cond->getTrueExpr(), out, depth + 1);
                        collect_extended_temps(cond->getFalseExpr(), out, depth + 1);
                        return;
                    }
                    if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(e)) {
                        collect_extended_temps(bcond->getCommon(), out, depth + 1);
                        collect_extended_temps(bcond->getFalseExpr(), out, depth + 1);
                        return;
                    }
                    if (const auto* bo = dyn_cast<BinaryOperator>(e);
                        bo && bo->getOpcode() == BO_Comma) {
                        collect_extended_temps(bo->getRHS(), out, depth + 1);
                        return;
                    }
                    if (const auto* me = dyn_cast<MemberExpr>(e); me && !me->isArrow()) {
                        collect_extended_temps(me->getBase(), out, depth + 1);
                        return;
                    }
                    if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
                        collect_extended_temps(ase->getBase(), out, depth + 1);
                        return;
                    }
                };

        struct ReachableTempCollector : public RecursiveASTVisitor<ReachableTempCollector> {
            const llvm::DenseSet<const Stmt*>& cfg_stmts;
            const Stmt* root;
            llvm::DenseSet<const Stmt*>& out;
            llvm::DenseSet<const CXXBindTemporaryExpr*>& constructed_temps_out;
            llvm::DenseSet<const Expr*>& default_args_out;

            ReachableTempCollector(
                const llvm::DenseSet<const Stmt*>& cfg_stmts,
                const Stmt* root,
                llvm::DenseSet<const Stmt*>& out,
                llvm::DenseSet<const CXXBindTemporaryExpr*>& constructed_temps_out,
                llvm::DenseSet<const Expr*>& default_args_out)
                : cfg_stmts(cfg_stmts),
                  root(root),
                  out(out),
                  constructed_temps_out(constructed_temps_out),
                  default_args_out(default_args_out) {}

            bool TraverseStmt(Stmt* st) {
                if (!st) return true;
                if (st != root && cfg_stmts.count(st) != 0) return true;
                if (const auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(st);
                    uett && (uett->getKind() == UETT_SizeOf || uett->getKind() == UETT_AlignOf ||
                             uett->getKind() == UETT_PreferredAlignOf)) {
                    return true;
                }
                if (isa<CXXNoexceptExpr>(st)) return true;
                if (const auto* lam = dyn_cast<LambdaExpr>(st)) {
                    for (Expr* init : lam->capture_inits()) {
                        if (init && !TraverseStmt(init)) return false;
                    }
                    return true;
                }
                return RecursiveASTVisitor<ReachableTempCollector>::TraverseStmt(st);
            }

            bool TraverseTypeLoc(TypeLoc, bool = true) { return true; }
            bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
            bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* e) {
                if (!e) return true;
                if (e->getKind() == UETT_SizeOf || e->getKind() == UETT_AlignOf ||
                    e->getKind() == UETT_PreferredAlignOf) {
                    return true;
                }
                return RecursiveASTVisitor<ReachableTempCollector>::
                    TraverseUnaryExprOrTypeTraitExpr(e);
            }
            bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
                if (!e || !e->isPotentiallyEvaluated()) return true;
                return RecursiveASTVisitor<ReachableTempCollector>::TraverseCXXTypeidExpr(e);
            }
            bool TraverseRequiresExpr(RequiresExpr*) { return true; }
            bool TraverseCXXRewrittenBinaryOperator(CXXRewrittenBinaryOperator* rbo) {
                return !rbo || TraverseStmt(rbo->getSemanticForm());
            }

            bool VisitCXXBindTemporaryExpr(CXXBindTemporaryExpr* temp) {
                if (temp) constructed_temps_out.insert(temp);
                return true;
            }

            bool VisitCXXDeleteExpr(CXXDeleteExpr* del) {
                if (del) out.insert(del);
                return true;
            }

            bool VisitCXXMemberCallExpr(CXXMemberCallExpr* mcall) {
                if (mcall && isa_and_nonnull<CXXDestructorDecl>(mcall->getMethodDecl())) {
                    out.insert(mcall);
                }
                return true;
            }

            bool VisitCXXNewExpr(CXXNewExpr* ne) {
                if (ne) out.insert(ne);
                return true;
            }

            bool VisitCallExpr(CallExpr* ce) {
                if (ce) out.insert(ce);
                return true;
            }

            bool VisitCXXConstructExpr(CXXConstructExpr* ce) {
                if (ce) out.insert(ce);
                return true;
            }

            bool VisitCXXThrowExpr(CXXThrowExpr* te) {
                if (te) out.insert(te);
                return true;
            }

            bool VisitCXXDynamicCastExpr(CXXDynamicCastExpr* dc) {
                if (dc) out.insert(dc);
                return true;
            }

            bool VisitCXXTypeidExpr(CXXTypeidExpr* ti) {
                if (ti && ti->isPotentiallyEvaluated()) out.insert(ti);
                return true;
            }

            bool TraverseCXXParenListInitExpr(CXXParenListInitExpr* ple) {
                if (!ple) return true;
                for (Expr* child : ple->getInitExprs()) {
                    if (child && !TraverseStmt(child)) return false;
                }
                if (Expr* filler = ple->getArrayFiller()) {
                    if (!TraverseStmt(filler)) return false;
                }
                return true;
            }

            bool VisitCXXDefaultArgExpr(CXXDefaultArgExpr* dae) {
                if (dae) default_args_out.insert(dae);
                return true;
            }

            bool VisitCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
                if (die) default_args_out.insert(die);
                return true;
            }

            bool TraverseInitListExpr(InitListExpr* ile) {
                if (!ile) return true;
                InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm();
                if (!sem) sem = ile;
                for (Stmt* child : sem->inits()) {
                    if (child && !TraverseStmt(child)) return false;
                }
                if (Expr* filler = sem->getArrayFiller()) {
                    if (!TraverseStmt(filler)) return false;
                }
                return true;
            }
        };

        for (const CFGBlock* block : *cfg) {
            if (!block || !visited[block->getBlockID()]) continue;
            if (!block->hasNoReturnElement()) {
                for (unsigned sid : feasible_succs[block->getBlockID()]) {
                    if (sid == exit_id) {
                        normal_return_reachable = true;
                        break;
                    }
                }
            }
            FlowState state = in_states[block->getBlockID()];
            llvm::DenseMap<const CallExpr*, PendingTryDescend> try_calls;
            llvm::DenseMap<const UnaryOperator*, LocalIntFact> post_ops;

            for (const CFGElement& elem : *block) {
                if (auto ci = elem.getAs<CFGInitializer>()) {
                    if (const CXXCtorInitializer* init = ci->getInitializer();
                        init && init->getInit() && context.getLangOpts().CXXExceptions &&
                        default_expr_may_throw(context, init->getInit(), 0)) {
                        fn_may_unwind = true;
                    }
                    continue;
                }
                if (auto ddtor = elem.getAs<CFGDeleteDtor>()) {
                    if (const CXXDeleteExpr* del = ddtor->getDeleteExpr();
                        del && context.getLangOpts().CXXExceptions &&
                        delete_expr_may_throw(context, del)) {
                        fn_may_unwind = true;
                        ctor_body_may_unwind = true;
                    }
                    continue;
                }
                if (auto dtor = elem.getAs<CFGAutomaticObjDtor>()) {
                    if (const VarDecl* var = dtor->getVarDecl()) {
                        seen_dtor_vars.insert(var);
                        if (context.getLangOpts().CXXExceptions) {
                            const QualType destroyed_ty =
                                var->getType()->isReferenceType()
                                    ? var->getType()->getPointeeType()
                                    : var->getType();
                            if (type_dtor_may_throw(context, destroyed_ty)) {
                                fn_may_unwind = true;
                                ctor_body_may_unwind = true;
                            }
                        }
                    }
                    continue;
                }
                if (auto cf = elem.getAs<CFGCleanupFunction>()) {
                    if (const VarDecl* var = cf->getVarDecl()) {
                        escape_var(state, var);
                        seen_dtor_vars.insert(var);
                        if (context.getLangOpts().CXXExceptions &&
                            func_decl_may_throw(cf->getFunctionDecl())) {
                            fn_may_unwind = true;
                            ctor_body_may_unwind = true;
                        }
                    }
                    continue;
                }
                if (auto mdtor = elem.getAs<CFGMemberDtor>()) {
                    if (const FieldDecl* field = mdtor->getFieldDecl()) {
                        seen_dtor_fields.insert(cast<FieldDecl>(field->getCanonicalDecl()));
                        if (context.getLangOpts().CXXExceptions &&
                            type_dtor_may_throw(context, field->getType())) {
                            fn_may_unwind = true;
                            ctor_body_may_unwind = true;
                        }
                    }
                    continue;
                }
                if (auto bdtor = elem.getAs<CFGBaseDtor>()) {
                    if (const CXXBaseSpecifier* bs = bdtor->getBaseSpecifier()) {
                        if (const CXXRecordDecl* brec = bs->getType()->getAsCXXRecordDecl()) {
                            seen_dtor_bases.insert(cast<CXXRecordDecl>(brec->getCanonicalDecl()));
                        }
                        if (context.getLangOpts().CXXExceptions &&
                            type_dtor_may_throw(context, bs->getType())) {
                            fn_may_unwind = true;
                            ctor_body_may_unwind = true;
                        }
                    }
                    continue;
                }
                if (auto tdtor = elem.getAs<CFGTemporaryDtor>()) {
                    if (const CXXBindTemporaryExpr* temp = tdtor->getBindTemporaryExpr()) {
                        seen_temp_dtors.insert(temp);
                    }
                    continue;
                }
                auto cs = elem.getAs<CFGStmt>();
                if (!cs) continue;
                const Stmt* s = cs->getStmt();
                if (!s) continue;
                if (context.getLangOpts().CXXExceptions && stmt_may_throw(context, s)) {
                    fn_may_unwind = true;
                    ctor_body_may_unwind = true;
                }
                ReachableTempCollector temp_collector(cfg_stmts, s, seen_dtor_stmts,
                                                      seen_constructed_temps, seen_default_args);
                temp_collector.TraverseStmt(const_cast<Stmt*>(s));

                if (const auto* ds = dyn_cast<DeclStmt>(s)) {
                    for (Decl* d : ds->decls()) {
                        const auto* var = dyn_cast<VarDecl>(d);
                        if (!var || !var->hasLocalStorage() || !var->getType()->isReferenceType() ||
                            !var->getInit()) {
                            continue;
                        }
                        llvm::SmallVector<const CXXBindTemporaryExpr*, 2> ext_temps;
                        collect_extended_temps(var->getInit(), ext_temps, 0);
                        if (!ext_temps.empty()) {
                            ref_var_extended_temps[var].assign(ext_temps.begin(), ext_temps.end());
                        }
                    }
                }

                // Evaluate any recursive call whose CFGStmt is `s` (or direct DeclStmt init)
                // against the pre-call state (note: arguments like `--d` already ran in earlier
                // CFGStmts).
                if (const auto* expr = dyn_cast<Expr>(s)) {
                    auto eit = edges_by_expr.find(expr);
                    if (eit != edges_by_expr.end()) {
                        seen_calls.insert(expr);
                        for (CallEdge* e : eit->second) {
                            if (!e->is_implicit_ctor) {
                                evaluate_call_edge(e, state, post_ops, annot_max_depth);
                            }
                        }
                    }
                } else if (const auto* ds = dyn_cast<DeclStmt>(s)) {
                    for (Decl* d : ds->decls()) {
                        const auto* var = dyn_cast<VarDecl>(d);
                        if (!var || !var->getInit()) continue;
                        const Expr* init = strip_wrappers(var->getInit());
                        auto eit = edges_by_expr.find(init);
                        if (eit != edges_by_expr.end() && seen_calls.count(init) == 0) {
                            seen_calls.insert(init);
                            for (CallEdge* e : eit->second) {
                                if (!e->is_implicit_ctor) {
                                    evaluate_call_edge(e, state, post_ops, annot_max_depth);
                                }
                            }
                        }
                    }
                }

                StmtFlow flow(context, state, cfg_stmts, s, try_calls, post_ops,
                              exempted_addrof_exprs);
                flow.TraverseStmt(const_cast<Stmt*>(s));
            }
        }

        // Only retain temporary destructors whose construction is actually reachable
        // (guards against CFGTemporaryDtor branches reached via short-circuiting).
        for (const CXXBindTemporaryExpr* temp : seen_temp_dtors) {
            if (seen_constructed_temps.count(temp) != 0) {
                seen_dtor_stmts.insert(temp);
                if (context.getLangOpts().CXXExceptions &&
                    type_dtor_may_throw(context, temp->getType())) {
                    fn_may_unwind = true;
                    ctor_body_may_unwind = true;
                }
            }
        }
        for (const VarDecl* var : seen_dtor_vars) {
            auto rtit = ref_var_extended_temps.find(var);
            if (rtit != ref_var_extended_temps.end()) {
                for (const CXXBindTemporaryExpr* temp : rtit->second) {
                    seen_dtor_stmts.insert(temp);
                }
            }
        }

        // Under -fexceptions, a reachable throw or non-noexcept call unwinds and
        // destroys any automatic variables and live temporaries constructed along that path.
        if (context.getLangOpts().CXXExceptions) {
            std::vector<llvm::SmallPtrSet<const VarDecl*, 8>> live_in(num_blocks);
            std::vector<llvm::SmallPtrSet<const CXXBindTemporaryExpr*, 8>> live_temp_in(num_blocks);
            std::vector<bool> live_visited(num_blocks, false);
            std::vector<bool> live_queued(num_blocks, false);
            std::deque<unsigned> live_wl;
            const unsigned entry_id = entry.getBlockID();
            live_visited[entry_id] = true;
            live_queued[entry_id] = true;
            live_wl.push_back(entry_id);
            size_t live_steps = 0;
            bool live_overflow = false;
            while (!live_wl.empty()) {
                if (++live_steps > step_limit) {
                    live_overflow = true;
                    break;
                }
                const unsigned bid = live_wl.front();
                live_wl.pop_front();
                live_queued[bid] = false;
                const CFGBlock* block = blocks_by_id[bid];
                if (!block) continue;
                llvm::SmallPtrSet<const VarDecl*, 8> cur_live = live_in[bid];
                llvm::SmallPtrSet<const CXXBindTemporaryExpr*, 8> cur_live_temps =
                    live_temp_in[bid];
                auto unwind_live_cleanups = [&]() {
                    for (const VarDecl* var : cur_live) {
                        seen_dtor_vars.insert(var);
                        auto rtit = ref_var_extended_temps.find(var);
                        if (rtit != ref_var_extended_temps.end()) {
                            for (const CXXBindTemporaryExpr* temp : rtit->second) {
                                seen_dtor_stmts.insert(temp);
                            }
                        }
                    }
                    for (const CXXBindTemporaryExpr* temp : cur_live_temps) {
                        seen_dtor_stmts.insert(temp);
                    }
                };
                for (const CFGElement& elem : *block) {
                    if (auto dtor = elem.getAs<CFGAutomaticObjDtor>()) {
                        if (const VarDecl* var = dtor->getVarDecl()) {
                            cur_live.erase(var);
                            const QualType destroyed_ty =
                                var->getType()->isReferenceType()
                                    ? var->getType()->getPointeeType()
                                    : var->getType();
                            if ((!cur_live.empty() || !cur_live_temps.empty()) &&
                                type_dtor_may_throw(context, destroyed_ty)) {
                                unwind_live_cleanups();
                            }
                        }
                        continue;
                    }
                    if (auto cf = elem.getAs<CFGCleanupFunction>()) {
                        if (const VarDecl* var = cf->getVarDecl()) {
                            if (!type_has_auto_dtor(context, var->getType())) {
                                cur_live.erase(var);
                            }
                            if ((!cur_live.empty() || !cur_live_temps.empty()) &&
                                func_decl_may_throw(cf->getFunctionDecl())) {
                                unwind_live_cleanups();
                            }
                        }
                        continue;
                    }
                    if (auto tdtor = elem.getAs<CFGTemporaryDtor>()) {
                        if (const CXXBindTemporaryExpr* temp = tdtor->getBindTemporaryExpr()) {
                            cur_live_temps.erase(temp);
                            if ((!cur_live.empty() || !cur_live_temps.empty()) &&
                                seen_constructed_temps.count(temp) != 0 &&
                                type_dtor_may_throw(context, temp->getType())) {
                                unwind_live_cleanups();
                            }
                        }
                        continue;
                    }
                    if (auto ddtor = elem.getAs<CFGDeleteDtor>()) {
                        if (const CXXDeleteExpr* del = ddtor->getDeleteExpr();
                            del && (!cur_live.empty() || !cur_live_temps.empty()) &&
                            delete_expr_may_throw(context, del)) {
                            unwind_live_cleanups();
                        }
                        continue;
                    }
                    if (auto mdtor = elem.getAs<CFGMemberDtor>()) {
                        if (const FieldDecl* field = mdtor->getFieldDecl();
                            field && (!cur_live.empty() || !cur_live_temps.empty()) &&
                            type_dtor_may_throw(context, field->getType())) {
                            unwind_live_cleanups();
                        }
                        continue;
                    }
                    if (auto bdtor = elem.getAs<CFGBaseDtor>()) {
                        if (const CXXBaseSpecifier* bs = bdtor->getBaseSpecifier();
                            bs && (!cur_live.empty() || !cur_live_temps.empty()) &&
                            type_dtor_may_throw(context, bs->getType())) {
                            unwind_live_cleanups();
                        }
                        continue;
                    }
                    if (auto cs = elem.getAs<CFGStmt>(); cs) {
                        const Stmt* s = cs->getStmt();
                        if (!s) continue;
                        if ((!cur_live.empty() || !cur_live_temps.empty()) &&
                            stmt_may_throw(context, s)) {
                            unwind_live_cleanups();
                        }
                        if (const auto* temp = dyn_cast<CXXBindTemporaryExpr>(s)) {
                            cur_live_temps.insert(temp);
                        }
                        if (const auto* ds = dyn_cast<DeclStmt>(s)) {
                            for (Decl* d : ds->decls()) {
                                if (const auto* var = dyn_cast<VarDecl>(d);
                                    var && var->hasLocalStorage()) {
                                    cur_live.insert(var);
                                    auto rtit = ref_var_extended_temps.find(var);
                                    if (rtit != ref_var_extended_temps.end()) {
                                        for (const CXXBindTemporaryExpr* temp : rtit->second) {
                                            cur_live_temps.erase(temp);
                                        }
                                    }
                                }
                            }
                        }
                        continue;
                    }
                }
                for (unsigned sid : feasible_succs[bid]) {
                    if (sid >= num_blocks || !visited[sid]) continue;
                    bool changed = !live_visited[sid];
                    if (changed) live_visited[sid] = true;
                    for (const VarDecl* var : cur_live) {
                        if (live_in[sid].insert(var).second) changed = true;
                    }
                    for (const CXXBindTemporaryExpr* temp : cur_live_temps) {
                        if (live_temp_in[sid].insert(temp).second) changed = true;
                    }
                    if (changed && !live_queued[sid]) {
                        live_queued[sid] = true;
                        live_wl.push_back(sid);
                    }
                }
            }
            if (live_overflow) {
                for (const CFGBlock* block : *cfg) {
                    if (!block || !visited[block->getBlockID()]) continue;
                    for (const CFGElement& elem : *block) {
                        if (auto cs = elem.getAs<CFGStmt>()) {
                            if (const auto* ds = dyn_cast_or_null<DeclStmt>(cs->getStmt())) {
                                for (Decl* d : ds->decls()) {
                                    if (const auto* var = dyn_cast<VarDecl>(d);
                                        var && var->hasLocalStorage()) {
                                        seen_dtor_vars.insert(var);
                                    }
                                }
                            }
                        }
                    }
                }
                for (const CXXBindTemporaryExpr* temp : seen_constructed_temps) {
                    seen_dtor_stmts.insert(temp);
                }
            }
        }

        // Constructor member-initializer calls are not inside the CFG body; mark them
        // conservatively unproven rather than dropping them as dead code.
        // Body call edges (and local/temporary implicit destructors) never encountered
        // in any reachable CFG block are unreachable dead code; skip reporting them.
        for (CallEdge* e : out_edges) {
            if (e->is_implicit_dtor) {
                e->failure_reason =
                    (e->is_implicit_alloc
                         ? "via allocation/deallocation operator '"
                         : (e->is_cleanup_fn ? "via cleanup function '"
                                             : "via implicit destructor '")) +
                    describe_func(funcs[e->v]) + "' has no bounded depth guard";
                if (!e->implicit_dtor_always_live) {
                    const bool reachable =
                        (e->is_ctor_unwind_dtor && ctor_body_may_unwind) ||
                        (e->implicit_dtor_var &&
                         (isa<ParmVarDecl>(e->implicit_dtor_var)
                              ? (normal_return_reachable || fn_may_unwind ||
                                 seen_dtor_vars.count(e->implicit_dtor_var) != 0)
                              : (seen_dtor_vars.count(e->implicit_dtor_var) != 0))) ||
                        (e->implicit_dtor_stmt &&
                         seen_dtor_stmts.count(e->implicit_dtor_stmt) != 0) ||
                        (e->implicit_dtor_field &&
                         (fn_may_unwind ||
                          seen_dtor_fields.count(e->implicit_dtor_field) != 0)) ||
                        (e->implicit_dtor_base_rec &&
                         (fn_may_unwind ||
                          seen_dtor_bases.count(e->implicit_dtor_base_rec) != 0));
                    if (!reachable) {
                        e->implicit_dtor_dead = true;
                    }
                }
            } else if (e->is_default_arg) {
                if (!e->in_ctor_init && seen_default_args.count(e->call_expr) == 0) {
                    e->call_expr = nullptr;
                } else {
                    e->failure_reason = "via default argument calling '" +
                                        describe_func(funcs[e->v]) +
                                        "' has no bounded depth guard";
                }
            } else if (e->in_ctor_init) {
                e->failure_reason =
                    e->is_implicit_ctor
                        ? ("via defaulted constructor '" + describe_func(funcs[e->v]) +
                           "' in constructor member initializer has no proven bounded depth guard")
                        : "in constructor member initializer has no proven bounded depth guard";
            } else if (seen_calls.count(e->call_expr) == 0) {
                e->call_expr = nullptr;
            } else if (e->is_implicit_ctor) {
                e->failure_reason =
                    (e->is_implicit_assign ? "via defaulted assignment operator '"
                                           : "via defaulted constructor '") +
                    describe_func(funcs[e->v]) + "' has no bounded depth guard";
            }
        }
    }

    void evaluate_call_edge(CallEdge* e,
                            const FlowState& state,
                            const llvm::DenseMap<const UnaryOperator*, LocalIntFact>& post_ops,
                            const std::optional<uint64_t>& annot_max_depth) {
        const FunctionDecl* callee = funcs[e->v];
        std::string best_reason;

        // Collect all valid parameter transitions established on every CFG path reaching the call.
        for (unsigned pv = 0; pv < callee->getNumParams(); ++pv) {
            const ParmVarDecl* callee_param = callee->getParamDecl(pv);
            const Expr* arg = get_call_arg_for_param(e->call_expr, callee, pv);
            if (!arg) continue;

            uint64_t callee_budget_max = 0;
            if (is_recursion_budget_type(callee_param->getType(), &callee_budget_max)) {
                if (is_budget_factory_call(arg)) {
                    best_reason = "resets recursion_budget via root()/try_create() instead of "
                                  "descending parameter";
                    continue;
                }
                if (const VarDecl* v = extract_budget_var(arg)) {
                    auto it = state.budgets.find(v);
                    if (it != state.budgets.end() && it->second.from_factory) {
                        best_reason = "resets recursion_budget via root()/try_create() instead of "
                                      "descending parameter";
                        continue;
                    }
                    if (state.escaped_vars.count(v) != 0) {
                        best_reason = "uses recursion_budget '" + v->getNameAsString() +
                                      "' invalidated by an earlier mutable alias or pointer escape";
                        continue;
                    }
                    if (it == state.budgets.end()) {
                        best_reason = "uses recursion_budget '" + v->getNameAsString() +
                                      "' not proven via try_descend() on all CFG paths";
                        continue;
                    }
                    uint64_t caller_budget_max = 0;
                    if (!it->second.origin ||
                        !is_recursion_budget_type(it->second.origin->getType(),
                                                  &caller_budget_max) ||
                        caller_budget_max != callee_budget_max) {
                        continue;
                    }
                    const unsigned pu = it->second.origin->getFunctionScopeIndex();
                    if (it->second.strictly_smaller) {
                        Transition t;
                        t.pu = pu;
                        t.pv = pv;
                        t.kind = ProofKind::Budget;
                        t.is_strict = true;
                        e->transitions.push_back(t);
                    } else if (it->second.equals_origin) {
                        Transition t;
                        t.pu = pu;
                        t.pv = pv;
                        t.kind = ProofKind::Budget;
                        t.is_strict = false;
                        e->transitions.push_back(t);
                        if (best_reason.empty()) {
                            best_reason = "forwards recursion_budget parameter '" +
                                          it->second.origin->getNameAsString() +
                                          "' unchanged without descending";
                        }
                    }
                } else {
                    best_reason = "passes unguarded recursion_budget expression instead of a "
                                  "try_descend() child";
                }
                continue;
            }

            if (is_tracked_int_param_type(callee_param->getType())) {
                const ParmVarDecl* origin = nullptr;
                ParamIntState ist;
                std::string arg_fail;
                if (!eval_int_expr(context, arg, state, post_ops, origin, ist, &arg_fail)) {
                    if (!arg_fail.empty() && best_reason.empty()) {
                        best_reason = std::move(arg_fail);
                    }
                    continue;
                }
                if (!origin) continue;
                const unsigned pu = origin->getFunctionScopeIndex();
                if (ist.strictly_less_than_entry) {
                    Transition t;
                    t.pu = pu;
                    t.pv = pv;
                    t.kind = ProofKind::IntDesc;
                    t.is_strict = true;
                    e->transitions.push_back(t);
                } else if (ist.strictly_gt_entry_bounded_by) {
                    const uint64_t bound = *ist.strictly_gt_entry_bounded_by;
                    if (annot_max_depth && bound > *annot_max_depth) {
                        best_reason = "ascending recursion bound " + std::to_string(bound) +
                                      " exceeds SAFECPP_MAX_RECURSION_DEPTH(" +
                                      std::to_string(*annot_max_depth) + ")";
                        continue;
                    }
                    Transition t;
                    t.pu = pu;
                    t.pv = pv;
                    t.kind = ProofKind::IntAsc;
                    t.is_strict = true;
                    t.asc_bound = bound;
                    e->transitions.push_back(t);
                } else if (ist.equals_entry) {
                    // Unchanged depth parameter can forward along a mutual cycle as long as
                    // another edge in the cycle strictly moves toward the bound.
                    Transition td;
                    td.pu = pu;
                    td.pv = pv;
                    td.kind = ProofKind::IntDesc;
                    td.is_strict = false;
                    e->transitions.push_back(td);
                    Transition ta;
                    ta.pu = pu;
                    ta.pv = pv;
                    ta.kind = ProofKind::IntAsc;
                    ta.is_strict = false;
                    e->transitions.push_back(ta);
                    if (best_reason.empty()) {
                        best_reason = "passes unchanged depth parameter '" +
                                      origin->getNameAsString() + "'";
                    }
                }
            }
        }

        if (best_reason.empty()) {
            best_reason = "has no bounded depth guard or safecpp::recursion_budget descent";
        }
        e->failure_reason = std::move(best_reason);
    }

    static bool check_scc_proof_with_kind(const std::vector<unsigned>& scc,
                                          const std::vector<CallEdge*>& scc_edges,
                                          ProofKind kind) {
        const unsigned k = static_cast<unsigned>(scc.size());
        llvm::DenseMap<unsigned, unsigned> local_idx;
        for (unsigned i = 0; i < k; ++i) local_idx[scc[i]] = i;

        std::vector<std::vector<CallEdge*>> out_edges(k);
        for (CallEdge* e : scc_edges) {
            out_edges[local_idx[e->u]].push_back(e);
        }

        if (k == 1) {
            // Self-recursion: require a single consistent parameter strictly advancing on every
            // self-call edge.
            std::set<unsigned> candidates;
            for (const Transition& t : scc_edges[0]->transitions) {
                if (t.kind == kind && t.is_strict && t.pu == t.pv) {
                    candidates.insert(t.pu);
                }
            }
            for (unsigned p : candidates) {
                bool all_ok = true;
                for (CallEdge* e : scc_edges) {
                    bool found = false;
                    for (const Transition& t : e->transitions) {
                        if (t.kind == kind && t.is_strict && t.pu == p && t.pv == p) {
                            found = true;
                            break;
                        }
                    }
                    if (!found) {
                        all_ok = false;
                        break;
                    }
                }
                if (all_ok) return true;
            }
            return false;
        }

        // Mutual recursion: search for a parameter assignment param_of[i] across the SCC such
        // that every edge has a matching transition and non-strict edges form a DAG.
        std::vector<int> param_of(k, -1);
        std::set<unsigned> root_candidates;
        for (CallEdge* e : out_edges[0]) {
            for (const Transition& t : e->transitions) {
                if (t.kind == kind) root_candidates.insert(t.pu);
            }
        }

        size_t expansions = 0;
        constexpr size_t kMaxExpansions = 256;

        auto verify_dag = [&]() -> bool {
            std::vector<std::vector<unsigned>> eq_adj(k);
            for (CallEdge* e : scc_edges) {
                const unsigned lu = local_idx[e->u];
                const unsigned lv = local_idx[e->v];
                const unsigned pu = static_cast<unsigned>(param_of[lu]);
                const unsigned pv = static_cast<unsigned>(param_of[lv]);
                bool has_any = false;
                bool has_strict = false;
                for (const Transition& t : e->transitions) {
                    if (t.kind == kind && t.pu == pu && t.pv == pv) {
                        has_any = true;
                        if (t.is_strict) has_strict = true;
                    }
                }
                if (!has_any) return false;
                if (!has_strict) eq_adj[lu].push_back(lv);
            }
            return !has_cycle_iterative(k, eq_adj);
        };

        auto dfs = [&](auto& self, unsigned node_idx) -> bool {
            if (++expansions > kMaxExpansions) return false;
            if (node_idx == k) return verify_dag();
            if (param_of[node_idx] != -1) return self(self, node_idx + 1);
            std::set<unsigned> candidates;
            for (CallEdge* e : out_edges[node_idx]) {
                for (const Transition& t : e->transitions) {
                    if (t.kind == kind) candidates.insert(t.pu);
                }
            }
            for (unsigned p : candidates) {
                param_of[node_idx] = static_cast<int>(p);
                bool feasible = true;
                for (CallEdge* e : out_edges[node_idx]) {
                    bool found = false;
                    const int assigned_v = param_of[local_idx[e->v]];
                    for (const Transition& t : e->transitions) {
                        if (t.kind == kind && t.pu == p &&
                            (assigned_v == -1 || static_cast<int>(t.pv) == assigned_v)) {
                            found = true;
                            break;
                        }
                    }
                    if (!found) {
                        feasible = false;
                        break;
                    }
                }
                if (feasible && self(self, node_idx + 1)) return true;
                param_of[node_idx] = -1;
            }
            return false;
        };

        for (unsigned p0 : root_candidates) {
            std::fill(param_of.begin(), param_of.end(), -1);
            param_of[0] = static_cast<int>(p0);
            expansions = 0;
            if (dfs(dfs, 1)) return true;
        }
        return false;
    }

    static std::string describe_func(const FunctionDecl* fn) {
        if (!fn) return "<unknown>";
        return fn->getNameAsString().empty() ? "<lambda>" : fn->getNameAsString();
    }

public:
    static constexpr llvm::StringLiteral gate_name = "stack";
    UafWarnings warnings;

    StackSafetyVisitor(ASTContext& context,
                       std::string checkout,
                       uint64_t max_stack_bytes = 16384,
                       uint64_t max_recursive_stack_bytes = 2048)
        : context(context),
          checkout(std::move(checkout)),
          max_stack_bytes(max_stack_bytes),
          max_recursive_stack_bytes(max_recursive_stack_bytes) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    bool TraverseIfStmt(IfStmt* ifs) {
        if (!ifs) return true;
        Stmt* runtime_branch = nullptr;
        if (select_runtime_if_branch(ifs, context, runtime_branch)) {
            if (ifs->isConstexpr()) {
                if (ifs->getInit() && !TraverseStmt(ifs->getInit())) return false;
                if (ifs->getConditionVariableDeclStmt() &&
                    !TraverseStmt(ifs->getConditionVariableDeclStmt())) {
                    return false;
                }
            }
            return TraverseStmt(runtime_branch);
        }
        return RecursiveASTVisitor<StackSafetyVisitor>::TraverseIfStmt(ifs);
    }

    void register_lambda_specialization(const NamedDecl* decl) {
        const auto* method = dyn_cast_or_null<CXXMethodDecl>(decl);
        if (!method || !method->getParent()->isLambda() || !method->getPrimaryTemplate() ||
            !method->getTemplateSpecializationArgs()) {
            return;
        }
        const FunctionDecl* canon = method->getCanonicalDecl();
        if (func_index.count(canon) != 0) return;
        VisitFunctionDecl(method);
        // Traverse this instantiated body once to find nested callables. The
        // canonical function index above is the recursion guard: traversal may
        // encounter the same specialization through calls or lambda nodes.
        if (func_index.count(canon) != 0) {
            TraverseStmt(const_cast<Stmt*>(method->getBody()));
        }
    }

    // Rule A1: Reject banned alloca-family calls.
    bool VisitCallExpr(const CallExpr* call) {
        llvm::StringRef name;
        if (is_banned_alloca_call(call, name)) {
            bool unevaluated = false;
            DynTypedNode current = DynTypedNode::create(*call);
            while (true) {
                const auto parents = context.getParents(current);
                if (parents.size() != 1) break;
                const DynTypedNode& parent = parents[0];
                if (const Stmt* stmt = parent.get<Stmt>()) {
                    if (is_unevaluated_expr(stmt)) {
                        const auto* trait = dyn_cast<UnaryExprOrTypeTraitExpr>(stmt);
                        const bool evaluates_vla_bound =
                            trait && trait->getKind() == UETT_SizeOf &&
                            trait->getTypeOfArgument()->isVariableArrayType();
                        if (!evaluates_vla_bound) {
                            unevaluated = true;
                            break;
                        }
                    }
                }
                if (const TypeLoc* type_loc = parent.get<TypeLoc>(); type_loc) {
                    if (type_loc->getTypeLocClass() == TypeLoc::Decltype) {
                        unevaluated = true;
                        break;
                    }
                }
                current = parent;
            }
            if (!unevaluated) {
                report(call->getSourceRange(),
                       "dynamic stack allocation via '" + name.str() +
                           "' is prohibited (CWE-121/CWE-770)");
            }
        }
        // A direct generic-lambda invocation names the selected call-operator
        // specialization on the call expression. The LambdaExpr visitor only
        // sees the dependent primary operator, so index this concrete
        // specialization here for call-graph and frame analysis.
        register_lambda_specialization(call->getDirectCallee());
        return true;
    }

    bool VisitMemberExpr(const MemberExpr* member) {
        if (member) register_lambda_specialization(member->getMemberDecl());
        return true;
    }

    bool VisitDeclRefExpr(const DeclRefExpr* ref) {
        if (ref) register_lambda_specialization(ref->getDecl());
        return true;
    }

    // Rule A2: Reject C99/GNU variable-length array declarations.
    bool VisitVarDecl(const VarDecl* var) {
        if (!var || var->isImplicit() || var->getType()->isDependentType()) return true;
        if (type_contains_vla(var->getType())) {
            report(var->getSourceRange(),
                   "variable-length array (VLA) '" + var->getNameAsString() +
                       "' is prohibited (CWE-121/CWE-770)");
        }
        return true;
    }

    // Rule A3: Reject VLA types inside sizeof/alignof.
    bool VisitUnaryExprOrTypeTraitExpr(const UnaryExprOrTypeTraitExpr* expr) {
        if (!expr || !expr->isArgumentType()) return true;
        const QualType t = expr->getArgumentType();
        if (!t.isNull() && !t->isDependentType() && type_contains_vla(t)) {
            report(expr->getSourceRange(),
                   "variable-length array (VLA) type in sizeof/alignof is prohibited "
                   "(CWE-121/CWE-770)");
        }
        return true;
    }

    bool VisitLambdaExpr(LambdaExpr* lam) {
        if (lam && lam->getCallOperator()) {
            const CXXMethodDecl* call_operator = lam->getCallOperator();
            VisitFunctionDecl(call_operator);
        }
        return true;
    }

    bool VisitImplicitCastExpr(const ImplicitCastExpr* implicit_cast) {
        if (!implicit_cast || implicit_cast->getCastKind() != CK_UserDefinedConversion) return true;
        const auto* call =
            dyn_cast<CXXMemberCallExpr>(implicit_cast->getSubExpr()->IgnoreParens());
        const auto* conversion = call ? dyn_cast_or_null<CXXConversionDecl>(call->getMethodDecl())
                                      : nullptr;
        const CXXMethodDecl* method = lambda_conversion_call_operator(conversion);
        if (!method) return true;
        register_lambda_specialization(method);
        return true;
    }

    bool VisitCXXRecordDecl(const CXXRecordDecl* rec) {
        if (!rec || !rec->isCompleteDefinition() || rec->isUnion() ||
            rec->isDependentContext() || !rec->isPolymorphic() ||
            rec->hasTrivialDestructor()) {
            return true;
        }
        const CXXDestructorDecl* dtor = rec->getDestructor();
        if (dtor && (dtor->isUserProvided() || dtor->isDeleted())) {
            return true;
        }
        const auto& sm = context.getSourceManager();
        const SourceLocation loc = sm.getExpansionLoc(rec->getLocation());
        if (loc.isInvalid() || sm.isInSystemHeader(loc)) return true;
        const auto* canon = cast<CXXRecordDecl>(rec->getCanonicalDecl());
        if (seen_implicit_virtual_dtor_records.insert(canon).second) {
            implicit_virtual_dtor_records.push_back(rec);
        }
        return true;
    }

    bool VisitCXXConstructExpr(const CXXConstructExpr* ce) {
        if (ce && ce->getConstructor()) {
            record_defaulted_ctor(ce->getConstructor());
        }
        return true;
    }

    static bool is_comparison_operator(OverloadedOperatorKind op) {
        return op == OO_EqualEqual || op == OO_ExclaimEqual || op == OO_Spaceship ||
               op == OO_Less || op == OO_LessEqual || op == OO_Greater || op == OO_GreaterEqual;
    }

    static bool is_defaulted_comparison_op(const FunctionDecl* fd) {
        return fd && fd->isDefaulted() && !fd->isDeleted() &&
               is_comparison_operator(fd->getOverloadedOperator());
    }

    // Collect defined non-dependent, non-system functions for call-graph and frame analysis.
    bool VisitFunctionDecl(const FunctionDecl* fn) {
        if (!fn || !fn->isThisDeclarationADefinition() || fn->isDependentContext() ||
            fn->isDeleted() || fn->isImmediateFunction()) {
            return true;
        }
        if (fn->isDefaulted()) {
            if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fn)) {
                record_defaulted_ctor(ctor);
                return true;
            }
            if (!is_defaulted_comparison_op(fn)) {
                return true;
            }
        }
        if (!fn->hasBody()) return true;
        const auto& sm = context.getSourceManager();
        const SourceLocation loc = sm.getExpansionLoc(fn->getLocation());
        if (loc.isInvalid() || sm.isInSystemHeader(loc)) return true;
        const FunctionDecl* canon = fn->getCanonicalDecl();
        if (func_index.count(canon) != 0) return true;
        func_index[canon] = static_cast<unsigned>(funcs.size());
        funcs.push_back(fn);
        return true;
    }

    void check_frame_size_for_decl(const FunctionDecl* fn, bool rec, bool is_defaulted_ctor) {
        if (!in_scope(fn->getLocation())) return;
        if (!is_defaulted_ctor) {
            (void)get_max_recursion_depth_annot(fn, /*diagnose=*/true);
        }
        const bool allow_large =
            !rec && decl_has_annot_any_redecl(fn, "safecpp.allow_large_stack_frame");
        if (allow_large) return;

        const uint64_t limit = rec ? max_recursive_stack_bytes : max_stack_bytes;
        const auto& target = context.getTargetInfo().getTriple();
        const CallingConv call_conv = fn->getType()->castAs<FunctionType>()->getCallConv();
        const bool sysv_x86_64 = target.getArch() == llvm::Triple::x86_64 &&
            (call_conv == CC_X86_64SysV ||
             (!target.isOSWindows() && call_conv == CC_C));
        FrameSizeCollector collector(context, sysv_x86_64, fn->isVariadic());
        for (const ParmVarDecl* param : fn->parameters()) {
            collector.add_param(param);
        }
        if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fn)) {
            if (ctor->getNumCtorInitializers() > 0) {
                for (const CXXCtorInitializer* init : ctor->inits()) {
                    if (init && init->getInit()) {
                        collector.traverse_ctor_init(init->getInit());
                    }
                }
            } else if (is_defaulted_ctor) {
                if (const CXXRecordDecl* rec_decl = ctor->getParent();
                    rec_decl && rec_decl->isCompleteDefinition()) {
                    for (const auto& base : rec_decl->bases()) {
                        if (const CXXConstructorDecl* bctor = CallCollector::find_special_ctor(
                                base.getType()->getAsCXXRecordDecl(), ctor)) {
                            record_defaulted_ctor(bctor);
                        }
                    }
                    for (const FieldDecl* field : rec_decl->fields()) {
                        if (field->isUnnamedBitField()) continue;
                        if (ctor->isDefaultConstructor() && field->hasInClassInitializer() &&
                            field->getInClassInitializer()) {
                            collector.traverse_ctor_init(field->getInClassInitializer());
                            continue;
                        }
                        const QualType bt = context.getBaseElementType(field->getType())
                                                .getCanonicalType()
                                                .getUnqualifiedType();
                        if (bt->isDependentType() || bt->isIncompleteType() ||
                            bt->isPointerType() || bt->isReferenceType()) {
                            continue;
                        }
                        if (const CXXConstructorDecl* fctor = CallCollector::find_special_ctor(
                                bt->getAsCXXRecordDecl(), ctor)) {
                            record_defaulted_ctor(fctor);
                        }
                    }
                }
            }
        }
        if (const auto* dtor = dyn_cast<CXXDestructorDecl>(fn)) {
            collector.record_win64_subobject_destructors(dtor);
        }
        if (fn->hasBody() && fn->getBody()) {
            collector.TraverseStmt(fn->getBody());
        }
        for (const CXXConstructorDecl* nested : collector.nested_defaulted_ctors) {
            record_defaulted_ctor(nested);
        }
        bool flagged_individual = false;
        const std::string fn_name = describe_func(fn);
        for (const auto& [var, bytes] : collector.locals) {
            if (bytes > limit) {
                flagged_individual = true;
                const std::string kind =
                    collector.params.count(var) != 0 ? "parameter '" : "local variable '";
                if (rec) {
                    report(var->getSourceRange(),
                           kind + var->getNameAsString() + "' (" + std::to_string(bytes) +
                               " bytes) in recursive function '" + fn_name +
                               "' exceeds recursive stack frame limit (" + std::to_string(limit) +
                               " bytes)");
                } else {
                    report(var->getSourceRange(),
                           kind + var->getNameAsString() + "' (" + std::to_string(bytes) +
                               " bytes) exceeds stack frame limit (" + std::to_string(limit) +
                               " bytes)");
                }
            }
        }
        for (const auto& [range, bytes] : collector.temporaries) {
            if (bytes > limit) {
                flagged_individual = true;
                if (rec) {
                    report(range,
                           "temporary object (" + std::to_string(bytes) +
                               " bytes) in recursive function '" + fn_name +
                               "' exceeds recursive stack frame limit (" + std::to_string(limit) +
                               " bytes)");
                } else {
                    report(range,
                           "temporary object (" + std::to_string(bytes) +
                               " bytes) exceeds stack frame limit (" + std::to_string(limit) +
                               " bytes)");
                }
            }
        }
        for (const auto& [range, bytes] : collector.outgoing_args) {
            if (bytes > limit) {
                flagged_individual = true;
                if (rec) {
                    report(range,
                           "outgoing argument (" + std::to_string(bytes) +
                               " bytes) in recursive function '" + fn_name +
                               "' exceeds recursive stack frame limit (" + std::to_string(limit) +
                               " bytes)");
                } else {
                    report(range,
                           "outgoing argument (" + std::to_string(bytes) +
                               " bytes) exceeds stack frame limit (" + std::to_string(limit) +
                               " bytes)");
                }
            }
        }
        const uint64_t effective_total = collector.effective_total_bytes();
        if (!flagged_individual && effective_total > limit) {
            if (rec) {
                report(fn->getLocation(),
                       "stack frame size of recursive function '" + fn_name + "' (" +
                           std::to_string(effective_total) +
                           " bytes) exceeds recursive stack frame limit (" +
                           std::to_string(limit) + " bytes)");
            } else {
                report(fn->getLocation(),
                       "stack frame size of '" + fn_name + "' (" +
                           std::to_string(effective_total) + " bytes) exceeds limit (" +
                           std::to_string(limit) + " bytes)");
            }
        }
    }

    bool finish_analysis() {
        const unsigned n = static_cast<unsigned>(funcs.size());
        if (n == 0 && defaulted_ctors.empty()) return true;

        // 1. Build TU-local virtual-override index and call graph across all collected definitions.
        llvm::DenseMap<const CXXMethodDecl*, std::vector<unsigned>> virtual_overrides;
        for (unsigned u = 0; u < n; ++u) {
            const auto* md = dyn_cast<CXXMethodDecl>(funcs[u]);
            if (!md || !md->isVirtual()) continue;
            llvm::SmallPtrSet<const CXXMethodDecl*, 8> seen_bases;
            llvm::SmallVector<const CXXMethodDecl*, 8> stack;
            stack.push_back(md);
            while (!stack.empty()) {
                const CXXMethodDecl* cur = stack.pop_back_val();
                for (const CXXMethodDecl* base : cur->overridden_methods()) {
                    if (!base) continue;
                    const auto* base_canon = cast<CXXMethodDecl>(base->getCanonicalDecl());
                    if (seen_bases.insert(base_canon).second) {
                        virtual_overrides[base_canon].push_back(u);
                        stack.push_back(base);
                    }
                }
            }
        }

        llvm::DenseMap<const CXXRecordDecl*, std::vector<const CXXRecordDecl*>>
            virtual_dtor_overrides;
        for (const CXXRecordDecl* rec : implicit_virtual_dtor_records) {
            llvm::SmallPtrSet<const CXXRecordDecl*, 8> seen_bases;
            llvm::SmallVector<const CXXRecordDecl*, 8> stack;
            stack.push_back(rec);
            while (!stack.empty()) {
                const CXXRecordDecl* cur = stack.pop_back_val();
                for (const auto& base : cur->bases()) {
                    const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl();
                    if (!brec || !brec->isCompleteDefinition()) continue;
                    const auto* bcanon = cast<CXXRecordDecl>(brec->getCanonicalDecl());
                    if (!seen_bases.insert(bcanon).second) continue;
                    const CXXDestructorDecl* bdtor = brec->getDestructor();
                    if (!bdtor || bdtor->isVirtual()) {
                        virtual_dtor_overrides[bcanon].push_back(rec);
                    }
                    stack.push_back(brec);
                }
            }
        }

        std::vector<CallEdge> all_edges;
        std::vector<std::vector<unsigned>> adj(n);

        for (unsigned u = 0; u < n; ++u) {
            const size_t before = all_edges.size();
            if (const auto* ctor = dyn_cast<CXXConstructorDecl>(funcs[u])) {
                CallCollector ctor_collector(context, funcs, func_index, virtual_overrides,
                                             virtual_dtor_overrides, u, all_edges,
                                             /*in_ctor_init=*/true, ctor->getLocation());
                for (const CXXCtorInitializer* init : ctor->inits()) {
                    if (init && init->getInit()) {
                        ctor_collector.TraverseStmt(init->getInit());
                    }
                }
                if (context.getLangOpts().CXXExceptions) {
                    if (const CXXRecordDecl* rec = ctor->getParent(); rec && !rec->isUnion()) {
                        if (ctor->isDelegatingConstructor()) {
                            ctor_collector.record_record_dtor(rec, ctor->getLocation(),
                                                              /*always_live=*/false,
                                                              /*is_ctor_unwind=*/true);
                        } else {
                            llvm::DenseMap<const CXXRecordDecl*, const Expr*> base_inits;
                            llvm::DenseMap<const FieldDecl*, const Expr*> field_inits;
                            for (const CXXCtorInitializer* init : ctor->inits()) {
                                if (!init || !init->getInit()) continue;
                                if (init->isBaseInitializer()) {
                                    if (const CXXRecordDecl* brec =
                                            init->getBaseClass()->getAsCXXRecordDecl()) {
                                        base_inits[cast<CXXRecordDecl>(brec->getCanonicalDecl())] =
                                            init->getInit();
                                    }
                                } else if (init->isMemberInitializer() && init->getMember()) {
                                    field_inits[cast<FieldDecl>(
                                        init->getMember()->getCanonicalDecl())] = init->getInit();
                                }
                            }
                            struct CtorSubobj {
                                QualType ty;
                                const Expr* init = nullptr;
                            };
                            llvm::SmallVector<CtorSubobj, 8> subobjs;
                            for (const auto& base : rec->vbases()) {
                                const Expr* init = nullptr;
                                if (const CXXRecordDecl* brec =
                                        base.getType()->getAsCXXRecordDecl()) {
                                    auto it =
                                        base_inits.find(cast<CXXRecordDecl>(brec->getCanonicalDecl()));
                                    if (it != base_inits.end()) init = it->second;
                                }
                                subobjs.push_back({base.getType(), init});
                            }
                            for (const auto& base : rec->bases()) {
                                if (base.isVirtual()) continue;
                                const Expr* init = nullptr;
                                if (const CXXRecordDecl* brec =
                                        base.getType()->getAsCXXRecordDecl()) {
                                    auto it =
                                        base_inits.find(cast<CXXRecordDecl>(brec->getCanonicalDecl()));
                                    if (it != base_inits.end()) init = it->second;
                                }
                                subobjs.push_back({base.getType(), init});
                            }
                            for (const FieldDecl* field : rec->fields()) {
                                if (field->isUnnamedBitField()) continue;
                                const Expr* init = nullptr;
                                auto it = field_inits.find(
                                    cast<FieldDecl>(field->getCanonicalDecl()));
                                if (it != field_inits.end()) init = it->second;
                                subobjs.push_back({field->getType(), init});
                            }
                            bool any_init_after_throws = false;
                            for (size_t i = subobjs.size(); i > 0; --i) {
                                const auto& sub = subobjs[i - 1];
                                ctor_collector.record_implicit_dtor(
                                    sub.ty, ctor->getLocation(),
                                    /*always_live=*/any_init_after_throws,
                                    /*anchor_var=*/nullptr, /*anchor_stmt=*/nullptr,
                                    /*anchor_field=*/nullptr, /*anchor_base_rec=*/nullptr,
                                    /*dynamic_dispatch=*/false,
                                    /*is_ctor_unwind=*/!any_init_after_throws);
                                if (sub.init && default_expr_may_throw(context, sub.init, 0)) {
                                    any_init_after_throws = true;
                                }
                            }
                        }
                    }
                }
            }
            CallCollector collector(context, funcs, func_index, virtual_overrides,
                                    virtual_dtor_overrides, u, all_edges,
                                    /*in_ctor_init=*/false);
            for (const ParmVarDecl* param : funcs[u]->parameters()) {
                if (param && !param->getType()->isReferenceType()) {
                    collector.record_implicit_dtor(param->getType(), param->getSourceRange(),
                                                   /*always_live=*/false, /*anchor_var=*/param);
                }
            }
            if (const auto* dtor_decl = dyn_cast<CXXDestructorDecl>(funcs[u])) {
                // Unions never implicitly destroy members; explicit calls in
                // the destructor body are collected normally below.
                if (const CXXRecordDecl* rec = dtor_decl->getParent(); rec && !rec->isUnion()) {
                    for (const auto& base : rec->bases()) {
                        const CXXRecordDecl* brec = base.getType()->getAsCXXRecordDecl();
                        const CXXRecordDecl* bcanon =
                            brec ? cast<CXXRecordDecl>(brec->getCanonicalDecl()) : nullptr;
                        collector.record_implicit_dtor(base.getType(), dtor_decl->getLocation(),
                                                       /*always_live=*/(bcanon == nullptr),
                                                       /*anchor_var=*/nullptr,
                                                       /*anchor_stmt=*/nullptr,
                                                       /*anchor_field=*/nullptr,
                                                       /*anchor_base_rec=*/bcanon);
                    }
                    for (const FieldDecl* field : rec->fields()) {
                        if (field->isUnnamedBitField()) continue;
                        const auto* fcanon = cast<FieldDecl>(field->getCanonicalDecl());
                        collector.record_implicit_dtor(field->getType(), dtor_decl->getLocation(),
                                                       /*always_live=*/false,
                                                       /*anchor_var=*/nullptr,
                                                       /*anchor_stmt=*/nullptr,
                                                       /*anchor_field=*/fcanon,
                                                       /*anchor_base_rec=*/nullptr);
                    }
                }
            }
            collector.TraverseStmt(funcs[u]->getBody());
            for (size_t i = before; i < all_edges.size(); ++i) {
                adj[u].push_back(all_edges[i].v);
            }
        }

        // 2. Compute initial strongly connected components (iterative Tarjan).
        std::vector<int> scc_id;
        std::vector<std::vector<unsigned>> sccs;
        compute_sccs_iterative(n, adj, scc_id, sccs);

        // 3. Filter candidate recursive edges through CFG reachability BEFORE Rule B so
        //    unreachable self/mutual calls (e.g. inside `if (false)`) do not misclassify
        //    non-recursive functions as recursive.
        std::vector<std::vector<CallEdge*>> edges_by_scc(sccs.size());
        for (CallEdge& e : all_edges) {
            if (scc_id[e.u] == scc_id[e.v]) {
                const size_t sid = static_cast<size_t>(scc_id[e.u]);
                if (sccs[sid].size() > 1 || e.u == e.v) {
                    edges_by_scc[sid].push_back(&e);
                }
            }
        }

        const auto edge_range = [](const CallEdge* e) -> SourceRange {
            if (e->implicit_range.isValid()) return e->implicit_range;
            return e->call_expr ? e->call_expr->getSourceRange() : SourceRange{};
        };

        std::vector<CallEdge*> all_live_edges;
        std::vector<std::vector<unsigned>> live_adj(n);
        std::vector<bool> live_has_self_edge(n, false);

        for (size_t sid = 0; sid < sccs.size(); ++sid) {
            auto& scc = sccs[sid];
            auto& raw_edges = edges_by_scc[sid];
            if (raw_edges.empty()) continue;

            bool any_in_scope = false;
            for (unsigned u : scc) {
                if (in_scope(funcs[u]->getLocation())) {
                    any_in_scope = true;
                    break;
                }
            }
            if (!any_in_scope) {
                for (CallEdge* e : raw_edges) {
                    const SourceLocation eloc = edge_range(e).getBegin();
                    if (eloc.isValid() && in_scope(eloc)) {
                        any_in_scope = true;
                        break;
                    }
                }
            }
            if (!any_in_scope) continue;

            llvm::DenseMap<unsigned, std::vector<CallEdge*>> out_by_fn;
            for (CallEdge* e : raw_edges) out_by_fn[e->u].push_back(e);
            for (unsigned u : scc) {
                auto it = out_by_fn.find(u);
                if (it != out_by_fn.end()) {
                    analyze_function_calls(u, it->second);
                }
            }

            for (CallEdge* e : raw_edges) {
                if ((e->is_implicit_dtor && !e->implicit_dtor_dead) ||
                    (!e->is_implicit_dtor && e->call_expr != nullptr)) {
                    all_live_edges.push_back(e);
                    live_adj[e->u].push_back(e->v);
                    if (e->u == e->v) live_has_self_edge[e->u] = true;
                }
            }
        }

        // Recompute SCCs on reachable edges for accurate recursive-frame classification.
        std::vector<int> live_scc_id;
        std::vector<std::vector<unsigned>> live_sccs;
        compute_sccs_iterative(n, live_adj, live_scc_id, live_sccs);

        std::vector<bool> is_recursive(n, false);
        for (unsigned u = 0; u < n; ++u) {
            const auto& comp = live_sccs[static_cast<size_t>(live_scc_id[u])];
            if (comp.size() > 1 || live_has_self_edge[u]) is_recursive[u] = true;
        }

        // 4. Rule B: Check stack frame size (stricter threshold for truly recursive functions),
        //    and validate SAFECPP_MAX_RECURSION_DEPTH annotations on all in-scope functions.
        for (unsigned u = 0; u < n; ++u) {
            check_frame_size_for_decl(funcs[u], is_recursive[u], /*is_defaulted_ctor=*/false);
        }
        for (size_t i = 0; i < defaulted_ctors.size(); ++i) {
            check_frame_size_for_decl(defaulted_ctors[i], /*rec=*/false,
                                      /*is_defaulted_ctor=*/true);
        }

        // 5. Rule C: Verify bounded depth proof on each recomputed reachable recursive SCC.
        std::vector<std::vector<CallEdge*>> live_edges_by_live_scc(live_sccs.size());
        for (CallEdge* e : all_live_edges) {
            if (live_scc_id[e->u] == live_scc_id[e->v]) {
                const size_t lsid = static_cast<size_t>(live_scc_id[e->u]);
                if (live_sccs[lsid].size() > 1 || e->u == e->v) {
                    live_edges_by_live_scc[lsid].push_back(e);
                }
            }
        }

        for (size_t lsid = 0; lsid < live_sccs.size(); ++lsid) {
            auto& scc = live_sccs[lsid];
            auto& live_edges = live_edges_by_live_scc[lsid];
            if (live_edges.empty()) continue;

            if (check_scc_proof_with_kind(scc, live_edges, ProofKind::Budget) ||
                check_scc_proof_with_kind(scc, live_edges, ProofKind::IntDesc) ||
                check_scc_proof_with_kind(scc, live_edges, ProofKind::IntAsc)) {
                continue;
            }

            // Report unproven recursive call edges.
            const auto format_prefix = [&](const FunctionDecl* caller) {
                if (decl_has_annot_any_redecl(caller, "safecpp.bounded_recursion")) {
                    return "function '" + describe_func(caller) +
                           "' annotated SAFECPP_BOUNDED_RECURSION has unproven ";
                }
                return std::string{};
            };
            size_t emitted_for_scc = 0;
            for (CallEdge* e : live_edges) {
                const SourceRange erange = edge_range(e);
                const bool has_strict = llvm::any_of(
                    e->transitions, [](const Transition& t) { return t.is_strict; });
                const std::string prefix = format_prefix(funcs[e->u]);
                if (scc.size() == 1) {
                    const bool self_strict = llvm::any_of(
                        e->transitions,
                        [](const Transition& t) { return t.is_strict && t.pu == t.pv; });
                    if (self_strict) continue;
                    report(erange,
                           prefix + "recursive call to '" + describe_func(funcs[e->v]) + "' " +
                               e->failure_reason);
                    ++emitted_for_scc;
                } else {
                    const std::string msg =
                        has_strict
                            ? (prefix + "mutually recursive call to '" +
                               describe_func(funcs[e->v]) +
                               "' participates in an unbounded cycle with '" +
                               describe_func(funcs[e->u]) +
                               "' (no consistent strictly decreasing depth or "
                               "recursion_budget descent on cycle)")
                            : (prefix + "mutually recursive call to '" +
                               describe_func(funcs[e->v]) +
                               "' participates in an unbounded cycle with '" +
                               describe_func(funcs[e->u]) + "' (" + e->failure_reason + ")");
                    report(erange, msg);
                    ++emitted_for_scc;
                }
            }
            if (emitted_for_scc == 0) {
                for (CallEdge* e : live_edges) {
                    const SourceRange erange = edge_range(e);
                    report(erange,
                           format_prefix(funcs[e->u]) + "recursive call to '" +
                               describe_func(funcs[e->v]) +
                               "' does not advance a consistent depth or recursion_budget "
                               "parameter across all recursive calls");
                }
            }
        }
        return true;
    }
};
