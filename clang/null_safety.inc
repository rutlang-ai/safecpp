// Strict null-pointer safety gate (Non-Null-by-Proof CFG dataflow analysis):
// - Treats all unannotated raw pointers (parameters, struct fields, external
//   return values, and nullable/smart pointers) as potentially null unless
//   proven non-null on EVERY reaching CFG path.
// - Accepts dereferences (*p, p->m, p[i], p->*pm, fp(...), &p->m, smart-ptr
//   deref) and non-null sinks (SAFECPP_NONNULL / _Nonnull / __attribute__((nonnull)),
//   returns_nonnull, standard C non-null library calls) only when the pointer is
//   proven non-null via:
//     * CFG null guards on all paths (if (!p) return/trap/throw, if (p) *p,
//       p && *p, !p || *p, p ? *p : 0, while (p) { ... p = p->next; }, assert(p)),
//     * intrinsically non-null sources (&x, array/fn decay, string literal, this,
//       throwing new, safecpp::non_null<T*>::get(), c_string_view::c_str(),
//       bounded_cstring_writer::c_str(), std::basic_string::c_str()/data(),
//       non-empty std::array::data(), std::make_unique/make_shared, stdin/out/err),
//     * explicit SAFECPP_NONNULL / SAFECPP_NUL_TERMINATED / _Nonnull /
//       __attribute__((nonnull)) / __attribute__((returns_nonnull)) contracts.
// - Soundly invalidates proven non-nullness on reassignments, address escapes
//   (&p), indirect writes (*pp = ...), non-const reference aliases, ref-captured
//   closure invocations, non-const method calls on bases, std::move / reset /
//   release on smart pointers, and dynamic_cast<T*>.
class NullSafetyVisitor : public RecursiveASTVisitor<NullSafetyVisitor> {
    ASTContext& context;
    std::string checkout;
    std::set<std::pair<unsigned, std::string>> reported;
    const CXXRecordDecl* current_this_rec = nullptr;
    SourceRange diag_range_override;
    unsigned default_init_depth = 0;
    unsigned default_arg_depth = 0;
    std::set<const CXXConstructorDecl*> checked_defaulted_ctors;

    struct ThisDependencyFinder : public RecursiveASTVisitor<ThisDependencyFinder> {
        const RecordDecl* owner_rd = nullptr;
        bool found = false;

        explicit ThisDependencyFinder(const RecordDecl* rd) : owner_rd(rd) {}

        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseRequiresExpr(RequiresExpr*) { return true; }
        bool TraverseRecordDecl(RecordDecl*) { return true; }

        bool TraverseLambdaExpr(LambdaExpr* le) {
            if (!le) return true;
            for (const LambdaCapture& cap : le->captures()) {
                if (cap.capturesThis()) {
                    found = true;
                    return false;
                }
            }
            for (Expr* cinit : le->capture_inits()) {
                if (cinit && !TraverseStmt(cinit)) return false;
            }
            return true;
        }

        bool VisitCXXThisExpr(CXXThisExpr* te) {
            if (!te) return true;
            if (!owner_rd) {
                found = true;
                return false;
            }
            const CXXRecordDecl* te_rec = te->getType()->getPointeeCXXRecordDecl();
            const CXXRecordDecl* cxx_owner = dyn_cast<CXXRecordDecl>(owner_rd);
            if (!te_rec || te_rec->getCanonicalDecl() == owner_rd->getCanonicalDecl() ||
                (cxx_owner && cxx_owner->hasDefinition() && cxx_owner->isDerivedFrom(te_rec))) {
                found = true;
                return false;
            }
            return true;
        }
    };

    static bool expr_uses_enclosing_this(const Expr* init, const RecordDecl* owner_rd) {
        if (!init) return false;
        ThisDependencyFinder finder(owner_rd);
        finder.TraverseStmt(const_cast<Expr*>(init));
        return finder.found;
    }

    static bool record_has_deferred_nonnull_field(const RecordDecl* rd) {
        if (!rd || !rd->isCompleteDefinition()) return false;
        for (const FieldDecl* fd : rd->fields()) {
            if (!fd || !fd->hasInClassInitializer()) continue;
            if (!is_trackable_ptr_type(fd->getType()) ||
                !is_decl_annotated_nonnull(fd, fd->getType())) {
                continue;
            }
            if (expr_uses_enclosing_this(fd->getInClassInitializer(), rd)) return true;
        }
        return false;
    }

    struct PointerKey {
        // nullptr root represents `this` inside a member function; otherwise a local/global VarDecl.
        const VarDecl* root = nullptr;
        // nullptr entry represents a unary dereference step (`*`); otherwise a FieldDecl member.
        llvm::SmallVector<const FieldDecl*, 4> fields;
        // Disambiguating non-virtual base-subobject path steps for repeated non-virtual bases:
        // (index in `fields`, canonical CXXRecordDecl* along the derived-to-base path).
        // Empty for unique/virtual base paths so canonical keys remain unchanged.
        llvm::SmallVector<std::pair<unsigned, const CXXRecordDecl*>, 2> base_steps;

        bool operator<(const PointerKey& o) const {
            if (root != o.root) return root < o.root;
            if (fields.size() != o.fields.size()) return fields.size() < o.fields.size();
            for (size_t i = 0; i < fields.size(); ++i) {
                if (fields[i] != o.fields[i]) return fields[i] < o.fields[i];
            }
            if (base_steps.size() != o.base_steps.size()) {
                return base_steps.size() < o.base_steps.size();
            }
            for (size_t i = 0; i < base_steps.size(); ++i) {
                if (base_steps[i] != o.base_steps[i]) return base_steps[i] < o.base_steps[i];
            }
            return false;
        }

        bool operator==(const PointerKey& o) const {
            return root == o.root && fields == o.fields && base_steps == o.base_steps;
        }

        bool has_prefix(const PointerKey& prefix) const {
            if (root != prefix.root || fields.size() < prefix.fields.size()) return false;
            for (size_t i = 0; i < prefix.fields.size(); ++i) {
                if (fields[i] != prefix.fields[i]) return false;
            }
            // Match base path at every field index specified in `prefix.base_steps`.
            // Indices omitted from `prefix.base_steps` (e.g., whole-object prefixes or expanded
            // base-pointer aliases) match any base path so indirect invalidations stay sound.
            // At `idx == prefix.fields.size()` (pending base-ref alias path), match as a prefix.
            size_t pi = 0;
            while (pi < prefix.base_steps.size()) {
                const unsigned idx = prefix.base_steps[pi].first;
                size_t pe = pi;
                while (pe < prefix.base_steps.size() && prefix.base_steps[pe].first == idx) ++pe;
                size_t ti = 0;
                while (ti < base_steps.size() && base_steps[ti].first < idx) ++ti;
                size_t te = ti;
                while (te < base_steps.size() && base_steps[te].first == idx) ++te;
                if (idx == prefix.fields.size()) {
                    if (pe - pi > te - ti) return false;
                } else {
                    if (pe - pi != te - ti) return false;
                }
                for (size_t k = 0; k < pe - pi; ++k) {
                    if (prefix.base_steps[pi + k].second != base_steps[ti + k].second) {
                        return false;
                    }
                }
                pi = pe;
            }
            return true;
        }

        std::string describe() const {
            std::string s = root ? root->getNameAsString() : "this";
            for (size_t i = 0; i < fields.size(); ++i) {
                const FieldDecl* f = fields[i];
                if (!f) {
                    s = "*" + s;
                } else if (i > 0 && !fields[i - 1]) {
                    s = "(" + s + ")." + f->getNameAsString();
                } else {
                    s += ".";
                    s += f->getNameAsString();
                }
            }
            return s;
        }
    };

    struct NonNullContractKey {
        PointerKey key;
        // True when one or more array dimensions were traversed (e.g., `this.a.p` for `I a[N];`).
        bool is_array_elem = false;
        // True when `is_array_elem` and every traversed array dimension has constant size 1.
        bool is_unit_array = false;

        bool operator<(const NonNullContractKey& o) const {
            if (key < o.key) return true;
            if (o.key < key) return false;
            if (is_array_elem != o.is_array_elem) return is_array_elem < o.is_array_elem;
            return is_unit_array < o.is_unit_array;
        }

        bool operator==(const NonNullContractKey& o) const {
            return key == o.key && is_array_elem == o.is_array_elem &&
                   is_unit_array == o.is_unit_array;
        }
    };

    enum class NullStatus {
        ProvenNonNull,
        ProvenNull,
        MayBeNull,
        Unchecked,
    };

    struct FlowState {
        // MUST-sets (intersected at CFG joins).
        std::set<PointerKey> proven_nonnull;
        std::set<PointerKey> proven_null;
        std::map<const VarDecl*, PointerKey> ref_aliases;
        // MAY-sets (unioned at CFG joins).
        std::set<PointerKey> may_be_null;
        std::map<const VarDecl*, std::set<PointerKey>> multi_ref_aliases;
        std::set<const VarDecl*> unknown_ref_vars;
        std::map<const VarDecl*, std::set<PointerKey>> ptr_slot_aliases;
        std::set<const VarDecl*> unknown_ptr_slots;
        std::set<PointerKey> escaped_keys;
        std::map<PointerKey, std::set<PointerKey>> obj_ptr_aliases;
        std::set<PointerKey> escaped_obj_keys;
        std::set<PointerKey> const_escaped_obj_keys;
        std::set<PointerKey> unknown_obj_ptrs;
        struct PtrCaptureSnapshot {
            std::set<PointerKey> mut_obj_targets;
            std::set<PointerKey> const_obj_targets;
            std::set<PointerKey> ptr_slot_targets;
            bool unknown_mut_obj = false;
            bool unknown_const_obj = false;
            bool unknown_ptr_slot = false;

            bool empty() const {
                return mut_obj_targets.empty() && const_obj_targets.empty() &&
                       ptr_slot_targets.empty() && !unknown_mut_obj && !unknown_const_obj &&
                       !unknown_ptr_slot;
            }

            bool operator==(const PtrCaptureSnapshot& o) const {
                return mut_obj_targets == o.mut_obj_targets &&
                       const_obj_targets == o.const_obj_targets &&
                       ptr_slot_targets == o.ptr_slot_targets &&
                       unknown_mut_obj == o.unknown_mut_obj &&
                       unknown_const_obj == o.unknown_const_obj &&
                       unknown_ptr_slot == o.unknown_ptr_slot;
            }
        };

        struct ReceiverTargetSnapshot {
            std::set<std::pair<PointerKey, bool>> direct_keys;
            std::set<std::pair<PointerKey, bool>> obj_targets;
            std::set<std::pair<PointerKey, bool>> reset_targets;
            bool has_unknown = false;
            bool obj_has_unknown = false;

            bool operator==(const ReceiverTargetSnapshot& o) const {
                return direct_keys == o.direct_keys && obj_targets == o.obj_targets &&
                       reset_targets == o.reset_targets && has_unknown == o.has_unknown &&
                       obj_has_unknown == o.obj_has_unknown;
            }
        };

        struct ArgAliasSnapshot {
            std::set<PointerKey> obj_targets;
            bool obj_has_unknown = false;
            std::set<PointerKey> slot_targets;
            bool slot_has_unknown = false;

            bool operator==(const ArgAliasSnapshot& o) const {
                return obj_targets == o.obj_targets && obj_has_unknown == o.obj_has_unknown &&
                       slot_targets == o.slot_targets && slot_has_unknown == o.slot_has_unknown;
            }
        };

        std::map<const VarDecl*, std::set<PointerKey>> lambda_ref_captures;
        std::map<const VarDecl*, PtrCaptureSnapshot> lambda_ptr_captures;
        // Pre-mutation status snapshots (e.g. smart-ptr move ctors and release() calls) carried
        // across CFG block boundaries (including AddEHEdges splits).
        std::map<const Expr*, NullStatus> pre_expr_status;
        // Pre-argument receiver target snapshots (e.g. `a->clear((a = &t, 0))`).
        std::map<const Expr*, ReceiverTargetSnapshot> pre_receiver_targets;
        // Pre-argument alias/pointee target snapshots (e.g. `Clear c{a, (a = &t, 0)}`).
        std::map<const Expr*, ArgAliasSnapshot> pre_arg_targets;
        // Persistent SAFECPP_NONNULL contracts invalidated by mutable escapes or array writes.
        std::set<NonNullContractKey> dirty_nonnull_contracts;
        // Persistent (especially array-element) SAFECPP_NONNULL contracts aliased by ref/ptr-slot
        // local variables.
        std::map<const VarDecl*, std::set<NonNullContractKey>> ref_nonnull_contracts;
        std::map<const VarDecl*, std::set<NonNullContractKey>> ptr_slot_nonnull_contracts;
        // Persistent SAFECPP_NONNULL contracts mutably aliased by an object (or subobject) that
        // may execute a destructor or member call after a restoring assignment.
        std::map<PointerKey, std::set<NonNullContractKey>> obj_nonnull_contracts;
        // Same for temporary objects keyed by their CXXBindTemporaryExpr.
        std::map<const CXXBindTemporaryExpr*, std::set<NonNullContractKey>> temp_nonnull_contracts;

        bool operator==(const FlowState& o) const {
            return proven_nonnull == o.proven_nonnull && proven_null == o.proven_null &&
                   ref_aliases == o.ref_aliases && may_be_null == o.may_be_null &&
                   multi_ref_aliases == o.multi_ref_aliases &&
                   unknown_ref_vars == o.unknown_ref_vars &&
                   ptr_slot_aliases == o.ptr_slot_aliases &&
                   unknown_ptr_slots == o.unknown_ptr_slots &&
                   escaped_keys == o.escaped_keys &&
                   obj_ptr_aliases == o.obj_ptr_aliases &&
                   escaped_obj_keys == o.escaped_obj_keys &&
                   const_escaped_obj_keys == o.const_escaped_obj_keys &&
                   unknown_obj_ptrs == o.unknown_obj_ptrs &&
                   lambda_ref_captures == o.lambda_ref_captures &&
                   lambda_ptr_captures == o.lambda_ptr_captures &&
                   pre_expr_status == o.pre_expr_status &&
                   pre_receiver_targets == o.pre_receiver_targets &&
                   pre_arg_targets == o.pre_arg_targets &&
                   dirty_nonnull_contracts == o.dirty_nonnull_contracts &&
                   ref_nonnull_contracts == o.ref_nonnull_contracts &&
                   ptr_slot_nonnull_contracts == o.ptr_slot_nonnull_contracts &&
                   obj_nonnull_contracts == o.obj_nonnull_contracts &&
                   temp_nonnull_contracts == o.temp_nonnull_contracts;
        }
    };

    bool in_scope(SourceLocation loc) const {
        const auto& source = context.getSourceManager();
        loc = source.getExpansionLoc(loc);
        if (loc.isInvalid() || source.isInSystemHeader(loc)) return false;
        const auto file = source.getFileEntryRefForID(source.getFileID(loc));
        if (!file) return false;
        const llvm::StringRef name = file->getName();
        const llvm::StringRef real = file->getFileEntry().tryGetRealPathName();
        // Narrow TCB for reviewed safecpp freestanding headers included via -I.
        auto is_safecpp_tcb_header = [](llvm::StringRef p) {
            return p.contains("/include/safecpp/") && p.ends_with(".h");
        };
        if (is_safecpp_tcb_header(name) || is_safecpp_tcb_header(real)) return false;
        if (checkout.empty()) return true;
        auto runtime = [&](llvm::StringRef path) {
            return path.consume_front(checkout) && path.consume_front("/") &&
                   (path.starts_with("src/runtime/") || path.starts_with("include/rut/runtime/"));
        };
        return runtime(name) || runtime(real);
    }

    void report(SourceRange range, const std::string& reason) {
        const SourceRange eff_range = diag_range_override.isValid() ? diag_range_override : range;
        const auto& sm = context.getSourceManager();
        const SourceLocation loc = sm.getExpansionLoc(eff_range.getBegin());
        if (!in_scope(loc)) return;
        if (!reported.emplace(loc.getRawEncoding(), reason).second) return;
        warnings.report(context, loc, ("[null] " + reason).c_str(), sm.getExpansionRange(eff_range));
    }

    static bool has_annot(const Decl* decl, llvm::StringRef key) {
        if (!decl) return false;
        for (const auto* attr : decl->specific_attrs<AnnotateAttr>()) {
            if (attr->getAnnotation() == key) return true;
        }
        return false;
    }

    static bool decl_has_annot_any_redecl(const Decl* decl, llvm::StringRef key) {
        if (!decl) return false;
        for (const auto* r : decl->redecls()) {
            if (has_annot(r, key)) return true;
        }
        return false;
    }

    static bool type_has_nonnull_qualifier(QualType qt) {
        if (auto nk = qt->getNullability()) return *nk == NullabilityKind::NonNull;
        return false;
    }

    static bool type_has_nullable_qualifier(QualType qt) {
        if (auto nk = qt->getNullability()) return *nk == NullabilityKind::Nullable;
        return false;
    }

    static bool is_shared_ptr_type(QualType qt) {
        qt = qt.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        const auto* rec = qt->getAsCXXRecordDecl();
        return rec && rec->isInStdNamespace() && rec->getIdentifier() &&
               rec->getName() == "shared_ptr";
    }

    static bool is_smart_ptr_type(QualType qt) {
        if (is_shared_ptr_type(qt)) return true;
        qt = qt.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        const auto* rec = qt->getAsCXXRecordDecl();
        return rec && rec->isInStdNamespace() && rec->getIdentifier() &&
               rec->getName() == "unique_ptr";
    }

    static bool is_nullable_ptr_type(QualType qt) {
        qt = qt.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        const auto* rec = qt->getAsCXXRecordDecl();
        if (!rec || !rec->getIdentifier() || rec->getName() != "nullable_ptr") return false;
        const auto* ns = dyn_cast_or_null<NamespaceDecl>(rec->getDeclContext());
        return ns && ns->getName() == "safecpp";
    }

    static bool is_non_null_wrapper_type(QualType qt) {
        qt = qt.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        const auto* rec = qt->getAsCXXRecordDecl();
        if (!rec || !rec->getIdentifier() || rec->getName() != "non_null") return false;
        const auto* ns = dyn_cast_or_null<NamespaceDecl>(rec->getDeclContext());
        return ns && ns->getName() == "safecpp";
    }

    static bool is_trackable_ptr_type(QualType qt) {
        qt = qt.getNonReferenceType();
        return qt->isPointerType() || qt->isMemberPointerType() || is_smart_ptr_type(qt) ||
               is_nullable_ptr_type(qt);
    }

    static bool is_null_pointer_literal(ASTContext& ctx, const Expr* expr) {
        if (!expr) return false;
        expr = expr->IgnoreParens();
        if (isa<CXXNullPtrLiteralExpr>(expr) || isa<GNUNullExpr>(expr)) return true;
        if (const auto* imp = dyn_cast<ImplicitCastExpr>(expr)) {
            if (imp->getCastKind() == CK_NullToPointer ||
                imp->getCastKind() == CK_NullToMemberPointer)
                return true;
            return is_null_pointer_literal(ctx, imp->getSubExpr());
        }
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr)) {
            const Expr* sub = cast->getSubExpr()->IgnoreParenImpCasts();
            if (isa<CXXNullPtrLiteralExpr>(sub) || isa<GNUNullExpr>(sub)) return true;
            if (sub->getType()->isIntegerType()) {
                if (auto val = sub->getIntegerConstantExpr(ctx)) {
                    if (val->isZero()) return true;
                }
            }
            if (cast->getCastKind() == CK_NullToPointer ||
                cast->getCastKind() == CK_NullToMemberPointer)
                return true;
        }
        if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(expr))
            return is_null_pointer_literal(ctx, mat->getSubExpr());
        if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(expr))
            return is_null_pointer_literal(ctx, bind->getSubExpr());
        return false;
    }

    static bool is_zero_int_constant(ASTContext& ctx, const Expr* expr) {
        if (!expr || !expr->getType()->isIntegerType()) return false;
        if (auto val = expr->getIntegerConstantExpr(ctx)) return val->isZero();
        return false;
    }

    bool is_std_stream_global(const ValueDecl* vd) const {
        const auto* var = dyn_cast_or_null<VarDecl>(vd);
        if (!var || !var->getIdentifier() || !var->hasGlobalStorage()) return false;
        const llvm::StringRef name = var->getName();
        if (name != "stdin" && name != "stdout" && name != "stderr") return false;
        const auto* canon = cast<VarDecl>(var->getCanonicalDecl());
        if (!canon->getDeclContext()->getRedeclContext()->isTranslationUnit()) return false;
        if (!context.getSourceManager().isInSystemHeader(canon->getLocation()) &&
            !canon->isExternC()) {
            return false;
        }
        const QualType ty = canon->getType();
        return ty->isPointerType() && ty->getPointeeType()->isRecordType();
    }

    static bool is_known_nullable_callee(const FunctionDecl* fn, std::string& label) {
        if (!fn || !fn->getIdentifier()) return false;
        const llvm::StringRef name = fn->getName();
        if (decl_has_annot_any_redecl(fn, "safecpp.nullable") ||
            type_has_nullable_qualifier(fn->getReturnType())) {
            label = name.str();
            return true;
        }
        static const llvm::StringRef kNullableFns[] = {
            "malloc", "calloc", "realloc", "aligned_alloc", "valloc", "reallocarray",
            "strchr", "strrchr", "strstr", "strpbrk", "memchr", "memrchr", "rawmemchr",
            "getenv", "secure_getenv", "fopen", "fdopen", "freopen", "popen", "tmpfile",
            "dlsym", "dlopen", "getcwd", "realpath", "fgets", "strdup", "strndup",
            "get_if", "any_cast", "try_get", "try_access", "try_open",
            "try_start_lifetime_as", "try_find",
        };
        for (llvm::StringRef k : kNullableFns) {
            if (name == k) {
                label = name.str();
                return true;
            }
        }
        return false;
    }

    static bool is_function_return_nonnull(const FunctionDecl* fn) {
        if (!fn) return false;
        llvm::SmallPtrSet<const FunctionDecl*, 8> visited;
        llvm::SmallVector<const FunctionDecl*, 8> stack;
        stack.push_back(fn);
        while (!stack.empty()) {
            const FunctionDecl* cur = stack.pop_back_val();
            if (!cur || !visited.insert(cur->getCanonicalDecl()).second) continue;
            if (decl_has_annot_any_redecl(cur, "safecpp.nonnull") ||
                decl_has_annot_any_redecl(cur, "safecpp.nul_terminated") ||
                type_has_nonnull_qualifier(cur->getReturnType())) {
                return true;
            }
            for (const auto* redecl : cur->redecls()) {
                if (redecl->hasAttr<ReturnsNonNullAttr>()) return true;
            }
            if (const auto* md = dyn_cast<CXXMethodDecl>(cur)) {
                for (const CXXMethodDecl* over : md->overridden_methods()) {
                    if (over) stack.push_back(over);
                }
            }
        }
        return false;
    }

    static bool is_trusted_nonnull_callee(const CallExpr* call, const FunctionDecl* fn) {
        if (!fn) return false;
        if (is_function_return_nonnull(fn)) return true;
        if (const auto* md = dyn_cast<CXXMethodDecl>(fn)) {
            const CXXRecordDecl* rec = md->getParent();
            if (rec && rec->getIdentifier() && md->getIdentifier()) {
                const llvm::StringRef rname = rec->getName();
                const llvm::StringRef mname = md->getName();
                const auto* ns = dyn_cast_or_null<NamespaceDecl>(rec->getDeclContext());
                if (ns && ns->getName() == "safecpp") {
                    if (rname == "non_null" && mname == "get") return true;
                    if ((rname == "c_string_view" || rname == "bounded_cstring_writer") &&
                        mname == "c_str")
                        return true;
                }
                if (rec->isInStdNamespace()) {
                    if (rname == "basic_string" && (mname == "c_str" || mname == "data"))
                        return true;
                    if (rname == "array" && mname == "data") {
                        if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rec)) {
                            const auto& targs = cts->getTemplateArgs();
                            if (targs.size() >= 2 &&
                                targs[1].getKind() == TemplateArgument::Integral &&
                                targs[1].getAsIntegral().getZExtValue() > 0) {
                                return true;
                            }
                        }
                    }
                }
            }
            if (md->getOverloadedOperator() == OO_Arrow && rec && rec->getIdentifier()) {
                const auto* ns = dyn_cast_or_null<NamespaceDecl>(rec->getDeclContext());
                if (ns && ns->getName() == "safecpp" && rec->getName() == "non_null") return true;
            }
        }
        if (fn->isInStdNamespace() && fn->getIdentifier()) {
            const llvm::StringRef name = fn->getName();
            if (name == "make_unique" || name == "make_shared" || name == "allocate_shared" ||
                name == "make_unique_for_overwrite" || name == "make_shared_for_overwrite") {
                return true;
            }
        }
        if (call && call->getBuiltinCallee() == Builtin::BI__builtin_addressof) return true;
        return false;
    }

    static const Expr* strip_trivial_wrappers(const Expr* e) {
        while (e) {
            e = e->IgnoreParens();
            if (const auto* exp = dyn_cast<ExprWithCleanups>(e)) {
                e = exp->getSubExpr();
                continue;
            }
            if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mat->getSubExpr();
                continue;
            }
            if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(e)) {
                e = bind->getSubExpr();
                continue;
            }
            if (const auto* ove = dyn_cast<OpaqueValueExpr>(e)) {
                e = ove->getSourceExpr();
                continue;
            }
            if (const auto* imp = dyn_cast<ImplicitCastExpr>(e)) {
                if (imp->getCastKind() == CK_LValueToRValue || imp->getCastKind() == CK_NoOp) {
                    e = imp->getSubExpr();
                    continue;
                }
            }
            break;
        }
        return e;
    }

    static const Expr* strip_non_d2b_lvalue_wrappers(const Expr* e) {
        for (unsigned depth = 0; depth < 16 && e; ++depth) {
            e = strip_trivial_wrappers(e);
            if (!e) return nullptr;
            if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
                if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl())) {
                    if (const Expr* binding = bd->getBinding()) {
                        e = binding;
                        continue;
                    }
                }
            }
            if (const auto* cast = dyn_cast<CastExpr>(e); cast && cast->isGLValue()) {
                const CastKind ck = cast->getCastKind();
                if (ck == CK_NoOp || ck == CK_BaseToDerived || ck == CK_LValueBitCast) {
                    e = cast->getSubExpr();
                    continue;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e);
                bo && bo->getOpcode() == BO_Comma && bo->isGLValue()) {
                e = bo->getRHS();
                continue;
            }
            break;
        }
        return e;
    }

    static const Expr* strip_lvalue_wrappers(const Expr* e) {
        for (unsigned depth = 0; depth < 16 && e; ++depth) {
            e = strip_trivial_wrappers(e);
            if (!e) return nullptr;
            if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
                if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl())) {
                    if (const Expr* binding = bd->getBinding()) {
                        e = binding;
                        continue;
                    }
                }
            }
            if (const auto* cast = dyn_cast<CastExpr>(e); cast && cast->isGLValue()) {
                const CastKind ck = cast->getCastKind();
                if (ck == CK_NoOp || ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase ||
                    ck == CK_BaseToDerived || ck == CK_LValueBitCast) {
                    e = cast->getSubExpr();
                    continue;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e);
                bo && bo->getOpcode() == BO_Comma && bo->isGLValue()) {
                e = bo->getRHS();
                continue;
            }
            break;
        }
        return e;
    }

    static void count_base_paths(const CXXRecordDecl* derived,
                                 const CXXRecordDecl* target_can,
                                 unsigned& nonvirtual_count,
                                 bool& has_virtual,
                                 unsigned depth) {
        if (!derived || !derived->hasDefinition() || !target_can || depth >= 8) return;
        if (derived->getCanonicalDecl() == target_can) return;
        for (const CXXBaseSpecifier& base : derived->bases()) {
            const auto* brd = base.getType()->getAsCXXRecordDecl();
            if (!brd) continue;
            if (base.isVirtual()) {
                if (brd->getCanonicalDecl() == target_can) {
                    has_virtual = true;
                } else {
                    bool dummy_virt = false;
                    unsigned sub_nv = 0;
                    count_base_paths(brd, target_can, sub_nv, dummy_virt, depth + 1);
                    if (sub_nv > 0 || dummy_virt) has_virtual = true;
                }
                continue;
            }
            if (brd->getCanonicalDecl() == target_can) {
                ++nonvirtual_count;
                if (nonvirtual_count >= 2) return;
            } else {
                count_base_paths(brd, target_can, nonvirtual_count, has_virtual, depth + 1);
                if (nonvirtual_count >= 2) return;
            }
        }
    }

    static bool has_ambiguous_base(const CXXRecordDecl* derived,
                                   const CXXRecordDecl* target_base) {
        if (!derived || !target_base) return false;
        const auto* t_can = target_base->getCanonicalDecl();
        if (derived->getCanonicalDecl() == t_can) return false;
        unsigned nonvirtual_count = 0;
        bool has_virtual = false;
        count_base_paths(derived, t_can, nonvirtual_count, has_virtual, 0);
        return nonvirtual_count >= 2 || (nonvirtual_count >= 1 && has_virtual);
    }

    static bool path_reaches_ambiguous_base(const CXXRecordDecl* outer,
                                            const CXXRecordDecl* cur,
                                            unsigned depth = 0) {
        if (!outer || !cur || !cur->hasDefinition() || depth >= 8) return false;
        if (has_ambiguous_base(outer, cur)) return true;
        for (const CXXBaseSpecifier& base : cur->bases()) {
            if (const auto* brd = base.getType()->getAsCXXRecordDecl()) {
                if (path_reaches_ambiguous_base(outer, brd, depth + 1)) return true;
            }
        }
        return false;
    }

    static const Expr* peel_d2b_path(const Expr* expr,
                                     llvm::SmallVectorImpl<const CXXRecordDecl*>& d2b_path) {
        const Expr* base = strip_non_d2b_lvalue_wrappers(expr);
        llvm::SmallVector<llvm::SmallVector<const CXXRecordDecl*, 2>, 2> path_chunks;
        while (const auto* ce = dyn_cast_or_null<CastExpr>(base)) {
            if (ce->getCastKind() != CK_DerivedToBase &&
                ce->getCastKind() != CK_UncheckedDerivedToBase) {
                break;
            }
            llvm::SmallVector<const CXXRecordDecl*, 2> chunk;
            for (const CXXBaseSpecifier* bs : ce->path()) {
                if (bs) {
                    if (const auto* brd = bs->getType()->getAsCXXRecordDecl()) {
                        chunk.push_back(brd->getCanonicalDecl());
                    }
                }
            }
            if (!chunk.empty()) path_chunks.push_back(std::move(chunk));
            base = strip_non_d2b_lvalue_wrappers(ce->getSubExpr());
        }
        for (auto it = path_chunks.rbegin(); it != path_chunks.rend(); ++it) {
            d2b_path.append(it->begin(), it->end());
        }
        return base;
    }

    static QualType extract_pointee_type(QualType qt) {
        qt = qt.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        if (qt->isPointerType()) {
            QualType pt = qt->getPointeeType();
            while (pt->isArrayType()) pt = pt->getAsArrayTypeUnsafe()->getElementType();
            return pt;
        }
        if (is_smart_ptr_type(qt) || is_non_null_wrapper_type(qt) || is_nullable_ptr_type(qt)) {
            if (const auto* rec = qt->getAsCXXRecordDecl()) {
                if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rec)) {
                    const auto& targs = cts->getTemplateArgs();
                    if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                        QualType elem = targs[0].getAsType();
                        if (elem->isPointerType()) elem = elem->getPointeeType();
                        while (elem->isArrayType())
                            elem = elem->getAsArrayTypeUnsafe()->getElementType();
                        return elem;
                    }
                }
            }
        }
        return QualType{};
    }

    static const CXXRecordDecl* enclosing_record_of_key(const PointerKey& key,
                                                        const Expr* fallback_base) {
        QualType qt;
        if (key.fields.empty() && key.root) {
            qt = key.root->getType();
        } else if (!key.fields.empty() && key.fields.back()) {
            qt = key.fields.back()->getType();
        } else if (fallback_base) {
            qt = fallback_base->getType();
        }
        if (qt.isNull()) return nullptr;
        qt = qt.getNonReferenceType();
        if (const QualType pt = extract_pointee_type(qt); !pt.isNull()) {
            qt = pt;
        }
        return qt->getAsCXXRecordDecl();
    }

    static const Expr* unwrap_rvalue_ref_expr(const Expr* e) {
        for (unsigned depth = 0; depth < 16 && e; ++depth) {
            e = e->IgnoreParens();
            if (const auto* exp = dyn_cast<ExprWithCleanups>(e)) {
                e = exp->getSubExpr();
                continue;
            }
            if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mat->getSubExpr();
                continue;
            }
            if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(e)) {
                e = bind->getSubExpr();
                continue;
            }
            if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
                if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl())) {
                    if (const Expr* binding = bd->getBinding()) {
                        e = binding;
                        continue;
                    }
                }
            }
            if (const auto* cast = dyn_cast<CastExpr>(e)) {
                const CastKind ck = cast->getCastKind();
                if (ck == CK_NoOp || ck == CK_LValueToRValue || ck == CK_DerivedToBase ||
                    ck == CK_UncheckedDerivedToBase || ck == CK_BaseToDerived ||
                    (cast->isGLValue() && ck == CK_LValueBitCast)) {
                    e = cast->getSubExpr();
                    continue;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e);
                bo && bo->getOpcode() == BO_Comma && bo->isGLValue()) {
                e = bo->getRHS();
                continue;
            }
            if (const auto* call = dyn_cast<CallExpr>(e)) {
                if (const FunctionDecl* fn = call->getDirectCallee();
                    fn && fn->isInStdNamespace() && fn->getIdentifier() &&
                    call->getNumArgs() == 1) {
                    const llvm::StringRef name = fn->getName();
                    if (name == "move" || name == "forward") {
                        e = call->getArg(0);
                        continue;
                    }
                }
            }
            break;
        }
        return e;
    }

    static const LambdaExpr* unwrap_lambda_expr(const Expr* e) {
        while (e) {
            e = strip_trivial_wrappers(e);
            if (!e) return nullptr;
            if (const auto* lam = dyn_cast<LambdaExpr>(e)) return lam;
            if (const auto* cast = dyn_cast<CastExpr>(e)) {
                const CastKind ck = cast->getCastKind();
                if (ck == CK_NoOp || ck == CK_LValueToRValue ||
                    ck == CK_FunctionToPointerDecay || ck == CK_UserDefinedConversion) {
                    e = cast->getSubExpr();
                    continue;
                }
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(e);
                ctor && ctor->getNumArgs() == 1) {
                if (const auto* lam = unwrap_lambda_expr(ctor->getArg(0))) return lam;
            }
            break;
        }
        return nullptr;
    }

    static bool is_shared_ptr_aliasing_ctor(ASTContext& ctx, const CXXConstructExpr* ctor) {
        if (!ctor || !is_shared_ptr_type(ctor->getType()) || ctor->getNumArgs() != 2 ||
            !is_shared_ptr_type(ctor->getArg(0)->getType())) {
            return false;
        }
        const CXXConstructorDecl* cd = ctor->getConstructor();
        const bool param1_is_ptr =
            cd && cd->getNumParams() >= 2 && cd->getParamDecl(1)->getType()->isPointerType();
        return param1_is_ptr || ctor->getArg(1)->getType()->isPointerType() ||
               is_null_pointer_literal(ctx, ctor->getArg(1));
    }

    static void invalidate_overlapping_union_members(FlowState& state, const PointerKey& key) {
        for (size_t j = 0; j < key.fields.size(); ++j) {
            const FieldDecl* fd = key.fields[j];
            if (!fd) continue;
            const RecordDecl* parent = fd->getParent();
            if (!parent || !parent->isUnion()) continue;
            PointerKey union_prefix;
            union_prefix.root = key.root;
            for (size_t p = 0; p < j; ++p) {
                union_prefix.fields.push_back(key.fields[p]);
            }
            for (auto it = state.proven_nonnull.begin(); it != state.proven_nonnull.end();) {
                if (it->has_prefix(union_prefix) && it->fields.size() > j &&
                    it->fields[j] != fd) {
                    state.may_be_null.insert(*it);
                    it = state.proven_nonnull.erase(it);
                } else {
                    ++it;
                }
            }
            for (auto it = state.proven_null.begin(); it != state.proven_null.end();) {
                if (it->has_prefix(union_prefix) && it->fields.size() > j &&
                    it->fields[j] != fd) {
                    it = state.proven_null.erase(it);
                } else {
                    ++it;
                }
            }
        }
    }

    static bool is_branch_terminator_stmt(const Stmt* s) {
        if (!s) return false;
        if (isa<IfStmt>(s) || isa<WhileStmt>(s) || isa<ForStmt>(s) || isa<DoStmt>(s) ||
            isa<ConditionalOperator>(s) || isa<BinaryConditionalOperator>(s)) {
            return true;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(s)) {
            return bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr;
        }
        return false;
    }

    static bool is_trackable_var_decl(const VarDecl* vd) {
        return vd && (vd->isLocalVarDeclOrParm() || vd->hasGlobalStorage());
    }

    static bool extract_pointer_key_raw(const Expr* expr, const FlowState& state, PointerKey& out) {
        expr = strip_non_d2b_lvalue_wrappers(expr);
        if (!expr) return false;
        if (const auto* ce = dyn_cast<CastExpr>(expr);
            ce && (ce->getCastKind() == CK_DerivedToBase ||
                   ce->getCastKind() == CK_UncheckedDerivedToBase)) {
            llvm::SmallVector<const CXXRecordDecl*, 4> d2b_path;
            const Expr* inner = peel_d2b_path(expr, d2b_path);
            if (!inner) return false;
            PointerKey base_key;
            if (isa<CXXThisExpr>(inner)) {
                base_key.root = nullptr;
            } else if (!extract_pointer_key_raw(inner, state, base_key)) {
                return false;
            }
            if (!d2b_path.empty()) {
                const unsigned pending_idx = static_cast<unsigned>(base_key.fields.size());
                llvm::SmallVector<const CXXRecordDecl*, 4> combined;
                llvm::SmallVector<std::pair<unsigned, const CXXRecordDecl*>, 2> kept;
                for (const auto& step : base_key.base_steps) {
                    if (step.first == pending_idx) {
                        combined.push_back(step.second);
                    } else if (step.first < pending_idx) {
                        kept.push_back(step);
                    }
                }
                combined.append(d2b_path.begin(), d2b_path.end());
                const CXXRecordDecl* outer_rec = enclosing_record_of_key(base_key, inner);
                if (outer_rec && path_reaches_ambiguous_base(outer_rec, combined.back())) {
                    for (const CXXRecordDecl* brd : combined) {
                        kept.push_back({pending_idx, brd});
                    }
                }
                base_key.base_steps = std::move(kept);
            }
            out = std::move(base_key);
            return true;
        }
        if (const auto* mc = dyn_cast<CXXMemberCallExpr>(expr)) {
            const CXXMethodDecl* md = mc->getMethodDecl();
            const Expr* obj = mc->getImplicitObjectArgument();
            if (obj) obj = obj->IgnoreParenImpCasts();
            if (md && md->getIdentifier() && obj) {
                const llvm::StringRef mname = md->getName();
                if ((mname == "get" && (is_smart_ptr_type(obj->getType()) ||
                                        is_non_null_wrapper_type(obj->getType()))) ||
                    (mname == "try_get" && is_nullable_ptr_type(obj->getType()))) {
                    return extract_pointer_key_raw(obj, state, out);
                }
            }
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getNumArgs() == 1 &&
            (op->getOperator() == OO_Arrow || op->getOperator() == OO_Star)) {
            const Expr* recv = op->getArg(0)->IgnoreParenImpCasts();
            if (recv &&
                (is_smart_ptr_type(recv->getType()) || is_non_null_wrapper_type(recv->getType()))) {
                if (op->getOperator() == OO_Arrow) {
                    return extract_pointer_key_raw(recv, state, out);
                }
                if (op->getType()->isRecordType()) {
                    return extract_pointer_key_raw(recv, state, out);
                }
                if (is_trackable_ptr_type(op->getType())) {
                    PointerKey sub_key;
                    if (!extract_pointer_key_raw(recv, state, sub_key)) return false;
                    if (sub_key.fields.size() >= 4) return false;
                    sub_key.fields.push_back(nullptr);
                    out = std::move(sub_key);
                    return true;
                }
            }
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(expr)) {
            const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
            if (!is_trackable_var_decl(vd)) return false;
            auto it = state.ref_aliases.find(vd);
            if (it != state.ref_aliases.end()) {
                out = it->second;
                return true;
            }
            out.root = vd;
            out.fields.clear();
            out.base_steps.clear();
            return true;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(expr); uo && uo->getOpcode() == UO_Deref) {
            if (!is_trackable_ptr_type(uo->getType()) && !uo->getType()->isRecordType()) return false;
            const Expr* sub = uo->getSubExpr();
            if (!sub || !sub->getType()->isPointerType()) return false;
            PointerKey sub_key;
            if (!extract_pointer_key_raw(sub, state, sub_key)) return false;
            if (sub_key.fields.size() >= 4) return false;
            sub_key.fields.push_back(nullptr);
            out = std::move(sub_key);
            return true;
        }
        if (const auto* me = dyn_cast<MemberExpr>(expr)) {
            if (const auto* svd = dyn_cast<VarDecl>(me->getMemberDecl());
                svd && svd->hasGlobalStorage()) {
                out.root = svd;
                out.fields.clear();
                return true;
            }
            const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
            if (!fd) return false;
            llvm::SmallVector<const CXXRecordDecl*, 4> d2b_path;
            const Expr* base = peel_d2b_path(me->getBase(), d2b_path);
            if (!base) return false;
            if (isa<CXXThisExpr>(base)) {
                QualType base_qt = base->getType();
                if (base_qt->isPointerType()) base_qt = base_qt->getPointeeType();
                const CXXRecordDecl* outer_rec = base_qt->getAsCXXRecordDecl();
                out.root = nullptr;
                out.fields.clear();
                out.base_steps.clear();
                out.fields.push_back(fd);
                if (!d2b_path.empty() && outer_rec &&
                    has_ambiguous_base(outer_rec, d2b_path.back())) {
                    for (const CXXRecordDecl* brd : d2b_path) {
                        out.base_steps.push_back({0, brd});
                    }
                }
                return true;
            }
            PointerKey base_key;
            if (!extract_pointer_key_raw(base, state, base_key)) return false;
            if (base_key.fields.size() >= 4) return false;
            const unsigned field_idx = static_cast<unsigned>(base_key.fields.size());
            llvm::SmallVector<const CXXRecordDecl*, 4> combined;
            llvm::SmallVector<std::pair<unsigned, const CXXRecordDecl*>, 2> kept;
            for (const auto& step : base_key.base_steps) {
                if (step.first == field_idx) {
                    combined.push_back(step.second);
                } else if (step.first < field_idx) {
                    kept.push_back(step);
                }
            }
            combined.append(d2b_path.begin(), d2b_path.end());
            const CXXRecordDecl* outer_rec = enclosing_record_of_key(base_key, base);
            base_key.fields.push_back(fd);
            if (!combined.empty() && outer_rec &&
                has_ambiguous_base(outer_rec, combined.back())) {
                for (const CXXRecordDecl* brd : combined) {
                    kept.push_back({field_idx, brd});
                }
            }
            base_key.base_steps = std::move(kept);
            out = std::move(base_key);
            return true;
        }
        return false;
    }

    static bool is_decl_annotated_nonnull(const Decl* d, QualType qt) {
        if (!d) return false;
        if (decl_has_annot_any_redecl(d, "safecpp.nullable") || type_has_nullable_qualifier(qt))
            return false;
        return decl_has_annot_any_redecl(d, "safecpp.nonnull") ||
               decl_has_annot_any_redecl(d, "safecpp.nul_terminated") ||
               type_has_nonnull_qualifier(qt);
    }

    static bool is_decl_annotated_nullable(const Decl* d, QualType qt) {
        if (!d) return false;
        return decl_has_annot_any_redecl(d, "safecpp.nullable") || type_has_nullable_qualifier(qt);
    }

    static bool is_function_param_nonnull(const FunctionDecl* fn, unsigned param_idx) {
        if (!fn || param_idx >= fn->getNumParams()) return false;
        const ParmVarDecl* param = fn->getParamDecl(param_idx);
        if (is_decl_annotated_nonnull(param, param->getType())) return true;
        for (const auto* redecl : fn->redecls()) {
            for (const auto* attr : redecl->specific_attrs<NonNullAttr>()) {
                if (attr->args_size() == 0) {
                    if (param->getType()->isPointerType()) return true;
                } else if (attr->isNonNull(param_idx)) {
                    return true;
                }
            }
        }
        return false;
    }

    static bool overrides_permit_nonnull_param(const FunctionDecl* fn, unsigned param_idx) {
        const auto* md = dyn_cast_or_null<CXXMethodDecl>(fn);
        if (!md) return true;
        llvm::SmallPtrSet<const CXXMethodDecl*, 8> visited;
        llvm::SmallVector<const CXXMethodDecl*, 8> stack;
        for (const CXXMethodDecl* over : md->overridden_methods()) {
            if (over) stack.push_back(over);
        }
        while (!stack.empty()) {
            const CXXMethodDecl* cur = stack.pop_back_val();
            if (!cur || !visited.insert(cur->getCanonicalDecl()).second) continue;
            if (!is_function_param_nonnull(cur, param_idx)) return false;
            for (const CXXMethodDecl* next : cur->overridden_methods()) {
                if (next) stack.push_back(next);
            }
        }
        return true;
    }

    // Standard C library functions where passing a null pointer is UB.
    static bool is_c_nonnull_arg(ASTContext& ctx,
                                 const CallExpr* call,
                                 const FunctionDecl* fn,
                                 unsigned arg_idx) {
        if (!fn || !fn->getIdentifier()) return false;
        // Skip user-defined non-C member methods with coinciding names.
        if (isa<CXXMethodDecl>(fn)) return false;

        // Require the canonical declaration to be a real C / std:: library API (not a user
        // namespace function, non-extern-"C" global overload, or user-defined replacement).
        const FunctionDecl* canon = fn->getCanonicalDecl();
        const DeclContext* dc = canon->getDeclContext()->getRedeclContext();
        const bool in_std = canon->isInStdNamespace();
        if (!in_std && !dc->isTranslationUnit()) return false;
        const auto& sm = ctx.getSourceManager();
        const bool canon_in_sys = sm.isInSystemHeader(sm.getExpansionLoc(canon->getLocation()));
        const bool is_builtin = fn->getBuiltinID() != 0;
        const bool is_extern_c = canon->isExternC();
        if (!is_builtin && !in_std && !is_extern_c && !canon_in_sys) return false;
        if (const FunctionDecl* def = fn->getDefinition();
            def && !sm.isInSystemHeader(sm.getExpansionLoc(def->getLocation()))) {
            return false;
        }

        if (arg_idx >= fn->getNumParams() || !fn->getParamDecl(arg_idx)->getType()->isPointerType())
            return false;
        auto has_exact_params = [&](unsigned n, bool variadic = false) {
            return fn->getNumParams() == n && fn->isVariadic() == variadic;
        };

        const llvm::StringRef name = fn->getName();

        // Explicit allowances for C/C++ APIs where null is well-defined.
        if (name == "free" || name == "realloc") return false;

        if (name == "strlen" || name == "puts" || name == "strdup" || name == "atoi" ||
            name == "atol" || name == "atoll" || name == "atof" || name == "fclose" ||
            name == "getenv" || name == "__builtin_strlen") {
            return has_exact_params(1) && arg_idx == 0;
        }
        if (name == "strnlen" || name == "strndup" || name == "vprintf") {
            return has_exact_params(2) && arg_idx == 0;
        }
        if (name == "printf") {
            return has_exact_params(1, /*variadic=*/true) && arg_idx == 0;
        }
        if (name == "strtol" || name == "strtoul" || name == "strtoll" || name == "strtoull") {
            // arg 0 (nptr) must be non-null; arg 1 (endptr) may be null.
            return has_exact_params(3) && arg_idx == 0;
        }
        if (name == "strtod" || name == "strtof" || name == "strtold") {
            return has_exact_params(2) && arg_idx == 0;
        }
        if (name == "strchr" || name == "strrchr") {
            return has_exact_params(2) && arg_idx == 0;
        }
        if (name == "memchr" || name == "memset" || name == "__builtin_memset") {
            return has_exact_params(3) && arg_idx == 0;
        }
        if (name == "strcmp" || name == "strcasecmp" || name == "strstr" || name == "strpbrk" ||
            name == "strcpy" || name == "strcat" || name == "stpcpy" || name == "fputs") {
            return has_exact_params(2) && (arg_idx == 0 || arg_idx == 1);
        }
        if (name == "strncmp" || name == "strncasecmp" || name == "strncpy" || name == "strncat" ||
            name == "strlcpy" || name == "strlcat" || name == "memcpy" || name == "memmove" ||
            name == "memcmp" || name == "__builtin_memcpy" || name == "__builtin_memmove" ||
            name == "__builtin_memcmp") {
            return has_exact_params(3) && (arg_idx == 0 || arg_idx == 1);
        }
        if (name == "fprintf" || name == "sprintf") {
            return has_exact_params(2, /*variadic=*/true) && (arg_idx == 0 || arg_idx == 1);
        }
        if (name == "vfprintf" || name == "vsprintf") {
            return has_exact_params(3) && (arg_idx == 0 || arg_idx == 1);
        }
        if (name == "snprintf" || name == "vsnprintf") {
            const bool sig_ok = (name == "snprintf") ? has_exact_params(3, /*variadic=*/true)
                                                     : has_exact_params(4);
            if (!sig_ok) return false;
            if (arg_idx == 2) return true;
            if (arg_idx == 0 && call && call->getNumArgs() >= 2) {
                // snprintf(nullptr, 0, fmt, ...) is standard-conforming for length queries.
                if (is_zero_int_constant(ctx, call->getArg(1))) return false;
                return true;
            }
            return false;
        }
        if (name == "fread" || name == "fwrite") {
            return has_exact_params(4) && (arg_idx == 0 || arg_idx == 3);
        }
        if (name == "fgets") {
            return has_exact_params(3) && (arg_idx == 0 || arg_idx == 2);
        }
        return false;
    }

    static bool is_std_placement_new(const CXXNewExpr* ne) {
        if (!ne || ne->getNumPlacementArgs() != 1) return false;
        const FunctionDecl* op = ne->getOperatorNew();
        return op && op->isReservedGlobalPlacementOperator();
    }

    static bool is_nothrow_new(const CXXNewExpr* ne) {
        if (!ne) return false;
        if (const FunctionDecl* op = ne->getOperatorNew()) {
            if (const auto* fpt = op->getType()->getAs<FunctionProtoType>()) {
                if (fpt->isNothrow()) return true;
            }
        }
        for (const Expr* arg : ne->placement_arguments()) {
            if (!arg) continue;
            const QualType t = arg->getType().getNonReferenceType().getCanonicalType();
            if (const auto* rec = t->getAsCXXRecordDecl()) {
                if (rec->getIdentifier() && rec->getName() == "nothrow_t") return true;
            }
        }
        return false;
    }

    static NullStatus join_null_status(NullStatus a, NullStatus b) {
        if (a == b) return a;
        if (a == NullStatus::ProvenNull || b == NullStatus::ProvenNull ||
            a == NullStatus::MayBeNull || b == NullStatus::MayBeNull) {
            return NullStatus::MayBeNull;
        }
        return NullStatus::Unchecked;
    }

    static bool merge_state_into(FlowState& dst, const FlowState& incoming, bool first) {
        if (first) {
            dst = incoming;
            return true;
        }
        bool changed = false;

        // Intersect MUST-sets.
        for (auto it = dst.proven_nonnull.begin(); it != dst.proven_nonnull.end();) {
            if (incoming.proven_nonnull.count(*it) == 0) {
                it = dst.proven_nonnull.erase(it);
                changed = true;
            } else {
                ++it;
            }
        }
        for (auto it = dst.proven_null.begin(); it != dst.proven_null.end();) {
            if (incoming.proven_null.count(*it) == 0) {
                it = dst.proven_null.erase(it);
                changed = true;
            } else {
                ++it;
            }
        }
        for (auto it = dst.ref_aliases.begin(); it != dst.ref_aliases.end();) {
            auto inc = incoming.ref_aliases.find(it->first);
            if (inc == incoming.ref_aliases.end() || !(inc->second == it->second)) {
                it = dst.ref_aliases.erase(it);
                changed = true;
            } else {
                ++it;
            }
        }

        // Union MAY-sets.
        for (const auto& k : incoming.may_be_null) {
            if (dst.may_be_null.insert(k).second) changed = true;
        }
        for (const auto& kv : incoming.multi_ref_aliases) {
            auto& target = dst.multi_ref_aliases[kv.first];
            for (const auto& k : kv.second) {
                if (target.insert(k).second) changed = true;
            }
        }
        for (const VarDecl* rv : incoming.unknown_ref_vars) {
            if (dst.unknown_ref_vars.insert(rv).second) changed = true;
        }
        for (const auto& k : incoming.escaped_keys) {
            if (dst.escaped_keys.insert(k).second) changed = true;
        }
        for (const auto& k : incoming.escaped_obj_keys) {
            if (dst.escaped_obj_keys.insert(k).second) changed = true;
        }
        for (const auto& k : incoming.const_escaped_obj_keys) {
            if (dst.const_escaped_obj_keys.insert(k).second) changed = true;
        }
        for (const auto& k : incoming.unknown_obj_ptrs) {
            if (dst.unknown_obj_ptrs.insert(k).second) changed = true;
        }
        for (const auto& kv : incoming.obj_ptr_aliases) {
            auto& target = dst.obj_ptr_aliases[kv.first];
            for (const auto& k : kv.second) {
                if (target.insert(k).second) changed = true;
            }
        }
        for (const auto& kv : incoming.ptr_slot_aliases) {
            auto& target = dst.ptr_slot_aliases[kv.first];
            for (const auto& k : kv.second) {
                if (target.insert(k).second) changed = true;
            }
        }
        for (const VarDecl* pv : incoming.unknown_ptr_slots) {
            if (dst.unknown_ptr_slots.insert(pv).second) changed = true;
        }
        for (const auto& kv : incoming.lambda_ref_captures) {
            auto& target = dst.lambda_ref_captures[kv.first];
            for (const auto& k : kv.second) {
                if (target.insert(k).second) changed = true;
            }
        }
        for (const auto& kv : incoming.lambda_ptr_captures) {
            auto& target = dst.lambda_ptr_captures[kv.first];
            for (const auto& k : kv.second.mut_obj_targets) {
                if (target.mut_obj_targets.insert(k).second) changed = true;
            }
            for (const auto& k : kv.second.const_obj_targets) {
                if (target.const_obj_targets.insert(k).second) changed = true;
            }
            for (const auto& k : kv.second.ptr_slot_targets) {
                if (target.ptr_slot_targets.insert(k).second) changed = true;
            }
            if (kv.second.unknown_mut_obj && !target.unknown_mut_obj) {
                target.unknown_mut_obj = true;
                changed = true;
            }
            if (kv.second.unknown_const_obj && !target.unknown_const_obj) {
                target.unknown_const_obj = true;
                changed = true;
            }
            if (kv.second.unknown_ptr_slot && !target.unknown_ptr_slot) {
                target.unknown_ptr_slot = true;
                changed = true;
            }
        }
        for (const auto& kv : incoming.pre_expr_status) {
            auto it = dst.pre_expr_status.find(kv.first);
            if (it == dst.pre_expr_status.end()) {
                dst.pre_expr_status.emplace(kv.first, kv.second);
                changed = true;
            } else {
                const NullStatus joined = join_null_status(it->second, kv.second);
                if (joined != it->second) {
                    it->second = joined;
                    changed = true;
                }
            }
        }
        for (const auto& kv : incoming.pre_receiver_targets) {
            auto& target = dst.pre_receiver_targets[kv.first];
            const size_t old_dk = target.direct_keys.size();
            target.direct_keys.insert(kv.second.direct_keys.begin(), kv.second.direct_keys.end());
            if (target.direct_keys.size() != old_dk) changed = true;
            const size_t old_ot = target.obj_targets.size();
            target.obj_targets.insert(kv.second.obj_targets.begin(), kv.second.obj_targets.end());
            if (target.obj_targets.size() != old_ot) changed = true;
            const size_t old_rt = target.reset_targets.size();
            target.reset_targets.insert(kv.second.reset_targets.begin(),
                                        kv.second.reset_targets.end());
            if (target.reset_targets.size() != old_rt) changed = true;
            if (kv.second.has_unknown && !target.has_unknown) {
                target.has_unknown = true;
                changed = true;
            }
            if (kv.second.obj_has_unknown && !target.obj_has_unknown) {
                target.obj_has_unknown = true;
                changed = true;
            }
        }
        for (const auto& kv : incoming.pre_arg_targets) {
            auto& target = dst.pre_arg_targets[kv.first];
            const size_t old_ot = target.obj_targets.size();
            target.obj_targets.insert(kv.second.obj_targets.begin(), kv.second.obj_targets.end());
            if (target.obj_targets.size() != old_ot) changed = true;
            if (kv.second.obj_has_unknown && !target.obj_has_unknown) {
                target.obj_has_unknown = true;
                changed = true;
            }
            const size_t old_st = target.slot_targets.size();
            target.slot_targets.insert(kv.second.slot_targets.begin(),
                                       kv.second.slot_targets.end());
            if (target.slot_targets.size() != old_st) changed = true;
            if (kv.second.slot_has_unknown && !target.slot_has_unknown) {
                target.slot_has_unknown = true;
                changed = true;
            }
        }
        for (const auto& dk : incoming.dirty_nonnull_contracts) {
            if (dst.dirty_nonnull_contracts.insert(dk).second) changed = true;
        }
        for (const auto& kv : incoming.ref_nonnull_contracts) {
            auto& target = dst.ref_nonnull_contracts[kv.first];
            for (const auto& ck : kv.second) {
                if (target.insert(ck).second) changed = true;
            }
        }
        for (const auto& kv : incoming.ptr_slot_nonnull_contracts) {
            auto& target = dst.ptr_slot_nonnull_contracts[kv.first];
            for (const auto& ck : kv.second) {
                if (target.insert(ck).second) changed = true;
            }
        }
        for (const auto& kv : incoming.obj_nonnull_contracts) {
            auto& target = dst.obj_nonnull_contracts[kv.first];
            for (const auto& ck : kv.second) {
                if (target.insert(ck).second) changed = true;
            }
        }
        for (const auto& kv : incoming.temp_nonnull_contracts) {
            auto& target = dst.temp_nonnull_contracts[kv.first];
            for (const auto& ck : kv.second) {
                if (target.insert(ck).second) changed = true;
            }
        }
        return changed;
    }

    static void mark_pointer_aliases_unknown(FlowState& state,
                                             const PointerKey& prefix,
                                             bool strict) {
        auto matches = [&](const PointerKey& k) {
            return k.has_prefix(prefix) && (!strict || k.fields.size() > prefix.fields.size());
        };
        for (auto it = state.obj_ptr_aliases.begin(); it != state.obj_ptr_aliases.end();) {
            if (matches(it->first)) {
                state.unknown_obj_ptrs.insert(it->first);
                it = state.obj_ptr_aliases.erase(it);
            } else {
                ++it;
            }
        }
        if (!strict && prefix.root && prefix.fields.empty()) {
            const bool erased = state.ptr_slot_aliases.erase(prefix.root) > 0;
            const QualType rt = prefix.root->getType().getNonReferenceType();
            if (erased ||
                (!rt.isNull() && rt->isPointerType() && rt->getPointeeType()->isPointerType())) {
                state.unknown_ptr_slots.insert(prefix.root);
            }
        }
    }

    static void invalidate_key_and_descendants(FlowState& state,
                                               const PointerKey& prefix,
                                               bool mark_may_be_null) {
        for (auto it = state.proven_nonnull.begin(); it != state.proven_nonnull.end();) {
            if (it->has_prefix(prefix)) {
                if (mark_may_be_null) state.may_be_null.insert(*it);
                it = state.proven_nonnull.erase(it);
            } else {
                ++it;
            }
        }
        for (auto it = state.proven_null.begin(); it != state.proven_null.end();) {
            if (it->has_prefix(prefix))
                it = state.proven_null.erase(it);
            else
                ++it;
        }
        if (mark_may_be_null) {
            state.may_be_null.insert(prefix);
            mark_pointer_aliases_unknown(state, prefix, /*strict=*/false);
        }
    }

    static void invalidate_strict_descendants(FlowState& state,
                                              const PointerKey& prefix,
                                              bool mark_may_be_null) {
        for (auto it = state.proven_nonnull.begin(); it != state.proven_nonnull.end();) {
            if (it->has_prefix(prefix) && it->fields.size() > prefix.fields.size()) {
                if (mark_may_be_null) state.may_be_null.insert(*it);
                it = state.proven_nonnull.erase(it);
            } else {
                ++it;
            }
        }
        for (auto it = state.proven_null.begin(); it != state.proven_null.end();) {
            if (it->has_prefix(prefix) && it->fields.size() > prefix.fields.size())
                it = state.proven_null.erase(it);
            else
                ++it;
        }
        if (mark_may_be_null) mark_pointer_aliases_unknown(state, prefix, /*strict=*/true);
    }

    static bool is_nonconst_indirection_type(QualType qt) {
        qt = qt.getCanonicalType().getUnqualifiedType();
        if (qt->isPointerType()) {
            return !qt->getPointeeType().isConstQualified();
        }
        if (is_smart_ptr_type(qt)) {
            if (const auto* rec = qt->getAsCXXRecordDecl()) {
                if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rec)) {
                    const auto& targs = cts->getTemplateArgs();
                    if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                        QualType elem = targs[0].getAsType();
                        while (elem->isArrayType())
                            elem = elem->getAsArrayTypeUnsafe()->getElementType();
                        return !elem.isConstQualified();
                    }
                }
            }
            return true;
        }
        if (is_non_null_wrapper_type(qt) || is_nullable_ptr_type(qt)) {
            if (const auto* rec = qt->getAsCXXRecordDecl()) {
                if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rec)) {
                    const auto& targs = cts->getTemplateArgs();
                    if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                        QualType elem = targs[0].getAsType();
                        if (elem->isPointerType()) elem = elem->getPointeeType();
                        while (elem->isArrayType())
                            elem = elem->getAsArrayTypeUnsafe()->getElementType();
                        return !elem.isConstQualified();
                    }
                }
            }
            return true;
        }
        return false;
    }

    static bool is_nonconst_indirection_var(const VarDecl* vd) {
        if (!vd) return false;
        QualType qt = vd->getType();
        if (qt->isLValueReferenceType() || qt->isRValueReferenceType()) {
            const QualType non_ref = qt.getNonReferenceType();
            if (!non_ref.isConstQualified()) return true;
            return is_nonconst_indirection_type(non_ref);
        }
        return is_nonconst_indirection_type(qt);
    }

    static bool is_nonconst_indirection_field(const FieldDecl* fd) {
        if (!fd) return false;
        QualType qt = fd->getType();
        if (qt->isLValueReferenceType() || qt->isRValueReferenceType()) {
            const QualType non_ref = qt.getNonReferenceType();
            if (!non_ref.isConstQualified()) return true;
            return is_nonconst_indirection_type(non_ref);
        }
        return is_nonconst_indirection_type(qt);
    }

    static bool has_deref_step(const PointerKey& key) {
        for (const FieldDecl* fd : key.fields) {
            if (!fd) return true;
        }
        return false;
    }

    static void invalidate_all_deref_keys(FlowState& state, const PointerKey* skip_key) {
        for (auto it = state.proven_nonnull.begin(); it != state.proven_nonnull.end();) {
            if (has_deref_step(*it) && (!skip_key || !(*it == *skip_key))) {
                state.may_be_null.insert(*it);
                it = state.proven_nonnull.erase(it);
            } else {
                ++it;
            }
        }
        for (auto it = state.proven_null.begin(); it != state.proven_null.end();) {
            if (has_deref_step(*it) && (!skip_key || !(*it == *skip_key))) {
                it = state.proven_null.erase(it);
            } else {
                ++it;
            }
        }
    }

    static bool has_mutable_field_after(const PointerKey& key, size_t start_idx) {
        for (size_t i = start_idx; i < key.fields.size(); ++i) {
            const FieldDecl* fd = key.fields[i];
            if (!fd) {
                if (i + 1 < key.fields.size()) return true;
                continue;
            }
            if (fd->isMutable()) return true;
            // A const receiver/ref/ptr protects the indirection field itself, not the pointee of
            // an intermediate non-const pointer/reference/smart-pointer/wrapper field.
            if (i + 1 < key.fields.size() && is_nonconst_indirection_field(fd)) return true;
        }
        return false;
    }

    static bool append_fields(const PointerKey& prefix,
                              const llvm::SmallVectorImpl<const FieldDecl*>& suffix,
                              PointerKey& out) {
        if (prefix.fields.size() + suffix.size() > 4) return false;
        out = prefix;
        out.fields.append(suffix.begin(), suffix.end());
        return true;
    }

    std::set<PointerKey> expand_obj_aliases(const FlowState& state,
                                            const PointerKey& key,
                                            bool allow_escaped_fallback,
                                            bool include_escaped_suffix) const {
        std::set<PointerKey> canonical_targets;
        canonical_targets.insert(key);
        bool matched_known_alias = false;
        bool matched_unknown_ptr = false;
        for (const PointerKey& unk : state.unknown_obj_ptrs) {
            if (key.has_prefix(unk)) {
                matched_unknown_ptr = true;
                break;
            }
        }
        for (const auto& kv : state.obj_ptr_aliases) {
            if (!key.has_prefix(kv.first)) continue;
            matched_known_alias = true;
            llvm::SmallVector<const FieldDecl*, 4> suffix(
                key.fields.begin() + kv.first.fields.size(), key.fields.end());
            for (const PointerKey& tgt : kv.second) {
                PointerKey mapped;
                if (append_fields(tgt, suffix, mapped)) canonical_targets.insert(mapped);
            }
        }
        size_t esc_suffix_start = 0;
        bool has_ref_member = false;
        for (size_t i = 0; i < key.fields.size(); ++i) {
            if (key.fields[i] && key.fields[i]->getType()->isReferenceType()) {
                has_ref_member = true;
                esc_suffix_start = i + 1;
            }
        }
        if ((allow_escaped_fallback && !matched_known_alias) || matched_unknown_ptr ||
            has_ref_member) {
            llvm::SmallVector<const FieldDecl*, 4> esc_suffix(
                key.fields.begin() + esc_suffix_start, key.fields.end());
            for (const PointerKey& esc : state.escaped_obj_keys) {
                if (include_escaped_suffix) {
                    PointerKey mapped;
                    if (append_fields(esc, esc_suffix, mapped)) canonical_targets.insert(mapped);
                } else {
                    canonical_targets.insert(esc);
                }
            }
            std::set<const VarDecl*> global_obj_roots;
            auto collect_global_obj = [&](const PointerKey& k) {
                if (!k.root || !k.root->hasGlobalStorage() || is_std_stream_global(k.root)) return;
                if (!k.root->getType()->isRecordType() && !is_nonconst_indirection_var(k.root))
                    return;
                if (k.root->getType().isConstQualified() && !is_nonconst_indirection_var(k.root) &&
                    !has_mutable_field_after(k, 0))
                    return;
                global_obj_roots.insert(k.root);
            };
            for (const PointerKey& k : state.proven_nonnull) collect_global_obj(k);
            for (const PointerKey& k : state.proven_null) collect_global_obj(k);
            for (const VarDecl* gr : global_obj_roots) {
                PointerKey gk;
                gk.root = gr;
                if (include_escaped_suffix) {
                    PointerKey mapped;
                    if (append_fields(gk, esc_suffix, mapped)) canonical_targets.insert(mapped);
                } else {
                    canonical_targets.insert(gk);
                }
            }
        }
        std::set<PointerKey> expanded = canonical_targets;
        // If any canonical target is an escaped or mutable-global record object, unknown record
        // pointers/references of compatible type may alias it.
        if (!state.unknown_obj_ptrs.empty()) {
            auto rec_type_of_key = [&](const PointerKey& k) -> const CXXRecordDecl* {
                if (!k.root && k.fields.empty()) return current_this_rec;
                if (!k.fields.empty() && !k.fields.back()) return nullptr;
                QualType t = !k.fields.empty() ? k.fields.back()->getType()
                                               : (k.root ? k.root->getType() : QualType{});
                if (t.isNull()) return nullptr;
                t = t.getNonReferenceType();
                if (t.isNull()) return nullptr;
                const QualType pt = extract_pointee_type(t);
                if (!pt.isNull()) t = pt;
                return t->getAsCXXRecordDecl();
            };
            auto recs_compat = [](const CXXRecordDecl* a, const CXXRecordDecl* b) {
                if (!a || !b) return false;
                a = a->getCanonicalDecl();
                b = b->getCanonicalDecl();
                if (a == b) return true;
                if (!a->hasDefinition() || !b->hasDefinition()) return false;
                return a->isDerivedFrom(b) || b->isDerivedFrom(a);
            };
            for (const PointerKey& tgt : canonical_targets) {
                PointerKey base_tgt;
                base_tgt.root = tgt.root;
                const bool is_esc_or_global =
                    state.escaped_obj_keys.count(base_tgt) != 0 ||
                    state.const_escaped_obj_keys.count(base_tgt) != 0 ||
                    (tgt.root && tgt.root->hasGlobalStorage() &&
                     (!tgt.root->getType().isConstQualified() ||
                      is_nonconst_indirection_var(tgt.root)) &&
                     !is_std_stream_global(tgt.root));
                if (!is_esc_or_global) continue;
                const CXXRecordDecl* trec = rec_type_of_key(base_tgt);
                if (!trec) continue;
                for (const PointerKey& unk : state.unknown_obj_ptrs) {
                    const CXXRecordDecl* urec = rec_type_of_key(unk);
                    if (!urec || !recs_compat(urec, trec)) continue;
                    PointerKey mapped;
                    if (append_fields(unk, tgt.fields, mapped)) expanded.insert(mapped);
                }
            }
        }
        for (const PointerKey& tgt : canonical_targets) {
            for (const auto& kv : state.obj_ptr_aliases) {
                for (const PointerKey& atgt : kv.second) {
                    if (!tgt.has_prefix(atgt)) continue;
                    llvm::SmallVector<const FieldDecl*, 4> suffix(
                        tgt.fields.begin() + atgt.fields.size(), tgt.fields.end());
                    PointerKey mapped;
                    if (append_fields(kv.first, suffix, mapped)) expanded.insert(mapped);
                }
            }
        }
        return expanded;
    }

    static void collect_ref_target_keys(const Expr* expr,
                                        const FlowState& state,
                                        std::set<PointerKey>& out,
                                        bool& has_unknown) {
        if (const Expr* d2b_expr = strip_non_d2b_lvalue_wrappers(expr)) {
            if (const auto* ce = dyn_cast<CastExpr>(d2b_expr);
                ce && (ce->getCastKind() == CK_DerivedToBase ||
                       ce->getCastKind() == CK_UncheckedDerivedToBase)) {
                PointerKey direct;
                if (extract_pointer_key_raw(d2b_expr, state, direct)) {
                    out.insert(direct);
                    return;
                }
            }
        }
        expr = unwrap_rvalue_ref_expr(expr);
        if (!expr) {
            has_unknown = true;
            return;
        }
        if (const auto* co = dyn_cast<ConditionalOperator>(expr)) {
            collect_ref_target_keys(co->getTrueExpr(), state, out, has_unknown);
            collect_ref_target_keys(co->getFalseExpr(), state, out, has_unknown);
            return;
        }
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(expr)) {
            collect_ref_target_keys(bco->getCommon(), state, out, has_unknown);
            collect_ref_target_keys(bco->getFalseExpr(), state, out, has_unknown);
            return;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(expr); uo && uo->getOpcode() == UO_Deref) {
            if (is_trackable_ptr_type(uo->getType())) {
                PointerKey pp_key;
                if (extract_pointer_key_raw(uo->getSubExpr(), state, pp_key) && pp_key.root &&
                    pp_key.fields.empty()) {
                    if (auto it = state.ptr_slot_aliases.find(pp_key.root);
                        it != state.ptr_slot_aliases.end() && !it->second.empty()) {
                        out.insert(it->second.begin(), it->second.end());
                        if (state.unknown_ptr_slots.count(pp_key.root) != 0) has_unknown = true;
                        return;
                    }
                }
                has_unknown = true;
                return;
            }
            PointerKey target;
            if (extract_pointer_key_raw(uo->getSubExpr(), state, target)) {
                out.insert(target);
                if (uo->getType()->isRecordType()) {
                    for (const PointerKey& unk : state.unknown_obj_ptrs) {
                        if (target.has_prefix(unk)) {
                            has_unknown = true;
                            break;
                        }
                    }
                    for (const auto& kv : state.obj_ptr_aliases) {
                        if (!target.has_prefix(kv.first)) continue;
                        llvm::SmallVector<const FieldDecl*, 4> suffix(
                            target.fields.begin() + kv.first.fields.size(), target.fields.end());
                        for (const PointerKey& atgt : kv.second) {
                            PointerKey mapped;
                            if (append_fields(atgt, suffix, mapped)) out.insert(mapped);
                        }
                    }
                }
                return;
            }
            has_unknown = true;
            return;
        }
        auto find_pre_arg = [&](const Expr* e) -> const FlowState::ArgAliasSnapshot* {
            if (!e) return nullptr;
            if (auto it = state.pre_arg_targets.find(e); it != state.pre_arg_targets.end()) {
                return &it->second;
            }
            const Expr* stripped = strip_trivial_wrappers(e);
            if (stripped && stripped != e) {
                if (auto it = state.pre_arg_targets.find(stripped);
                    it != state.pre_arg_targets.end()) {
                    return &it->second;
                }
            }
            return nullptr;
        };
        const Expr* sub_base = nullptr;
        const Expr* sub_idx = nullptr;
        if (extract_ptr_subscript(expr, sub_base, sub_idx)) {
            const bool idx_is_zero = is_literal_zero_index(sub_idx);
            if (is_trackable_ptr_type(expr->getType())) {
                if (const auto* snap = find_pre_arg(sub_base);
                    snap && (!snap->slot_targets.empty() || snap->slot_has_unknown)) {
                    out.insert(snap->slot_targets.begin(), snap->slot_targets.end());
                    if (!idx_is_zero || snap->slot_has_unknown) has_unknown = true;
                    return;
                }
                PointerKey pp_key;
                if (extract_pointer_key_raw(sub_base, state, pp_key) && pp_key.root &&
                    pp_key.fields.empty()) {
                    if (auto it = state.ptr_slot_aliases.find(pp_key.root);
                        it != state.ptr_slot_aliases.end() && !it->second.empty()) {
                        out.insert(it->second.begin(), it->second.end());
                        if (!idx_is_zero || state.unknown_ptr_slots.count(pp_key.root) != 0) {
                            has_unknown = true;
                        }
                        return;
                    }
                }
                has_unknown = true;
                return;
            }
            if (expr->getType()->isRecordType()) {
                if (const auto* snap = find_pre_arg(sub_base);
                    snap && (!snap->obj_targets.empty() || snap->obj_has_unknown)) {
                    out.insert(snap->obj_targets.begin(), snap->obj_targets.end());
                    if (!idx_is_zero || snap->obj_has_unknown) has_unknown = true;
                    return;
                }
            }
            PointerKey target;
            if (extract_pointer_key_raw(sub_base, state, target)) {
                out.insert(target);
                if (!idx_is_zero) has_unknown = true;
                if (expr->getType()->isRecordType()) {
                    for (const PointerKey& unk : state.unknown_obj_ptrs) {
                        if (target.has_prefix(unk)) {
                            has_unknown = true;
                            break;
                        }
                    }
                    for (const auto& kv : state.obj_ptr_aliases) {
                        if (!target.has_prefix(kv.first)) continue;
                        llvm::SmallVector<const FieldDecl*, 4> suffix(
                            target.fields.begin() + kv.first.fields.size(), target.fields.end());
                        for (const PointerKey& atgt : kv.second) {
                            PointerKey mapped;
                            if (append_fields(atgt, suffix, mapped)) out.insert(mapped);
                        }
                    }
                }
                return;
            }
            has_unknown = true;
            return;
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl()); is_trackable_var_decl(vd)) {
                if (auto it = state.multi_ref_aliases.find(vd);
                    it != state.multi_ref_aliases.end()) {
                    out.insert(it->second.begin(), it->second.end());
                    if (state.unknown_ref_vars.count(vd) != 0) has_unknown = true;
                    return;
                }
                if (state.unknown_ref_vars.count(vd) != 0) {
                    has_unknown = true;
                    return;
                }
            }
        }
        PointerKey direct;
        if (extract_pointer_key_raw(expr, state, direct)) {
            out.insert(direct);
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(expr);
            bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
            std::set<PointerKey> bases;
            bool base_unknown = false;
            if (bo->getOpcode() == BO_PtrMemD) {
                collect_ref_target_keys(bo->getLHS(), state, bases, base_unknown);
            } else {
                auto collect_ptrmem_ptr = [&](const auto& self, const Expr* pe) -> void {
                    pe = strip_trivial_wrappers(pe);
                    if (!pe) {
                        base_unknown = true;
                        return;
                    }
                    if (const auto* co = dyn_cast<ConditionalOperator>(pe)) {
                        self(self, co->getTrueExpr());
                        self(self, co->getFalseExpr());
                        return;
                    }
                    if (const auto* bco = dyn_cast<BinaryConditionalOperator>(pe)) {
                        self(self, bco->getCommon());
                        self(self, bco->getFalseExpr());
                        return;
                    }
                    if (const auto* uo = dyn_cast<UnaryOperator>(pe);
                        uo && uo->getOpcode() == UO_AddrOf) {
                        collect_ref_target_keys(uo->getSubExpr(), state, bases, base_unknown);
                        return;
                    }
                    if (const auto* snap = find_pre_arg(pe);
                        snap && (!snap->obj_targets.empty() || snap->obj_has_unknown)) {
                        bases.insert(snap->obj_targets.begin(), snap->obj_targets.end());
                        if (snap->obj_has_unknown) base_unknown = true;
                        return;
                    }
                    PointerKey target;
                    if (extract_pointer_key_raw(pe, state, target)) {
                        bases.insert(target);
                        for (const PointerKey& unk : state.unknown_obj_ptrs) {
                            if (target.has_prefix(unk)) {
                                base_unknown = true;
                                break;
                            }
                        }
                        for (const auto& kv : state.obj_ptr_aliases) {
                            if (!target.has_prefix(kv.first)) continue;
                            llvm::SmallVector<const FieldDecl*, 4> suffix(
                                target.fields.begin() + kv.first.fields.size(),
                                target.fields.end());
                            for (const PointerKey& atgt : kv.second) {
                                PointerKey mapped;
                                if (append_fields(atgt, suffix, mapped)) bases.insert(mapped);
                            }
                        }
                        return;
                    }
                    base_unknown = true;
                };
                collect_ptrmem_ptr(collect_ptrmem_ptr, bo->getLHS());
            }
            const FieldDecl* exact_fd = nullptr;
            const Expr* rhs_pm = strip_trivial_wrappers(bo->getRHS());
            while (rhs_pm) {
                if (const auto* imp = dyn_cast<ImplicitCastExpr>(rhs_pm);
                    imp && (imp->getCastKind() == CK_BaseToDerivedMemberPointer ||
                            imp->getCastKind() == CK_DerivedToBaseMemberPointer ||
                            imp->getCastKind() == CK_NoOp)) {
                    rhs_pm = strip_trivial_wrappers(imp->getSubExpr());
                    continue;
                }
                break;
            }
            if (const auto* uo = dyn_cast_or_null<UnaryOperator>(rhs_pm);
                uo && uo->getOpcode() == UO_AddrOf) {
                if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(
                        strip_trivial_wrappers(uo->getSubExpr()))) {
                    exact_fd = dyn_cast<FieldDecl>(dre->getDecl());
                }
            }
            if (base_unknown) has_unknown = true;
            if (exact_fd) {
                for (const auto& b : bases) {
                    PointerKey mk = b;
                    if (mk.fields.size() < 4) {
                        mk.fields.push_back(exact_fd);
                        out.insert(mk);
                    } else {
                        out.insert(b);
                        has_unknown = true;
                    }
                }
            } else {
                out.insert(bases.begin(), bases.end());
                has_unknown = true;
            }
            return;
        }
        if (const auto* me = dyn_cast<MemberExpr>(expr)) {
            if (const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl())) {
                std::set<PointerKey> bases;
                bool base_unknown = false;
                collect_ref_target_keys(me->getBase(), state, bases, base_unknown);
                if (base_unknown) has_unknown = true;
                const bool base_is_ptrmem = [&]() {
                    const Expr* b = strip_trivial_wrappers(me->getBase());
                    const auto* bo = dyn_cast_or_null<BinaryOperator>(b);
                    return bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI);
                }();
                const QualType base_expr_ty = me->getBase()
                                                  ? me->getBase()->getType().getNonReferenceType()
                                                        .getCanonicalType().getUnqualifiedType()
                                                  : QualType();
                for (const auto& b : bases) {
                    bool keep_outer = base_unknown && base_is_ptrmem;
                    if (!keep_outer && base_unknown && !base_expr_ty.isNull() &&
                        base_expr_ty->isRecordType()) {
                        QualType b_ty;
                        if (b.fields.empty() && b.root) {
                            b_ty = b.root->getType().getNonReferenceType();
                        } else if (!b.fields.empty() && b.fields.back()) {
                            b_ty = b.fields.back()->getType().getNonReferenceType();
                        }
                        if (!b_ty.isNull()) {
                            if (b_ty->isPointerType()) b_ty = b_ty->getPointeeType();
                            b_ty = b_ty.getCanonicalType().getUnqualifiedType();
                            if (b_ty != base_expr_ty) keep_outer = true;
                        }
                    }
                    if (keep_outer) {
                        out.insert(b);
                        has_unknown = true;
                    } else if (b.fields.size() < 4) {
                        PointerKey mk = b;
                        mk.fields.push_back(fd);
                        out.insert(mk);
                    } else {
                        has_unknown = true;
                    }
                }
                if (!bases.empty() || base_unknown) return;
            }
        }
        has_unknown = true;
    }

    static void collect_ptr_expr_branches(const Expr* e, llvm::SmallVectorImpl<const Expr*>& out) {
        while (e) {
            e = unwrap_rvalue_ref_expr(e);
            if (!e) return;
            if (const auto* cast = dyn_cast<CastExpr>(e)) {
                const CastKind ck = cast->getCastKind();
                if (ck == CK_BitCast || ck == CK_NoOp || ck == CK_DerivedToBase ||
                    ck == CK_UncheckedDerivedToBase || ck == CK_BaseToDerived) {
                    e = cast->getSubExpr();
                    continue;
                }
            }
            if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
                collect_ptr_expr_branches(co->getTrueExpr(), out);
                collect_ptr_expr_branches(co->getFalseExpr(), out);
                return;
            }
            if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
                collect_ptr_expr_branches(bco->getCommon(), out);
                collect_ptr_expr_branches(bco->getFalseExpr(), out);
                return;
            }
            out.push_back(e);
            return;
        }
    }

    // Extracts pointer/smart-pointer base and index from `p[i]`, `i[p]`, or `smart_ptr[i]`.
    static bool extract_ptr_subscript(const Expr* expr,
                                      const Expr*& base_out,
                                      const Expr*& idx_out) {
        expr = strip_trivial_wrappers(expr);
        if (!expr) return false;
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(expr)) {
            const Expr* base = ase->getBase();
            if (base && base->getType()->isPointerType()) {
                base_out = base;
                idx_out = ase->getIdx();
                return true;
            }
        }
        if (const auto* op = dyn_cast<CXXOperatorCallExpr>(expr);
            op && op->getOperator() == OO_Subscript && op->getNumArgs() == 2) {
            const Expr* base = op->getArg(0)->IgnoreParenImpCasts();
            if (base && is_smart_ptr_type(base->getType())) {
                base_out = base;
                idx_out = op->getArg(1);
                return true;
            }
        }
        return false;
    }

    static bool is_literal_zero_index(const Expr* idx) {
        if (!idx) return false;
        idx = idx->IgnoreParenImpCasts();
        const auto* il = dyn_cast<IntegerLiteral>(idx);
        return il && il->getValue().isZero();
    }

    static bool is_conditional_lvalue(const Expr* expr) {
        expr = unwrap_rvalue_ref_expr(expr);
        if (!expr) return false;
        if (isa<ConditionalOperator>(expr) || isa<BinaryConditionalOperator>(expr)) return true;
        if (const auto* me = dyn_cast<MemberExpr>(expr)) {
            return is_conditional_lvalue(me->getBase());
        }
        return false;
    }

    static bool is_ptrmem_lvalue(const Expr* expr) {
        expr = unwrap_rvalue_ref_expr(expr);
        while (expr) {
            if (const auto* bo = dyn_cast<BinaryOperator>(expr);
                bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
                return true;
            }
            if (const auto* me = dyn_cast<MemberExpr>(expr)) {
                expr = unwrap_rvalue_ref_expr(me->getBase());
                continue;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(expr); uo && uo->getOpcode() == UO_Deref) {
                expr = unwrap_rvalue_ref_expr(uo->getSubExpr());
                continue;
            }
            break;
        }
        return false;
    }

    static bool is_cond_or_subscript_lvalue(const Expr* expr) {
        expr = unwrap_rvalue_ref_expr(expr);
        if (!expr) return false;
        if (isa<ConditionalOperator>(expr) || isa<BinaryConditionalOperator>(expr)) return true;
        if (const auto* bo = dyn_cast<BinaryOperator>(expr);
            bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
            return true;
        }
        const Expr* sub_base = nullptr;
        const Expr* sub_idx = nullptr;
        if (extract_ptr_subscript(expr, sub_base, sub_idx)) return true;
        if (const auto* me = dyn_cast<MemberExpr>(expr)) {
            return is_cond_or_subscript_lvalue(me->getBase());
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(expr); uo && uo->getOpcode() == UO_Deref) {
            return is_cond_or_subscript_lvalue(uo->getSubExpr());
        }
        return false;
    }

    static bool has_ref_member_in_key(const PointerKey& key) {
        for (const FieldDecl* fd : key.fields) {
            if (fd && fd->getType()->isReferenceType()) return true;
        }
        return false;
    }

    static bool is_leaf_ref_member(const PointerKey& key) {
        return !key.fields.empty() && key.fields.back() &&
               key.fields.back()->getType()->isReferenceType();
    }

    void invalidate_ref_peers(FlowState& state,
                              const PointerKey& written,
                              const PointerKey* skip_key) const {
        const bool is_escaped = state.escaped_keys.count(written) != 0;
        const bool is_mut_global =
            written.root && written.root->hasGlobalStorage() &&
            !written.root->getType().isConstQualified() &&
            !(written.fields.empty() && is_std_stream_global(written.root));
        const bool is_ref_root = written.root && written.root->getType()->isReferenceType();
        const bool is_unknown_ref =
            written.root && written.fields.empty() &&
            state.unknown_ref_vars.count(written.root) != 0;
        if (is_escaped || is_mut_global || is_ref_root || is_unknown_ref) {
            invalidate_all_deref_keys(state, skip_key);
        }
        if (state.multi_ref_aliases.empty() && state.unknown_ref_vars.empty() && !is_escaped &&
            !is_mut_global) {
            return;
        }
        std::set<PointerKey> to_invalidate;
        std::set<PointerKey> seeds;
        seeds.insert(written);
        if (written.root && written.fields.empty()) {
            if (auto it = state.multi_ref_aliases.find(written.root);
                it != state.multi_ref_aliases.end()) {
                for (const auto& t : it->second) {
                    to_invalidate.insert(t);
                    seeds.insert(t);
                }
            }
            if (state.unknown_ref_vars.count(written.root) != 0) {
                for (const auto& esc : state.escaped_keys) {
                    to_invalidate.insert(esc);
                    seeds.insert(esc);
                }
                invalidate_mutable_globals(state);
            }
        }
        for (const auto& seed : seeds) {
            for (const auto& kv : state.multi_ref_aliases) {
                if (skip_key && skip_key->root == kv.first && skip_key->fields.empty()) continue;
                for (const auto& t : kv.second) {
                    if (t.has_prefix(seed) || seed.has_prefix(t)) {
                        to_invalidate.insert(PointerKey{kv.first, {}});
                        break;
                    }
                }
            }
            if (state.escaped_keys.count(seed) != 0) {
                for (const VarDecl* rv : state.unknown_ref_vars) {
                    if (skip_key && skip_key->root == rv && skip_key->fields.empty()) continue;
                    to_invalidate.insert(PointerKey{rv, {}});
                }
            }
            if (state.escaped_keys.count(seed) != 0 ||
                (seed.root && seed.root->hasGlobalStorage() &&
                 !seed.root->getType().isConstQualified() &&
                 !(seed.fields.empty() && is_std_stream_global(seed.root)))) {
                for (const auto& k : state.proven_nonnull) {
                    if (has_ref_member_in_key(k)) to_invalidate.insert(k);
                }
                for (const auto& k : state.proven_null) {
                    if (has_ref_member_in_key(k)) to_invalidate.insert(k);
                }
            }
        }
        for (const auto& k : to_invalidate) {
            if (skip_key && k == *skip_key) continue;
            if ((!state.obj_ptr_aliases.empty() || !state.unknown_obj_ptrs.empty()) &&
                !k.fields.empty()) {
                for (const auto& ek :
                     expand_obj_aliases(state, k, /*allow_escaped_fallback=*/false,
                                        /*include_escaped_suffix=*/true)) {
                    invalidate_overlapping_union_members(state, ek);
                    invalidate_key_and_descendants(state, ek, true);
                }
            } else {
                invalidate_overlapping_union_members(state, k);
                invalidate_key_and_descendants(state, k, true);
            }
        }
    }

    void invalidate_key_and_aliases(FlowState& state,
                                    const PointerKey& key,
                                    const PointerKey* skip_key,
                                    bool allow_escaped_fallback) const {
        if (has_ref_member_in_key(key)) allow_escaped_fallback = true;
        const bool may_alias_deref =
            allow_escaped_fallback || has_deref_step(key) || is_leaf_ref_member(key) ||
            state.escaped_keys.count(key) != 0 ||
            (key.root &&
             (key.root->hasGlobalStorage() || key.root->getType()->isReferenceType())) ||
            state.escaped_obj_keys.count(PointerKey{key.root, {}}) != 0;
        if (may_alias_deref) {
            invalidate_all_deref_keys(state, skip_key);
        }
        if (is_leaf_ref_member(key)) {
            const std::set<PointerKey> esc_keys = state.escaped_keys;
            for (const PointerKey& ek : esc_keys) {
                if (skip_key && ek == *skip_key) continue;
                invalidate_overlapping_union_members(state, ek);
                invalidate_key_and_descendants(state, ek, true);
            }
            invalidate_mutable_globals(state);
        }
        if (state.obj_ptr_aliases.empty() && state.unknown_obj_ptrs.empty() &&
            (!allow_escaped_fallback || state.escaped_obj_keys.empty())) {
            invalidate_overlapping_union_members(state, key);
            if (!skip_key || !(key == *skip_key)) {
                invalidate_key_and_descendants(state, key, true);
            }
            invalidate_ref_peers(state, key, skip_key);
            return;
        }
        const std::set<PointerKey> targets =
            expand_obj_aliases(state, key, allow_escaped_fallback, /*include_escaped_suffix=*/true);
        for (const PointerKey& k : targets) {
            invalidate_overlapping_union_members(state, k);
            if (skip_key && k == *skip_key) continue;
            invalidate_key_and_descendants(state, k, true);
        }
        for (const PointerKey& k : targets) {
            invalidate_ref_peers(state, k, skip_key);
        }
    }

    void invalidate_descendants_and_aliases(FlowState& state,
                                            const PointerKey& obj_key,
                                            bool allow_escaped_fallback,
                                            bool mutable_only) const {
        if (has_ref_member_in_key(obj_key)) allow_escaped_fallback = true;
        if (!mutable_only &&
            (allow_escaped_fallback || has_deref_step(obj_key) ||
             state.escaped_obj_keys.count(PointerKey{obj_key.root, {}}) != 0 ||
             (obj_key.root &&
              (obj_key.root->hasGlobalStorage() || obj_key.root->getType()->isReferenceType())))) {
            invalidate_all_deref_keys(state, nullptr);
        }
        auto apply = [&](const PointerKey& k) {
            if (mutable_only)
                invalidate_mutable_descendants(state, k);
            else
                invalidate_strict_descendants(state, k, true);
        };
        if (state.obj_ptr_aliases.empty() && state.unknown_obj_ptrs.empty() &&
            (!allow_escaped_fallback || state.escaped_obj_keys.empty())) {
            if (!mutable_only) invalidate_overlapping_union_members(state, obj_key);
            apply(obj_key);
            return;
        }
        const std::set<PointerKey> targets = expand_obj_aliases(
            state, obj_key, allow_escaped_fallback, /*include_escaped_suffix=*/false);
        for (const PointerKey& k : targets) {
            if (!mutable_only) invalidate_overlapping_union_members(state, k);
            apply(k);
        }
        // Also invalidate aliases pointing to subobjects strictly inside any affected target
        // (e.g. `AliasSlot* a = &o.inner; o = Outer{};` or `o.touch_const()`).
        for (const PointerKey& tgt : targets) {
            for (const auto& kv : state.obj_ptr_aliases) {
                for (const PointerKey& atgt : kv.second) {
                    if (!atgt.has_prefix(tgt) || atgt.fields.size() <= tgt.fields.size()) continue;
                    if (!mutable_only) {
                        invalidate_strict_descendants(state, kv.first, true);
                    } else {
                        bool path_mutable = false;
                        for (size_t i = tgt.fields.size(); i < atgt.fields.size(); ++i) {
                            const FieldDecl* fd = atgt.fields[i];
                            if (fd && (fd->isMutable() || is_nonconst_indirection_field(fd))) {
                                path_mutable = true;
                                break;
                            }
                        }
                        if (path_mutable) {
                            invalidate_strict_descendants(state, kv.first, true);
                        } else {
                            invalidate_mutable_descendants(state, kv.first);
                        }
                    }
                }
            }
        }
    }

    void invalidate_mutable_globals(FlowState& state) const {
        std::vector<PointerKey> to_clear_nn;
        std::vector<PointerKey> to_clear_null;
        for (const PointerKey& k : state.proven_nonnull) {
            if (!k.root || !k.root->hasGlobalStorage() ||
                (k.fields.empty() && is_std_stream_global(k.root)))
                continue;
            const bool is_const = k.root->getType().isConstQualified();
            if (k.fields.empty()) {
                if (!is_const) to_clear_nn.push_back(k);
            } else if (!is_const || is_nonconst_indirection_var(k.root) ||
                       has_mutable_field_after(k, 0)) {
                to_clear_nn.push_back(k);
            }
        }
        for (const PointerKey& k : state.proven_null) {
            if (!k.root || !k.root->hasGlobalStorage() ||
                (k.fields.empty() && is_std_stream_global(k.root)))
                continue;
            const bool is_const = k.root->getType().isConstQualified();
            if (k.fields.empty()) {
                if (!is_const) to_clear_null.push_back(k);
            } else if (!is_const || is_nonconst_indirection_var(k.root) ||
                       has_mutable_field_after(k, 0)) {
                to_clear_null.push_back(k);
            }
        }
        for (const PointerKey& k : to_clear_nn) {
            state.proven_nonnull.erase(k);
            const bool nn_contract =
                k.fields.empty()
                    ? is_decl_annotated_nonnull(k.root, k.root->getType())
                    : (k.fields.back() &&
                       is_decl_annotated_nonnull(k.fields.back(), k.fields.back()->getType()));
            if (!nn_contract) state.may_be_null.insert(k);
        }
        for (const PointerKey& k : to_clear_null) {
            state.proven_null.erase(k);
            const bool nn_contract =
                k.fields.empty()
                    ? is_decl_annotated_nonnull(k.root, k.root->getType())
                    : (k.fields.back() &&
                       is_decl_annotated_nonnull(k.fields.back(), k.fields.back()->getType()));
            if (!nn_contract || state.may_be_null.count(k) != 0) state.may_be_null.insert(k);
        }
    }

    void invalidate_all_escaped(FlowState& state) const {
        const std::set<PointerKey> esc_keys = state.escaped_keys;
        for (const PointerKey& k : esc_keys) {
            invalidate_key_and_aliases(state, k, nullptr, /*allow_escaped_fallback=*/false);
        }
        const std::set<PointerKey> esc_objs = state.escaped_obj_keys;
        for (const PointerKey& k : esc_objs) {
            invalidate_descendants_and_aliases(state, k, /*allow_escaped_fallback=*/false,
                                               /*mutable_only=*/false);
        }
        const std::set<PointerKey> const_esc_objs = state.const_escaped_obj_keys;
        for (const PointerKey& k : const_esc_objs) {
            invalidate_descendants_and_aliases(state, k, /*allow_escaped_fallback=*/false,
                                               /*mutable_only=*/true);
        }
        invalidate_mutable_globals(state);
        invalidate_all_deref_keys(state, nullptr);
    }

    static bool is_known_pure_ctor(const CXXConstructorDecl* cd) {
        if (!cd) return false;
        if (cd->isTrivial()) return true;
        const CXXRecordDecl* rec = cd->getParent();
        if (!rec || !rec->getIdentifier()) return false;
        const llvm::StringRef rname = rec->getName();
        const auto* ns = dyn_cast_or_null<NamespaceDecl>(rec->getDeclContext());
        return ns && ns->getName() == "safecpp" &&
               (rname == "non_null" || rname == "nullable_ptr" || rname == "c_string_view" ||
                rname == "bounded_cstring_writer");
    }

    static bool is_known_pure_non_mutating_call(const CallExpr* call, const FunctionDecl* callee) {
        if (call && call->getBuiltinCallee() != 0) {
            const unsigned bid = call->getBuiltinCallee();
            if (bid == Builtin::BI__builtin_expect || bid == Builtin::BI__builtin_addressof ||
                bid == Builtin::BI__builtin_assume_aligned ||
                bid == Builtin::BI__builtin_constant_p || bid == Builtin::BI__builtin_trap ||
                bid == Builtin::BI__builtin_unreachable || bid == Builtin::BI__builtin_strlen ||
                bid == Builtin::BI__builtin_memcmp) {
                return true;
            }
        }
        if (!callee) return false;
        if (callee->isInStdNamespace()) {
            if (callee->getIdentifier()) {
                const llvm::StringRef name = callee->getName();
                if (name == "move" || name == "forward") return true;
            }
            if (const auto* op = dyn_cast_or_null<CXXOperatorCallExpr>(call);
                op &&
                (op->getOperator() == OO_EqualEqual || op->getOperator() == OO_ExclaimEqual) &&
                op->getNumArgs() == 2) {
                const QualType t0 = op->getArg(0)->getType().getNonReferenceType();
                const QualType t1 = op->getArg(1)->getType().getNonReferenceType();
                if ((is_smart_ptr_type(t0) && t1->isNullPtrType()) ||
                    (is_smart_ptr_type(t1) && t0->isNullPtrType())) {
                    return true;
                }
            }
        }
        if (const auto* md = dyn_cast<CXXMethodDecl>(callee)) {
            const CXXRecordDecl* rec = md->getParent();
            if (!rec || !rec->getIdentifier()) return false;
            const llvm::StringRef rname = rec->getName();
            const auto* ns = dyn_cast_or_null<NamespaceDecl>(rec->getDeclContext());
            if (ns && ns->getName() == "safecpp") {
                const OverloadedOperatorKind oo = md->getOverloadedOperator();
                const llvm::StringRef mname =
                    md->getIdentifier() ? md->getName() : llvm::StringRef();
                if (rname == "non_null") {
                    if (oo == OO_Star || oo == OO_Arrow || oo == OO_EqualEqual ||
                        oo == OO_ExclaimEqual || oo == OO_Equal) {
                        return true;
                    }
                    return mname == "from_ref" || mname == "from_array" ||
                           mname == "assume_non_null" || mname == "get" || mname == "ref";
                }
                if (rname == "nullable_ptr") {
                    if (oo == OO_Equal) return true;
                    if (const auto* cd = dyn_cast<CXXConversionDecl>(md);
                        cd && cd->getConversionType()->isBooleanType()) {
                        return true;
                    }
                    return mname == "is_null" || mname == "has_value" || mname == "reset" ||
                           mname == "try_get" || mname == "value_or" || mname == "try_unwrap" ||
                           mname == "unwrap_or_trap";
                }
                if (rname == "c_string_view") {
                    return mname == "empty_view" || mname == "from_literal" ||
                           mname == "try_from_buffer" || mname == "try_from_buffer_exact" ||
                           mname == "try_from_array" || mname == "c_str" || mname == "size" ||
                           mname == "empty" || mname == "equals";
                }
                if (rname == "bounded_cstring_writer") {
                    return mname == "is_valid" || mname == "size" || mname == "capacity" ||
                           mname == "remaining" || mname == "clear" || mname == "try_push_char" ||
                           mname == "try_append_chars" || mname == "try_append_bytes" ||
                           mname == "try_append_cstr" || mname == "c_str" || mname == "view";
                }
                return false;
            }
            if (rec->isInStdNamespace()) {
                const OverloadedOperatorKind oo = md->getOverloadedOperator();
                if (rname == "unique_ptr" || rname == "shared_ptr" ||
                    rname == "__shared_ptr_access" || rname == "__shared_ptr") {
                    if (oo == OO_Star || oo == OO_Arrow || oo == OO_Subscript ||
                        oo == OO_EqualEqual || oo == OO_ExclaimEqual || oo == OO_Exclaim) {
                        return true;
                    }
                    if (const auto* cd = dyn_cast<CXXConversionDecl>(md);
                        cd && cd->getConversionType()->isBooleanType()) {
                        return true;
                    }
                    if (md->getIdentifier() && md->getName() == "get") return true;
                }
                if (rname == "basic_string" && md->getIdentifier()) {
                    const llvm::StringRef mname = md->getName();
                    if (mname == "c_str" || mname == "data" || mname == "size" ||
                        mname == "length" || mname == "empty") {
                        return true;
                    }
                }
                if (rname == "array" && md->getIdentifier()) {
                    const llvm::StringRef mname = md->getName();
                    if (mname == "data" || mname == "size" || mname == "empty") return true;
                }
            }
        }
        return false;
    }

    // Truly read-only observers on standard/safecpp wrappers that cannot mutate receiver fields
    // (including `mutable` pointee fields) or call user callbacks.
    static bool is_known_pure_observer_call(const CallExpr* call, const FunctionDecl* callee) {
        if (!callee) return false;
        if (callee->isInStdNamespace()) {
            if (const auto* op = dyn_cast_or_null<CXXOperatorCallExpr>(call);
                op &&
                (op->getOperator() == OO_EqualEqual || op->getOperator() == OO_ExclaimEqual) &&
                op->getNumArgs() == 2) {
                const QualType t0 = op->getArg(0)->getType().getNonReferenceType();
                const QualType t1 = op->getArg(1)->getType().getNonReferenceType();
                if ((is_smart_ptr_type(t0) && t1->isNullPtrType()) ||
                    (is_smart_ptr_type(t1) && t0->isNullPtrType())) {
                    return true;
                }
            }
        }
        const auto* md = dyn_cast<CXXMethodDecl>(callee);
        if (!md) return false;
        const CXXRecordDecl* rec = md->getParent();
        if (!rec || !rec->getIdentifier()) return false;
        const llvm::StringRef rname = rec->getName();
        const OverloadedOperatorKind oo = md->getOverloadedOperator();
        const llvm::StringRef mname = md->getIdentifier() ? md->getName() : llvm::StringRef();
        const auto* ns = dyn_cast_or_null<NamespaceDecl>(rec->getDeclContext());
        if (ns && ns->getName() == "safecpp") {
            if (rname == "non_null") {
                return oo == OO_Star || oo == OO_Arrow || oo == OO_EqualEqual ||
                       oo == OO_ExclaimEqual || mname == "get" || mname == "ref";
            }
            if (rname == "nullable_ptr") {
                if (const auto* cd = dyn_cast<CXXConversionDecl>(md);
                    cd && cd->getConversionType()->isBooleanType()) {
                    return true;
                }
                return mname == "is_null" || mname == "has_value" || mname == "try_get";
            }
            if (rname == "c_string_view") {
                return mname == "c_str" || mname == "size" || mname == "empty" || mname == "equals";
            }
            if (rname == "bounded_cstring_writer") {
                return mname == "is_valid" || mname == "size" || mname == "capacity" ||
                       mname == "remaining" || mname == "c_str" || mname == "view";
            }
            return false;
        }
        if (rec->isInStdNamespace()) {
            if (rname == "unique_ptr" || rname == "shared_ptr" ||
                rname == "__shared_ptr_access" || rname == "__shared_ptr") {
                if (oo == OO_Star || oo == OO_Arrow || oo == OO_Subscript || oo == OO_EqualEqual ||
                    oo == OO_ExclaimEqual || oo == OO_Exclaim) {
                    return true;
                }
                if (const auto* cd = dyn_cast<CXXConversionDecl>(md);
                    cd && cd->getConversionType()->isBooleanType()) {
                    return true;
                }
                return mname == "get";
            }
            if (rname == "basic_string") {
                return mname == "c_str" || mname == "data" || mname == "size" ||
                       mname == "length" || mname == "empty";
            }
            if (rname == "array") {
                return mname == "data" || mname == "size" || mname == "empty";
            }
        }
        return false;
    }

    static bool has_arrow_or_deref(const Expr* e) {
        while (e) {
            e = strip_trivial_wrappers(e);
            if (!e) return false;
            if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
                if (uo->getOpcode() == UO_Deref) return true;
                e = uo->getSubExpr();
                continue;
            }
            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(e)) {
                if (op->getOperator() == OO_Star || op->getOperator() == OO_Arrow) return true;
                if (op->getOperator() == OO_Subscript && op->getNumArgs() == 2 &&
                    is_smart_ptr_type(op->getArg(0)->getType())) {
                    return true;
                }
            }
            if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
                if (ase->getBase() && ase->getBase()->getType()->isPointerType()) return true;
            }
            if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
                return has_arrow_or_deref(co->getTrueExpr()) ||
                       has_arrow_or_deref(co->getFalseExpr());
            }
            if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
                return has_arrow_or_deref(bco->getCommon()) ||
                       has_arrow_or_deref(bco->getFalseExpr());
            }
            if (const auto* me = dyn_cast<MemberExpr>(e)) {
                if (me->isArrow()) return true;
                e = me->getBase();
                continue;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_PtrMemI) return true;
                if (bo->getOpcode() == BO_PtrMemD) {
                    e = bo->getLHS();
                    continue;
                }
            }
            break;
        }
        return false;
    }

    static bool is_member_call_arrow(const CXXMemberCallExpr* mc) {
        if (!mc) return false;
        const Expr* callee = strip_trivial_wrappers(mc->getCallee());
        if (const auto* me = dyn_cast_or_null<MemberExpr>(callee)) {
            return me->isArrow() || has_arrow_or_deref(me->getBase());
        }
        if (const auto* bo = dyn_cast_or_null<BinaryOperator>(callee)) {
            if (bo->getOpcode() == BO_PtrMemI) return true;
            if (bo->getOpcode() == BO_PtrMemD) return has_arrow_or_deref(bo->getLHS());
        }
        return false;
    }

    static void invalidate_mutable_descendants(FlowState& state, const PointerKey& prefix) {
        for (auto it = state.proven_nonnull.begin(); it != state.proven_nonnull.end();) {
            if (it->has_prefix(prefix) && it->fields.size() > prefix.fields.size() &&
                has_mutable_field_after(*it, prefix.fields.size())) {
                state.may_be_null.insert(*it);
                it = state.proven_nonnull.erase(it);
            } else {
                ++it;
            }
        }
        for (auto it = state.proven_null.begin(); it != state.proven_null.end();) {
            if (it->has_prefix(prefix) && it->fields.size() > prefix.fields.size() &&
                has_mutable_field_after(*it, prefix.fields.size())) {
                it = state.proven_null.erase(it);
            } else {
                ++it;
            }
        }
        for (auto it = state.obj_ptr_aliases.begin(); it != state.obj_ptr_aliases.end();) {
            if (it->first.has_prefix(prefix) && it->first.fields.size() > prefix.fields.size() &&
                has_mutable_field_after(it->first, prefix.fields.size())) {
                state.unknown_obj_ptrs.insert(it->first);
                it = state.obj_ptr_aliases.erase(it);
            } else {
                ++it;
            }
        }
    }

    static bool is_persistent_nonnull_key(const PointerKey& k) {
        if (k.fields.empty()) {
            return k.root && k.root->hasGlobalStorage() &&
                   is_trackable_ptr_type(k.root->getType()) &&
                   is_decl_annotated_nonnull(k.root, k.root->getType());
        }
        const FieldDecl* fd = k.fields.back();
        return fd && is_trackable_ptr_type(fd->getType()) &&
               is_decl_annotated_nonnull(fd, fd->getType());
    }

    static void clean_dirty_nonnull_contract(FlowState& state, const PointerKey& key) {
        for (auto it = state.dirty_nonnull_contracts.begin();
             it != state.dirty_nonnull_contracts.end();) {
            if (!it->is_array_elem && it->key == key) {
                it = state.dirty_nonnull_contracts.erase(it);
            } else {
                ++it;
            }
        }
    }

    bool is_unit_array_type(QualType qt) const {
        bool saw_array = false;
        while (const ArrayType* at = context.getAsArrayType(qt)) {
            saw_array = true;
            const auto* cat = dyn_cast<ConstantArrayType>(at);
            if (!cat || cat->getSize().getLimitedValue() != 1) return false;
            qt = at->getElementType();
        }
        return saw_array;
    }

    static void set_key_status(FlowState& state, const PointerKey& key, NullStatus st) {
        if (st == NullStatus::ProvenNull || st == NullStatus::MayBeNull) {
            for (const PointerKey& pn : state.proven_nonnull) {
                if (!(pn == key) && pn.has_prefix(key) && pn.fields.size() == key.fields.size() &&
                    !pn.base_steps.empty()) {
                    state.may_be_null.insert(pn);
                }
            }
        }
        invalidate_key_and_descendants(state, key, false);
        switch (st) {
            case NullStatus::ProvenNonNull:
                state.proven_nonnull.insert(key);
                clean_dirty_nonnull_contract(state, key);
                break;
            case NullStatus::ProvenNull:
                state.proven_null.insert(key);
                state.may_be_null.insert(key);
                break;
            case NullStatus::MayBeNull:
                state.may_be_null.insert(key);
                break;
            case NullStatus::Unchecked:
                break;
        }
    }

    bool extract_array_nonnull_contract_key(const Expr* expr,
                                            const FlowState& state,
                                            NonNullContractKey& out,
                                            bool& all_zero_idx) const {
        struct Step {
            const FieldDecl* field = nullptr;
            llvm::SmallVector<const CXXRecordDecl*, 2> base_path;
        };
        llvm::SmallVector<Step, 4> steps;
        llvm::SmallVector<const CXXRecordDecl*, 2> pending_d2b;
        bool saw_array = false;
        bool all_unit_array = true;
        bool cur_all_zero = true;
        bool base_is_var = false;
        const VarDecl* root_vd = nullptr;
        const Expr* cur = expr;
        unsigned depth = 0;
        while (cur && depth < 32) {
            ++depth;
            if (const auto* pe = dyn_cast<ParenExpr>(cur)) {
                cur = pe->getSubExpr();
                continue;
            }
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(cur)) {
                cur = ewc->getSubExpr();
                continue;
            }
            if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(cur)) {
                cur = mte->getSubExpr();
                continue;
            }
            if (const auto* ce = dyn_cast<CastExpr>(cur)) {
                const CastKind ck = ce->getCastKind();
                if (ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase) {
                    if (!ce->path_empty()) {
                        for (auto it = ce->path_end(); it != ce->path_begin();) {
                            --it;
                            if (*it) {
                                if (const auto* brd = (*it)->getType()->getAsCXXRecordDecl()) {
                                    pending_d2b.push_back(brd->getCanonicalDecl());
                                }
                            }
                        }
                    } else if (const auto* brd =
                                   ce->getType().getNonReferenceType()->getAsCXXRecordDecl()) {
                        pending_d2b.push_back(brd->getCanonicalDecl());
                    }
                    cur = ce->getSubExpr();
                    continue;
                }
                if (ck == CK_NoOp || ck == CK_LValueToRValue || ck == CK_ArrayToPointerDecay ||
                    ck == CK_BaseToDerived || ck == CK_LValueBitCast) {
                    cur = ce->getSubExpr();
                    continue;
                }
                return false;
            }
            if (const auto* ase = dyn_cast<ArraySubscriptExpr>(cur)) {
                const Expr* base = ase->getBase();
                if (!base) return false;
                if (!is_literal_zero_index(ase->getIdx())) cur_all_zero = false;
                const Expr* raw_base = base->IgnoreParenImpCasts();
                if (!raw_base) return false;
                const QualType base_ty = raw_base->getType().getNonReferenceType();
                if (const ArrayType* at = context.getAsArrayType(base_ty)) {
                    saw_array = true;
                    const auto* cat = dyn_cast<ConstantArrayType>(at);
                    if (!cat || cat->getSize().getLimitedValue() != 1) all_unit_array = false;
                    cur = raw_base;
                    continue;
                }
                return false;
            }
            if (const auto* me = dyn_cast<MemberExpr>(cur)) {
                if (!pending_d2b.empty() && !steps.empty()) {
                    steps.back().base_path.assign(pending_d2b.rbegin(), pending_d2b.rend());
                    pending_d2b.clear();
                }
                const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
                if (!fd) return false;
                Step st;
                st.field = fd;
                steps.push_back(std::move(st));
                if (me->isArrow()) {
                    const Expr* base = strip_lvalue_wrappers(me->getBase());
                    if (const auto* op = dyn_cast_or_null<CXXOperatorCallExpr>(base);
                        op && op->getOperator() == OO_Arrow && op->getNumArgs() == 1) {
                        cur = op->getArg(0);
                        continue;
                    }
                }
                cur = me->getBase();
                continue;
            }
            if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
                if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl());
                    bd && bd->getBinding()) {
                    cur = bd->getBinding();
                    continue;
                }
                if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                    root_vd = vd;
                    base_is_var = true;
                    break;
                }
                return false;
            }
            if (isa<CXXThisExpr>(cur)) {
                root_vd = nullptr;
                base_is_var = true;
                break;
            }
            return false;
        }
        if (!base_is_var || !saw_array) return false;
        if (!pending_d2b.empty() && !steps.empty()) {
            steps.back().base_path.assign(pending_d2b.rbegin(), pending_d2b.rend());
            pending_d2b.clear();
        }
        PointerKey pk;
        pk.root = root_vd;
        if (root_vd) {
            if (auto rit = state.ref_aliases.find(root_vd); rit != state.ref_aliases.end()) {
                pk = rit->second;
            }
        }
        if (steps.empty()) {
            if (!pk.root || !pk.fields.empty() || !pk.root->hasGlobalStorage()) return false;
            const QualType et = unwrap_nonzero_array_type(pk.root->getType());
            if (et.isNull() || !is_trackable_ptr_type(et) ||
                !is_decl_annotated_nonnull(pk.root, pk.root->getType())) {
                return false;
            }
        } else {
            const CXXRecordDecl* cur_rec = nullptr;
            if (!pk.fields.empty() && pk.fields.back()) {
                QualType rt = pk.fields.back()->getType().getNonReferenceType();
                const QualType pt = extract_pointee_type(rt);
                if (!pt.isNull()) rt = pt;
                cur_rec = rt->getAsCXXRecordDecl();
            } else if (pk.root) {
                QualType rt = pk.root->getType().getNonReferenceType();
                const QualType pt = extract_pointee_type(rt);
                if (!pt.isNull()) rt = pt;
                cur_rec = rt->getAsCXXRecordDecl();
            } else {
                cur_rec = current_this_rec;
            }
            for (auto it = steps.rbegin(); it != steps.rend(); ++it) {
                const unsigned fidx = static_cast<unsigned>(pk.fields.size());
                const FieldDecl* fd = it->field;
                if (cur_rec && fd) {
                    const auto* target_rec = dyn_cast<CXXRecordDecl>(fd->getParent());
                    if (target_rec &&
                        target_rec->getCanonicalDecl() != cur_rec->getCanonicalDecl() &&
                        !it->base_path.empty() &&
                        has_ambiguous_base(cur_rec, it->base_path.back())) {
                        for (const CXXRecordDecl* brd : it->base_path) {
                            pk.base_steps.push_back({fidx, brd});
                        }
                    }
                }
                pk.fields.push_back(fd);
                if (fd) {
                    QualType ft = unwrap_nonzero_array_type(fd->getType().getNonReferenceType());
                    if (!ft.isNull()) {
                        const QualType pt = extract_pointee_type(ft);
                        if (!pt.isNull()) ft = pt;
                        cur_rec = ft->getAsCXXRecordDecl();
                    } else {
                        cur_rec = nullptr;
                    }
                }
            }
            const FieldDecl* leaf = pk.fields.back();
            if (!leaf) return false;
            const QualType et = unwrap_nonzero_array_type(leaf->getType());
            if (et.isNull() || !is_trackable_ptr_type(et) ||
                !is_decl_annotated_nonnull(leaf, leaf->getType())) {
                return false;
            }
        }
        out.key = std::move(pk);
        out.is_array_elem = true;
        out.is_unit_array = all_unit_array;
        all_zero_idx = cur_all_zero;
        return true;
    }

    void collect_nonnull_contract_keys(const Expr* expr,
                                       const FlowState& state,
                                       std::set<NonNullContractKey>& out,
                                       unsigned depth = 0) const {
        if (!expr || depth >= 16) return;
        const Expr* e = unwrap_rvalue_ref_expr(expr);
        if (!e) return;
        if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
            collect_nonnull_contract_keys(co->getTrueExpr(), state, out, depth + 1);
            collect_nonnull_contract_keys(co->getFalseExpr(), state, out, depth + 1);
            return;
        }
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
            collect_nonnull_contract_keys(bco->getCommon(), state, out, depth + 1);
            collect_nonnull_contract_keys(bco->getFalseExpr(), state, out, depth + 1);
            return;
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl()); bd && bd->getBinding()) {
                collect_nonnull_contract_keys(bd->getBinding(), state, out, depth + 1);
                return;
            }
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                if (auto cit = state.ref_nonnull_contracts.find(vd);
                    cit != state.ref_nonnull_contracts.end()) {
                    out.insert(cit->second.begin(), cit->second.end());
                }
            }
        }
        const Expr* slot_sub = nullptr;
        if (const auto* uo = dyn_cast<UnaryOperator>(e);
            uo && uo->getOpcode() == UO_Deref && is_trackable_ptr_type(uo->getType())) {
            slot_sub = uo->getSubExpr();
        } else {
            const Expr* sub_base = nullptr;
            const Expr* sub_idx = nullptr;
            if (extract_ptr_subscript(e, sub_base, sub_idx) && is_trackable_ptr_type(e->getType())) {
                slot_sub = sub_base;
            }
        }
        if (slot_sub) {
            PointerKey pp_key;
            if (extract_pointer_key_raw(slot_sub, state, pp_key) && pp_key.root &&
                pp_key.fields.empty()) {
                if (auto cit = state.ptr_slot_nonnull_contracts.find(pp_key.root);
                    cit != state.ptr_slot_nonnull_contracts.end()) {
                    out.insert(cit->second.begin(), cit->second.end());
                }
                if (auto sit = state.ptr_slot_aliases.find(pp_key.root);
                    sit != state.ptr_slot_aliases.end()) {
                    for (const PointerKey& t : sit->second) {
                        if (is_persistent_nonnull_key(t)) out.insert({t, false, false});
                    }
                }
            }
        }
        NonNullContractKey ack;
        bool dummy_zero = false;
        if (extract_array_nonnull_contract_key(e, state, ack, dummy_zero)) {
            out.insert(ack);
            return;
        }
        std::set<PointerKey> targets;
        bool has_unknown = false;
        collect_ref_target_keys(e, state, targets, has_unknown);
        (void)has_unknown;
        for (const PointerKey& tk : targets) {
            if (is_persistent_nonnull_key(tk)) {
                out.insert({tk, false, false});
            }
        }
    }

    static bool is_mutable_alias_holder_type(QualType ty) {
        if (ty.isNull()) return false;
        const QualType nonref = ty.getNonReferenceType();
        if (ty->isReferenceType() && !nonref.isConstQualified() && is_trackable_ptr_type(nonref)) {
            return true;
        }
        if (nonref->isPointerType()) {
            const QualType pt = nonref->getPointeeType();
            if (pt->isRecordType()) return true;
            if (!pt.isConstQualified() &&
                (pt->isPointerType() || pt->isVoidType() || pt->isMemberPointerType())) {
                return true;
            }
        }
        return nonref->isRecordType() || nonref->isArrayType() || is_smart_ptr_type(nonref);
    }

    static void collect_obj_nonnull_contracts_for_key(const FlowState& state,
                                                      const PointerKey& rk,
                                                      std::set<NonNullContractKey>& out) {
        for (const auto& kv : state.obj_nonnull_contracts) {
            if (kv.first.has_prefix(rk) || rk.has_prefix(kv.first)) {
                out.insert(kv.second.begin(), kv.second.end());
            }
        }
    }

    static void redirty_obj_nonnull_contracts_for_key(FlowState& state, const PointerKey& rk) {
        for (const auto& kv : state.obj_nonnull_contracts) {
            if (kv.first.has_prefix(rk) || rk.has_prefix(kv.first)) {
                state.dirty_nonnull_contracts.insert(kv.second.begin(), kv.second.end());
            }
        }
    }

    void redirty_obj_nonnull_contracts_with_aliases(FlowState& state,
                                                    const PointerKey& rk,
                                                    bool allow_escaped_fallback) const {
        redirty_obj_nonnull_contracts_for_key(state, rk);
        bool matched_alias = false;
        bool is_unknown = false;
        for (const PointerKey& unk : state.unknown_obj_ptrs) {
            if (rk.has_prefix(unk)) {
                is_unknown = true;
                break;
            }
        }
        for (const auto& kv : state.obj_ptr_aliases) {
            if (!rk.has_prefix(kv.first)) continue;
            matched_alias = true;
            llvm::SmallVector<const FieldDecl*, 4> suffix(
                rk.fields.begin() + kv.first.fields.size(), rk.fields.end());
            for (const PointerKey& tgt : kv.second) {
                PointerKey mapped;
                if (append_fields(tgt, suffix, mapped)) {
                    redirty_obj_nonnull_contracts_for_key(state, mapped);
                }
            }
        }
        if (is_unknown || (!matched_alias && allow_escaped_fallback)) {
            for (const PointerKey& ek : state.escaped_obj_keys) {
                redirty_obj_nonnull_contracts_for_key(state, ek);
            }
        }
    }

    void redirty_ptr_dtor_contracts(const CXXDeleteExpr* de, FlowState& state) const {
        if (!de) return;
        const QualType dt = context.getBaseElementType(de->getDestroyedType());
        if (const CXXRecordDecl* rd = dt->getAsCXXRecordDecl()) {
            if (rd->hasDefinition() && rd->hasTrivialDestructor() && !rd->isPolymorphic()) {
                return;
            }
        }
        const Expr* arg = de->getArgument();
        if (!arg) return;
        llvm::SmallVector<const Expr*, 4> branches;
        collect_ptr_expr_branches(arg, branches);
        for (const Expr* b : branches) {
            PointerKey arg_key;
            if (extract_pointer_key_raw(b, state, arg_key)) {
                redirty_obj_nonnull_contracts_with_aliases(state, arg_key,
                                                           /*allow_escaped_fallback=*/true);
            }
        }
    }

    void collect_expr_nonnull_contracts(const Expr* expr,
                                        QualType slot_ty,
                                        const FlowState& state,
                                        std::set<NonNullContractKey>& out,
                                        unsigned depth = 0) const {
        if (!expr || depth >= 12) return;
        const Expr* e = expr;
        while (e) {
            if (const auto* pe = dyn_cast<ParenExpr>(e)) {
                e = pe->getSubExpr();
            } else if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
            } else if (const auto* sil = dyn_cast<CXXStdInitializerListExpr>(e)) {
                e = sil->getSubExpr();
            } else if (const auto* imp = dyn_cast<ImplicitCastExpr>(e)) {
                e = imp->getSubExpr();
            } else if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
                e = die->getExpr();
            } else {
                break;
            }
        }
        if (!e) return;
        if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
            if (auto it = state.temp_nonnull_contracts.find(bte);
                it != state.temp_nonnull_contracts.end()) {
                out.insert(it->second.begin(), it->second.end());
            }
            collect_expr_nonnull_contracts(bte->getSubExpr(), slot_ty, state, out, depth + 1);
            return;
        }
        if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
            collect_expr_nonnull_contracts(co->getTrueExpr(), slot_ty, state, out, depth + 1);
            collect_expr_nonnull_contracts(co->getFalseExpr(), slot_ty, state, out, depth + 1);
            return;
        }
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
            collect_expr_nonnull_contracts(bco->getCommon(), slot_ty, state, out, depth + 1);
            collect_expr_nonnull_contracts(bco->getFalseExpr(), slot_ty, state, out, depth + 1);
            return;
        }
        if (const auto* lam = dyn_cast<LambdaExpr>(e)) {
            auto ci = lam->capture_init_begin();
            for (const LambdaCapture& cap : lam->captures()) {
                const Expr* cinit = (ci != lam->capture_init_end()) ? *ci++ : nullptr;
                if (!cap.capturesVariable()) continue;
                const auto* cv = dyn_cast_or_null<VarDecl>(cap.getCapturedVar());
                if (cap.getCaptureKind() == LCK_ByRef) {
                    if (lam->isInitCapture(&cap) && cinit) {
                        const QualType cty = cv ? cv->getType() : QualType{};
                        collect_expr_nonnull_contracts(cinit, cty, state, out, depth + 1);
                    } else if (cv) {
                        if (is_trackable_ptr_type(cv->getType())) {
                            if (auto cit = state.ref_nonnull_contracts.find(cv);
                                cit != state.ref_nonnull_contracts.end()) {
                                out.insert(cit->second.begin(), cit->second.end());
                            }
                            if (is_persistent_nonnull_key(PointerKey{cv, {}})) {
                                out.insert({PointerKey{cv, {}}, false, false});
                            }
                        } else if (cv->getType().getNonReferenceType()->isRecordType() ||
                                   cv->getType().getNonReferenceType()->isArrayType()) {
                            collect_obj_nonnull_contracts_for_key(state, PointerKey{cv, {}}, out);
                        }
                    }
                } else if (cap.getCaptureKind() == LCK_ByCopy) {
                    if (lam->isInitCapture(&cap) && cinit) {
                        const QualType cty = cv ? cv->getType() : QualType{};
                        if (is_mutable_alias_holder_type(cty)) {
                            collect_expr_nonnull_contracts(cinit, cty, state, out, depth + 1);
                        }
                    } else if (cv && is_mutable_alias_holder_type(cv->getType())) {
                        if (auto cit = state.ptr_slot_nonnull_contracts.find(cv);
                            cit != state.ptr_slot_nonnull_contracts.end()) {
                            out.insert(cit->second.begin(), cit->second.end());
                        }
                        collect_obj_nonnull_contracts_for_key(state, PointerKey{cv, {}}, out);
                    }
                }
            }
            return;
        }
        if (const auto* ne = dyn_cast<CXXNewExpr>(e)) {
            if (ne->hasInitializer()) {
                collect_expr_nonnull_contracts(ne->getInitializer(), QualType{}, state, out,
                                               depth + 1);
            }
            return;
        }
        if (!slot_ty.isNull() && slot_ty->isReferenceType() &&
            !slot_ty.getNonReferenceType().isConstQualified() &&
            is_trackable_ptr_type(slot_ty.getNonReferenceType())) {
            collect_nonnull_contract_keys(unwrap_rvalue_ref_expr(e), state, out);
            return;
        }
        if (!slot_ty.isNull() && slot_ty->isPointerType() &&
            !slot_ty->getPointeeType().isConstQualified() &&
            (slot_ty->getPointeeType()->isPointerType() ||
             slot_ty->getPointeeType()->isVoidType() ||
             slot_ty->getPointeeType()->isMemberPointerType())) {
            llvm::SmallVector<const Expr*, 4> branches;
            collect_ptr_expr_branches(e, branches);
            for (const Expr* b : branches) {
                const Expr* stripped = strip_trivial_wrappers(b);
                if (const auto* imp = dyn_cast_or_null<ImplicitCastExpr>(stripped);
                    imp && imp->getCastKind() == CK_BitCast) {
                    stripped = strip_trivial_wrappers(imp->getSubExpr());
                }
                if (!stripped) continue;
                if (const auto* uo = dyn_cast<UnaryOperator>(stripped);
                    uo && uo->getOpcode() == UO_AddrOf) {
                    if (uo->getSubExpr() && is_trackable_ptr_type(uo->getSubExpr()->getType())) {
                        collect_nonnull_contract_keys(uo->getSubExpr(), state, out);
                    }
                    continue;
                }
                PointerKey pk;
                if (extract_pointer_key_raw(stripped, state, pk)) {
                    if (pk.root && pk.fields.empty()) {
                        if (auto cit = state.ptr_slot_nonnull_contracts.find(pk.root);
                            cit != state.ptr_slot_nonnull_contracts.end()) {
                            out.insert(cit->second.begin(), cit->second.end());
                        }
                        if (auto sit = state.ptr_slot_aliases.find(pk.root);
                            sit != state.ptr_slot_aliases.end()) {
                            for (const PointerKey& t : sit->second) {
                                if (is_persistent_nonnull_key(t)) out.insert({t, false, false});
                            }
                        }
                    }
                    collect_obj_nonnull_contracts_for_key(state, pk, out);
                }
            }
            return;
        }
        auto collect_agg = [&](QualType agg_ty, const Expr* const* inits, unsigned num_inits,
                               const Expr* array_filler, const FieldDecl* union_field,
                               bool is_paren_init) {
            if (agg_ty->isArrayType()) {
                const QualType elem_ty = context.getBaseElementType(agg_ty);
                for (unsigned i = 0; i < num_inits; ++i) {
                    if (inits[i]) {
                        collect_expr_nonnull_contracts(inits[i], elem_ty, state, out, depth + 1);
                    }
                }
                if (array_filler) {
                    collect_expr_nonnull_contracts(array_filler, elem_ty, state, out, depth + 1);
                }
                return;
            }
            const RecordDecl* rd = agg_ty->getAsRecordDecl();
            if (!rd || !rd->isCompleteDefinition()) return;
            if (rd->isUnion()) {
                const FieldDecl* active = union_field;
                if (!active && is_paren_init && num_inits > 0) {
                    for (const FieldDecl* fd : rd->fields()) {
                        if (!fd->isUnnamedBitField()) {
                            active = fd;
                            break;
                        }
                    }
                }
                if (active && num_inits > 0 && inits[0] &&
                    is_mutable_alias_holder_type(active->getType())) {
                    collect_expr_nonnull_contracts(inits[0], active->getType(), state, out,
                                                   depth + 1);
                }
                return;
            }
            unsigned idx = 0;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                for (const CXXBaseSpecifier& base : cxx_rd->bases()) {
                    if (idx >= num_inits) return;
                    if (inits[idx]) {
                        collect_expr_nonnull_contracts(inits[idx], base.getType(), state, out,
                                                       depth + 1);
                    }
                    ++idx;
                }
            }
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isUnnamedBitField()) continue;
                if (idx >= num_inits) break;
                const Expr* elem = inits[idx++];
                if (elem && is_mutable_alias_holder_type(fd->getType())) {
                    collect_expr_nonnull_contracts(elem, fd->getType(), state, out, depth + 1);
                }
            }
        };
        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            const InitListExpr* sem = ile->getSemanticForm() ? ile->getSemanticForm() : ile;
            collect_agg(sem->getType(), sem->getInits(), sem->getNumInits(), sem->getArrayFiller(),
                        sem->getInitializedFieldInUnion(), /*is_paren_init=*/false);
            return;
        }
#if LLVM_VERSION_MAJOR >= 16
        if (const auto* pl = dyn_cast<CXXParenListInitExpr>(e)) {
            const auto inits = pl->getInitExprs();
            collect_agg(pl->getType(), inits.data(), static_cast<unsigned>(inits.size()),
                        pl->getArrayFiller(), pl->getInitializedFieldInUnion(),
                        /*is_paren_init=*/true);
            return;
        }
#endif
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (cd && (cd->isCopyConstructor() || cd->isMoveConstructor()) &&
                ctor->getNumArgs() >= 1) {
                collect_expr_nonnull_contracts(ctor->getArg(0), QualType{}, state, out, depth + 1);
                return;
            }
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const QualType pty =
                    (cd && i < cd->getNumParams()) ? cd->getParamDecl(i)->getType() : QualType{};
                if (is_mutable_alias_holder_type(pty) ||
                    (pty.isNull() && is_mutable_alias_holder_type(ctor->getArg(i)->getType()))) {
                    collect_expr_nonnull_contracts(ctor->getArg(i), pty, state, out, depth + 1);
                }
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(e)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                (callee->getName() == "move" || callee->getName() == "forward") &&
                call->getNumArgs() == 1) {
                collect_expr_nonnull_contracts(call->getArg(0), QualType{}, state, out, depth + 1);
                return;
            }
            if (is_known_pure_non_mutating_call(call, callee)) return;
            if (const auto* mc = dyn_cast<CXXMemberCallExpr>(call)) {
                if (const Expr* obj = mc->getImplicitObjectArgument()) {
                    collect_expr_nonnull_contracts(obj, QualType{}, state, out, depth + 1);
                }
            }
            const unsigned arg_offset = StmtFlow::member_operator_arg_offset(call, callee);
            for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                const unsigned pi = i - arg_offset;
                const QualType pty = (callee && pi < callee->getNumParams())
                                         ? callee->getParamDecl(pi)->getType()
                                         : QualType{};
                if (is_mutable_alias_holder_type(pty) ||
                    (pty.isNull() && is_mutable_alias_holder_type(call->getArg(i)->getType()))) {
                    collect_expr_nonnull_contracts(call->getArg(i), pty, state, out, depth + 1);
                }
            }
            return;
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                if (auto lit = state.lambda_ref_captures.find(vd);
                    lit != state.lambda_ref_captures.end()) {
                    for (const PointerKey& ck : lit->second) {
                        if (is_persistent_nonnull_key(ck)) out.insert({ck, false, false});
                    }
                }
            }
        }
        PointerKey pk;
        if (extract_pointer_key_raw(e, state, pk)) {
            collect_obj_nonnull_contracts_for_key(state, pk, out);
            if (e->getType()->isPointerType()) {
                for (const auto& kv : state.obj_ptr_aliases) {
                    if (!pk.has_prefix(kv.first)) continue;
                    llvm::SmallVector<const FieldDecl*, 4> suffix(
                        pk.fields.begin() + kv.first.fields.size(), pk.fields.end());
                    for (const PointerKey& tgt : kv.second) {
                        PointerKey mapped;
                        if (append_fields(tgt, suffix, mapped)) {
                            collect_obj_nonnull_contracts_for_key(state, mapped, out);
                        }
                    }
                }
            }
        }
    }

    void record_obj_nonnull_contracts(const PointerKey& prefix,
                                      const Expr* init_expr,
                                      FlowState& state,
                                      unsigned depth = 0) const {
        if (!init_expr || depth >= 4) return;
        const Expr* e = init_expr;
        while (e) {
            if (const auto* pe = dyn_cast<ParenExpr>(e)) {
                e = pe->getSubExpr();
            } else if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                e = ewc->getSubExpr();
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                e = bte->getSubExpr();
            } else if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
                e = die->getExpr();
            } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
                e = fce->getSubExpr();
            } else if (const auto* ctor = dyn_cast<CXXConstructExpr>(e);
                       ctor && ctor->isElidable() && ctor->getNumArgs() == 1) {
                e = ctor->getArg(0);
            } else {
                break;
            }
        }
        if (!e) return;
        auto record_agg = [&](QualType agg_ty, const Expr* const* inits, unsigned num_inits,
                              const Expr* array_filler, const FieldDecl* union_field,
                              bool is_paren_init) {
            if (agg_ty->isArrayType()) {
                std::set<NonNullContractKey> ckeys;
                collect_expr_nonnull_contracts(e, QualType{}, state, ckeys, 0);
                if (!ckeys.empty()) {
                    state.obj_nonnull_contracts[prefix].insert(ckeys.begin(), ckeys.end());
                }
                (void)inits;
                (void)num_inits;
                (void)array_filler;
                return;
            }
            const RecordDecl* rd = agg_ty->getAsRecordDecl();
            if (!rd || !rd->isCompleteDefinition()) return;
            if (rd->isUnion()) {
                const FieldDecl* active = union_field;
                if (!active && is_paren_init && num_inits > 0) {
                    for (const FieldDecl* fd : rd->fields()) {
                        if (!fd->isUnnamedBitField()) {
                            active = fd;
                            break;
                        }
                    }
                }
                if (active && num_inits > 0 && inits[0] &&
                    is_mutable_alias_holder_type(active->getType())) {
                    PointerKey fk = prefix;
                    fk.fields.push_back(active);
                    record_obj_nonnull_contracts(fk, inits[0], state, depth + 1);
                }
                return;
            }
            unsigned idx = 0;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                for (const CXXBaseSpecifier& base : cxx_rd->bases()) {
                    if (idx >= num_inits) return;
                    if (inits[idx]) {
                        record_obj_nonnull_contracts(prefix, inits[idx], state, depth + 1);
                    }
                    ++idx;
                }
            }
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isUnnamedBitField()) continue;
                if (idx >= num_inits) break;
                const Expr* elem = inits[idx++];
                if (!elem || !is_mutable_alias_holder_type(fd->getType())) continue;
                PointerKey fk = prefix;
                fk.fields.push_back(fd);
                if (fd->getType()->isRecordType()) {
                    record_obj_nonnull_contracts(fk, elem, state, depth + 1);
                } else {
                    std::set<NonNullContractKey> ckeys;
                    collect_expr_nonnull_contracts(elem, fd->getType(), state, ckeys, 0);
                    if (!ckeys.empty()) {
                        state.obj_nonnull_contracts[fk].insert(ckeys.begin(), ckeys.end());
                    }
                }
            }
        };
        if (const auto* ile = dyn_cast<InitListExpr>(e)) {
            const InitListExpr* sem = ile->getSemanticForm() ? ile->getSemanticForm() : ile;
            record_agg(sem->getType(), sem->getInits(), sem->getNumInits(), sem->getArrayFiller(),
                       sem->getInitializedFieldInUnion(), /*is_paren_init=*/false);
            return;
        }
#if LLVM_VERSION_MAJOR >= 16
        if (const auto* pl = dyn_cast<CXXParenListInitExpr>(e)) {
            const auto inits = pl->getInitExprs();
            record_agg(pl->getType(), inits.data(), static_cast<unsigned>(inits.size()),
                       pl->getArrayFiller(), pl->getInitializedFieldInUnion(),
                       /*is_paren_init=*/true);
            return;
        }
#endif
        std::set<NonNullContractKey> ckeys;
        collect_expr_nonnull_contracts(init_expr, QualType{}, state, ckeys, 0);
        if (!ckeys.empty()) {
            state.obj_nonnull_contracts[prefix].insert(ckeys.begin(), ckeys.end());
        }
    }

    static std::string describe_nonnull_contract(const NonNullContractKey& ck,
                                                 std::string& kind_out) {
        if (ck.key.fields.empty()) {
            kind_out = "variable";
            return ck.key.root ? ck.key.root->getNameAsString() : "variable";
        }
        kind_out = "field";
        return ck.key.describe();
    }

    void check_nonnull_addr_leak(const Expr* rhs,
                                 QualType lhs_ptr_ty,
                                 SourceRange range,
                                 const FlowState& state) {
        if (!rhs || lhs_ptr_ty.isNull() || !lhs_ptr_ty->isPointerType()) return;
        const QualType pt = lhs_ptr_ty->getPointeeType();
        if (pt.isConstQualified()) return;
        if (!pt->isVoidType() && !pt->isPointerType() && !pt->isMemberPointerType()) return;
        llvm::SmallVector<const Expr*, 4> branches;
        collect_ptr_expr_branches(rhs, branches);
        std::set<NonNullContractKey> leaked;
        for (const Expr* b : branches) {
            const Expr* stripped = strip_trivial_wrappers(b);
            if (const auto* imp = dyn_cast_or_null<ImplicitCastExpr>(stripped);
                imp && imp->getCastKind() == CK_BitCast) {
                stripped = strip_trivial_wrappers(imp->getSubExpr());
            }
            if (!stripped) continue;
            if (const auto* uo = dyn_cast<UnaryOperator>(stripped);
                uo && uo->getOpcode() == UO_AddrOf) {
                const Expr* target = uo->getSubExpr();
                if (target && is_trackable_ptr_type(target->getType())) {
                    collect_nonnull_contract_keys(target, state, leaked);
                }
                continue;
            }
            PointerKey pk;
            if (extract_pointer_key_raw(stripped, state, pk) && pk.root && pk.fields.empty()) {
                if (auto cit = state.ptr_slot_nonnull_contracts.find(pk.root);
                    cit != state.ptr_slot_nonnull_contracts.end()) {
                    leaked.insert(cit->second.begin(), cit->second.end());
                }
                if (auto sit = state.ptr_slot_aliases.find(pk.root);
                    sit != state.ptr_slot_aliases.end()) {
                    for (const PointerKey& t : sit->second) {
                        if (is_persistent_nonnull_key(t)) leaked.insert({t, false, false});
                    }
                }
            }
        }
        for (const NonNullContractKey& ck : leaked) {
            std::string kind;
            const std::string label = describe_nonnull_contract(ck, kind);
            report(range, "escaping mutable address of SAFECPP_NONNULL " + kind + " '" + label +
                              "'");
        }
    }

    static bool is_addrof_base_deref(const Expr* sub, const Expr*& deref_base) {
        sub = sub->IgnoreParens();
        if (const auto* uo = dyn_cast<UnaryOperator>(sub); uo && uo->getOpcode() == UO_Deref) {
            deref_base = uo->getSubExpr();
            return true;
        }
        if (const auto* me = dyn_cast<MemberExpr>(sub); me && me->isArrow()) {
            deref_base = me->getBase();
            return true;
        }
        if (const auto* arr = dyn_cast<ArraySubscriptExpr>(sub)) {
            const Expr* base = arr->getBase()->IgnoreParenImpCasts();
            if (base->getType()->isPointerType()) {
                deref_base = arr->getBase();
                return true;
            }
        }
        return false;
    }

    using PreMoveStatusMap = llvm::DenseMap<const Expr*, NullStatus>;

    NullStatus classify_expr(const Expr* expr,
                             const FlowState& state,
                             std::string* origin_out = nullptr,
                             const PreMoveStatusMap* pre_move_status = nullptr) const {
        if (!expr) return NullStatus::Unchecked;
        if (auto it = state.pre_expr_status.find(expr); it != state.pre_expr_status.end())
            return it->second;
        if (pre_move_status) {
            if (auto it = pre_move_status->find(expr); it != pre_move_status->end())
                return it->second;
        }
        if (is_null_pointer_literal(context, expr)) {
            if (origin_out) *origin_out = "nullptr";
            return NullStatus::ProvenNull;
        }
        expr = strip_trivial_wrappers(expr);
        if (!expr) return NullStatus::Unchecked;
        if (auto it = state.pre_expr_status.find(expr); it != state.pre_expr_status.end())
            return it->second;
        if (pre_move_status) {
            if (auto it = pre_move_status->find(expr); it != pre_move_status->end())
                return it->second;
        }

        if (isa<ImplicitValueInitExpr>(expr) && is_trackable_ptr_type(expr->getType())) {
            if (origin_out) *origin_out = "nullptr";
            return NullStatus::ProvenNull;
        }
        if (const auto* ile = dyn_cast<InitListExpr>(expr);
            ile && ile->getNumInits() == 0 && is_trackable_ptr_type(ile->getType())) {
            if (origin_out) *origin_out = "nullptr";
            return NullStatus::ProvenNull;
        }
        if (is_non_null_wrapper_type(expr->getType())) return NullStatus::ProvenNonNull;
        if (isa<CXXThisExpr>(expr) || isa<StringLiteral>(expr) || isa<ObjCStringLiteral>(expr) ||
            isa<PredefinedExpr>(expr)) {
            return NullStatus::ProvenNonNull;
        }

        // Address-of: &x is non-null unless taking address through an unchecked dereference.
        if (const auto* uo = dyn_cast<UnaryOperator>(expr)) {
            if (uo->getOpcode() == UO_AddrOf) {
                const Expr* deref_base = nullptr;
                if (is_addrof_base_deref(uo->getSubExpr(), deref_base)) {
                    return classify_expr(deref_base, state, origin_out, pre_move_status);
                }
                return NullStatus::ProvenNonNull;
            }
            if (uo->getOpcode() == UO_PreInc || uo->getOpcode() == UO_PostInc ||
                uo->getOpcode() == UO_PreDec || uo->getOpcode() == UO_PostDec) {
                return classify_expr(uo->getSubExpr(), state, origin_out, pre_move_status);
            }
        }

        // dynamic_cast<T*> can always return nullptr even for non-null input.
        if (isa<CXXDynamicCastExpr>(expr)) {
            if (origin_out) *origin_out = "dynamic_cast";
            return NullStatus::MayBeNull;
        }

        // Casts (array/function decay, derived-to-base, qualification, reinterpret/static/c-style).
        if (const auto* imp = dyn_cast<ImplicitCastExpr>(expr)) {
            const CastKind ck = imp->getCastKind();
            if (ck == CK_NullToPointer || ck == CK_NullToMemberPointer) {
                if (origin_out) *origin_out = "nullptr";
                return NullStatus::ProvenNull;
            }
            if (ck == CK_FunctionToPointerDecay) return NullStatus::ProvenNonNull;
            if (ck == CK_ArrayToPointerDecay) {
                const Expr* sub = imp->getSubExpr()->IgnoreParens();
                if (const auto* me = dyn_cast<MemberExpr>(sub); me && me->isArrow()) {
                    return classify_expr(me->getBase(), state, origin_out, pre_move_status);
                }
                return NullStatus::ProvenNonNull;
            }
            if (ck == CK_BitCast || ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase ||
                ck == CK_BaseToDerived || ck == CK_BaseToDerivedMemberPointer ||
                ck == CK_DerivedToBaseMemberPointer || ck == CK_CPointerToObjCPointerCast ||
                ck == CK_AnyPointerToBlockPointerCast || ck == CK_NoOp || ck == CK_LValueToRValue) {
                return classify_expr(imp->getSubExpr(), state, origin_out, pre_move_status);
            }
            if (ck == CK_ConstructorConversion &&
                (is_smart_ptr_type(imp->getType()) || is_nullable_ptr_type(imp->getType()))) {
                return classify_expr(imp->getSubExpr(), state, origin_out, pre_move_status);
            }
        }
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr)) {
            if (cast->getType()->isPointerType() || cast->getType()->isMemberPointerType()) {
                return classify_expr(cast->getSubExpr(), state, origin_out, pre_move_status);
            }
        }

        // Standard placement new returns the supplied buffer; non-nothrow new is non-null.
        if (const auto* ne = dyn_cast<CXXNewExpr>(expr)) {
            if (is_std_placement_new(ne)) {
                return classify_expr(ne->getPlacementArg(0), state, origin_out, pre_move_status);
            }
            if (is_nothrow_new(ne)) {
                if (origin_out) *origin_out = "nothrow new";
                return NullStatus::MayBeNull;
            }
            return NullStatus::ProvenNonNull;
        }

        // Pointer arithmetic p + n / p - n preserves non-nullness of p.
        if (const auto* bo = dyn_cast<BinaryOperator>(expr)) {
            if (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) {
                if (bo->getLHS()->getType()->isPointerType())
                    return classify_expr(bo->getLHS(), state, origin_out, pre_move_status);
                if (bo->getRHS()->getType()->isPointerType())
                    return classify_expr(bo->getRHS(), state, origin_out, pre_move_status);
            }
            if (bo->isAssignmentOp())
                return classify_expr(bo->getRHS(), state, origin_out, pre_move_status);
            if (bo->getOpcode() == BO_Comma)
                return classify_expr(bo->getRHS(), state, origin_out, pre_move_status);
        }

        // Conditional operator cond ? t : f with condition refinement.
        if (const auto* co = dyn_cast<ConditionalOperator>(expr)) {
            FlowState t_state = state;
            FlowState f_state = state;
            bool t_feas = true;
            bool f_feas = true;
            refine_condition(co->getCond(), true, t_state, t_feas);
            refine_condition(co->getCond(), false, f_state, f_feas);
            std::string t_orig;
            std::string f_orig;
            NullStatus ts = t_feas ? classify_expr(co->getTrueExpr(), t_state, &t_orig,
                                                   pre_move_status)
                                   : NullStatus::ProvenNonNull;
            NullStatus fs = f_feas ? classify_expr(co->getFalseExpr(), f_state, &f_orig,
                                                   pre_move_status)
                                   : NullStatus::ProvenNonNull;
            if (!t_feas && f_feas) {
                if (origin_out) *origin_out = f_orig;
                return fs;
            }
            if (t_feas && !f_feas) {
                if (origin_out) *origin_out = t_orig;
                return ts;
            }
            if (ts == NullStatus::ProvenNonNull && fs == NullStatus::ProvenNonNull)
                return NullStatus::ProvenNonNull;
            if (ts == NullStatus::ProvenNull && fs == NullStatus::ProvenNull)
                return NullStatus::ProvenNull;
            if (ts == NullStatus::ProvenNull || fs == NullStatus::ProvenNull ||
                ts == NullStatus::MayBeNull || fs == NullStatus::MayBeNull) {
                if (origin_out) *origin_out = !t_orig.empty() ? t_orig : f_orig;
                return NullStatus::MayBeNull;
            }
            return NullStatus::Unchecked;
        }

        // GNU binary conditional operator `cond ?: f` fallback when arm statuses were not
        // pre-captured.
        if (const auto* bco = dyn_cast<BinaryConditionalOperator>(expr)) {
            FlowState t_state = state;
            FlowState f_state = state;
            bool t_feas = true;
            bool f_feas = true;
            refine_condition(bco->getCommon(), true, t_state, t_feas);
            refine_condition(bco->getCommon(), false, f_state, f_feas);
            std::string t_orig;
            std::string f_orig;
            NullStatus ts = t_feas ? classify_expr(bco->getCommon(), t_state, &t_orig,
                                                   pre_move_status)
                                   : NullStatus::ProvenNonNull;
            NullStatus fs = f_feas ? classify_expr(bco->getFalseExpr(), f_state, &f_orig,
                                                   pre_move_status)
                                   : NullStatus::ProvenNonNull;
            if (!t_feas && f_feas) {
                if (origin_out) *origin_out = f_orig;
                return fs;
            }
            if (t_feas && !f_feas) {
                if (origin_out) *origin_out = t_orig;
                return ts;
            }
            const NullStatus joined = join_null_status(ts, fs);
            if (joined == NullStatus::MayBeNull && origin_out) {
                *origin_out = !t_orig.empty() ? t_orig : f_orig;
            }
            return joined;
        }

        // Smart-pointer / nullable_ptr constructors.
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            if (is_smart_ptr_type(ctor->getType()) || is_nullable_ptr_type(ctor->getType())) {
                if (pre_move_status) {
                    auto it = pre_move_status->find(ctor);
                    if (it != pre_move_status->end()) return it->second;
                }
                if (ctor->getNumArgs() == 0) return NullStatus::ProvenNull;
                // std::shared_ptr aliasing constructors store arg 1 (element_type*), not arg 0
                // (the ownership control block).
                if (is_shared_ptr_aliasing_ctor(context, ctor)) {
                    return classify_expr(ctor->getArg(1), state, origin_out, pre_move_status);
                }
                const Expr* a0 = ctor->getArg(0);
                if (isa<CXXDefaultArgExpr>(a0)) return NullStatus::ProvenNull;
                return classify_expr(a0, state, origin_out, pre_move_status);
            }
        }

        // Calls (functions, methods, overloaded operators).
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                call->getNumArgs() == 1 &&
                (callee->getName() == "move" || callee->getName() == "forward")) {
                return classify_expr(call->getArg(0), state, origin_out, pre_move_status);
            }
            if (callee && is_trusted_nonnull_callee(call, callee)) {
                return NullStatus::ProvenNonNull;
            }
            // unique_ptr::get() / shared_ptr::get() / release() / nullable_ptr::try_get() track
            // receiver state. (Pre-order RAV visits enclosing DeclStmt/UO_Deref before release()
            // sets the receiver to ProvenNull, while pre_move_status handles post-release lookups.)
            if (const auto* mc = dyn_cast<CXXMemberCallExpr>(call)) {
                if (const CXXMethodDecl* md = mc->getMethodDecl();
                    md && md->getIdentifier() && md->getName() == "release") {
                    const Expr* obj = mc->getImplicitObjectArgument();
                    if (obj) obj = obj->IgnoreParenImpCasts();
                    if (obj && is_smart_ptr_type(obj->getType())) {
                        return classify_expr(obj, state, origin_out, pre_move_status);
                    }
                }
                PointerKey key;
                if (extract_pointer_key_raw(call, state, key)) {
                    if (state.proven_nonnull.count(key) != 0) return NullStatus::ProvenNonNull;
                    if (state.proven_null.count(key) != 0) return NullStatus::ProvenNull;
                    if (state.may_be_null.count(key) != 0) {
                        std::string nullable_name;
                        if (callee && is_known_nullable_callee(callee, nullable_name) && origin_out)
                            *origin_out = nullable_name;
                        else if (origin_out)
                            *origin_out = key.describe();
                        return NullStatus::MayBeNull;
                    }
                }
            }
            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(call);
                op && op->getNumArgs() == 1 &&
                (op->getOperator() == OO_Arrow || op->getOperator() == OO_Star)) {
                const Expr* recv = op->getArg(0)->IgnoreParenImpCasts();
                if (recv && is_non_null_wrapper_type(recv->getType())) {
                    if (op->getOperator() == OO_Arrow) return NullStatus::ProvenNonNull;
                    PointerKey key;
                    if (is_trackable_ptr_type(op->getType()) &&
                        extract_pointer_key_raw(op, state, key)) {
                        if (state.proven_nonnull.count(key) != 0) return NullStatus::ProvenNonNull;
                        if (state.proven_null.count(key) != 0) return NullStatus::ProvenNull;
                        if (state.may_be_null.count(key) != 0) {
                            if (origin_out) *origin_out = key.describe();
                            return NullStatus::MayBeNull;
                        }
                    }
                    return NullStatus::Unchecked;
                }
                if (recv && is_smart_ptr_type(recv->getType())) {
                    if (op->getOperator() == OO_Arrow) {
                        return classify_expr(recv, state, origin_out, pre_move_status);
                    }
                    PointerKey key;
                    if (is_trackable_ptr_type(op->getType()) &&
                        extract_pointer_key_raw(op, state, key)) {
                        if (state.proven_nonnull.count(key) != 0) return NullStatus::ProvenNonNull;
                        if (state.proven_null.count(key) != 0) return NullStatus::ProvenNull;
                        if (state.may_be_null.count(key) != 0) {
                            if (origin_out) *origin_out = key.describe();
                            return NullStatus::MayBeNull;
                        }
                    }
                }
            }
            std::string nullable_name;
            if (callee && is_known_nullable_callee(callee, nullable_name)) {
                if (origin_out) *origin_out = nullable_name;
                return NullStatus::MayBeNull;
            }
            if (type_has_nonnull_qualifier(call->getType())) return NullStatus::ProvenNonNull;
            if (type_has_nullable_qualifier(call->getType())) return NullStatus::MayBeNull;
            return NullStatus::Unchecked;
        }

        // Local, parameter, global, static variable, or member path lookup in FlowState.
        PointerKey key;
        if (extract_pointer_key_raw(expr, state, key)) {
            if (state.proven_nonnull.count(key) != 0) return NullStatus::ProvenNonNull;
            if (state.proven_null.count(key) != 0) return NullStatus::ProvenNull;
            if (key.root && key.fields.empty() && is_std_stream_global(key.root) &&
                state.may_be_null.count(key) == 0) {
                return NullStatus::ProvenNonNull;
            }
            // Annotated global/static variable (SAFECPP_NONNULL / _Nonnull) is trusted non-null
            // unless explicitly overwritten with null locally.
            if (key.root && key.fields.empty() && key.root->hasGlobalStorage() &&
                is_decl_annotated_nonnull(key.root, key.root->getType()) &&
                state.may_be_null.count(key) == 0 &&
                state.dirty_nonnull_contracts.count({key, false, false}) == 0) {
                return NullStatus::ProvenNonNull;
            }
            // Annotated member field (SAFECPP_NONNULL / _Nonnull) is trusted non-null unless
            // explicitly overwritten with null locally.
            if (!key.fields.empty() && key.fields.back()) {
                const FieldDecl* leaf = key.fields.back();
                if (is_decl_annotated_nonnull(leaf, leaf->getType()) &&
                    state.may_be_null.count(key) == 0 &&
                    state.dirty_nonnull_contracts.count({key, false, false}) == 0) {
                    return NullStatus::ProvenNonNull;
                }
                if (is_decl_annotated_nullable(leaf, leaf->getType())) {
                    if (origin_out) *origin_out = key.describe();
                    return NullStatus::MayBeNull;
                }
            }
            if (state.may_be_null.count(key) != 0) return NullStatus::MayBeNull;
            if (key.root && key.fields.empty() &&
                is_decl_annotated_nullable(key.root, key.root->getType())) {
                if (origin_out) *origin_out = key.describe();
                return NullStatus::MayBeNull;
            }
            return NullStatus::Unchecked;
        }

        // Non-local variable / global / static field.
        const Expr* resolved_expr = strip_lvalue_wrappers(expr);
        NonNullContractKey arr_ck;
        bool arr_zero_idx = false;
        if (extract_array_nonnull_contract_key(resolved_expr, state, arr_ck, arr_zero_idx)) {
            if (state.dirty_nonnull_contracts.count(arr_ck) != 0) {
                if (origin_out) *origin_out = arr_ck.key.describe();
                return NullStatus::MayBeNull;
            }
        }
        if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(resolved_expr)) {
            const ValueDecl* vd = dre->getDecl();
            if (is_std_stream_global(vd)) return NullStatus::ProvenNonNull;
            if (is_decl_annotated_nonnull(vd, vd->getType())) return NullStatus::ProvenNonNull;
            if (is_decl_annotated_nullable(vd, vd->getType())) {
                if (origin_out) *origin_out = vd->getNameAsString();
                return NullStatus::MayBeNull;
            }
        }
        if (const auto* me = dyn_cast_or_null<MemberExpr>(resolved_expr)) {
            if (const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl())) {
                if (is_decl_annotated_nonnull(fd, fd->getType())) return NullStatus::ProvenNonNull;
                if (is_decl_annotated_nullable(fd, fd->getType())) {
                    if (origin_out) *origin_out = fd->getNameAsString();
                    return NullStatus::MayBeNull;
                }
            }
        }

        return NullStatus::Unchecked;
    }

    // Refine FlowState according to a branch condition `cond == branch_val`.
    void refine_condition(const Expr* cond,
                          bool branch_val,
                          FlowState& state,
                          bool& feasible) const {
        if (!cond || !feasible) return;
        cond = cond->IgnoreParens();

        // Unwrap __builtin_expect(x, expected).
        if (const auto* call = dyn_cast<CallExpr>(cond)) {
            if (call->getBuiltinCallee() == Builtin::BI__builtin_expect &&
                call->getNumArgs() >= 1) {
                refine_condition(call->getArg(0), branch_val, state, feasible);
                return;
            }
            // nullable_ptr::is_null() / has_value()
            if (const auto* mc = dyn_cast<CXXMemberCallExpr>(call)) {
                const CXXMethodDecl* md = mc->getMethodDecl();
                const Expr* obj = mc->getImplicitObjectArgument();
                if (md && md->getIdentifier() && obj && is_nullable_ptr_type(obj->getType())) {
                    PointerKey key;
                    if (extract_pointer_key_raw(obj, state, key)) {
                        if (md->getName() == "is_null") {
                            apply_key_refinement(key, !branch_val, state, feasible);
                            return;
                        }
                        if (md->getName() == "has_value") {
                            apply_key_refinement(key, branch_val, state, feasible);
                            return;
                        }
                    }
                }
            }
        }

        // Unwrap casts to bool (PointerToBoolean, UserDefinedConversion for operator bool, etc.)
        // and OpaqueValueExpr (from GNU BinaryConditionalOperator `cond ?: fallback`).
        if (const auto* ove = dyn_cast<OpaqueValueExpr>(cond)) {
            refine_condition(ove->getSourceExpr(), branch_val, state, feasible);
            return;
        }
        if (const auto* imp = dyn_cast<ImplicitCastExpr>(cond)) {
            const CastKind ck = imp->getCastKind();
            if (ck == CK_LValueToRValue || ck == CK_NoOp || ck == CK_PointerToBoolean ||
                ck == CK_MemberPointerToBoolean || ck == CK_IntegralToBoolean ||
                ck == CK_UserDefinedConversion) {
                refine_condition(imp->getSubExpr(), branch_val, state, feasible);
                return;
            }
        }
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(cond)) {
            if (cast->getType()->isBooleanType()) {
                refine_condition(cast->getSubExpr(), branch_val, state, feasible);
                return;
            }
        }
        if (const auto* conv = dyn_cast<CXXMemberCallExpr>(cond)) {
            if (const auto* cd = dyn_cast_or_null<CXXConversionDecl>(conv->getMethodDecl())) {
                if (cd->getConversionType()->isBooleanType()) {
                    const Expr* obj = conv->getImplicitObjectArgument();
                    if (obj) obj = obj->IgnoreParenImpCasts();
                    if (obj && (is_smart_ptr_type(obj->getType()) ||
                                is_nullable_ptr_type(obj->getType()))) {
                        PointerKey key;
                        if (extract_pointer_key_raw(obj, state, key)) {
                            apply_key_refinement(key, branch_val, state, feasible);
                            return;
                        }
                    }
                }
            }
        }
        if (const auto* ewc = dyn_cast<ExprWithCleanups>(cond)) {
            refine_condition(ewc->getSubExpr(), branch_val, state, feasible);
            return;
        }
        if (const auto* rbo = dyn_cast<CXXRewrittenBinaryOperator>(cond)) {
            refine_condition(rbo->getSemanticForm(), branch_val, state, feasible);
            return;
        }

        // Logical NOT: !sub.
        if (const auto* uo = dyn_cast<UnaryOperator>(cond); uo && uo->getOpcode() == UO_LNot) {
            refine_condition(uo->getSubExpr(), !branch_val, state, feasible);
            return;
        }

        // Logical AND / OR.
        if (const auto* bo = dyn_cast<BinaryOperator>(cond)) {
            if (bo->getOpcode() == BO_LAnd) {
                if (branch_val) {
                    refine_condition(bo->getLHS(), true, state, feasible);
                    refine_condition(bo->getRHS(), true, state, feasible);
                }
                return;
            }
            if (bo->getOpcode() == BO_LOr) {
                if (!branch_val) {
                    refine_condition(bo->getLHS(), false, state, feasible);
                    refine_condition(bo->getRHS(), false, state, feasible);
                }
                return;
            }
            if (bo->getOpcode() == BO_EQ || bo->getOpcode() == BO_NE) {
                const bool is_ne = bo->getOpcode() == BO_NE;
                const Expr* lhs = bo->getLHS();
                const Expr* rhs = bo->getRHS();
                const Expr* ptr_side = nullptr;
                if (is_null_pointer_literal(context, rhs)) {
                    ptr_side = lhs;
                } else if (is_null_pointer_literal(context, lhs)) {
                    ptr_side = rhs;
                }
                if (ptr_side) {
                    // Handle `(p = expr) != nullptr`.
                    const Expr* peeled = strip_trivial_wrappers(ptr_side);
                    if (const auto* assign = dyn_cast_or_null<BinaryOperator>(peeled);
                        assign && assign->getOpcode() == BO_Assign) {
                        ptr_side = assign->getLHS();
                    }
                    PointerKey key;
                    if (extract_pointer_key_raw(ptr_side, state, key)) {
                        const bool is_nonnull = is_ne ? branch_val : !branch_val;
                        apply_key_refinement(key, is_nonnull, state, feasible);
                    }
                    return;
                }
                // `p == q` where one side is proven non-null -> on true branch, other is non-null.
                const bool eq_holds = is_ne ? !branch_val : branch_val;
                if (eq_holds) {
                    PointerKey lk, rk;
                    const bool has_lk = extract_pointer_key_raw(lhs, state, lk);
                    const bool has_rk = extract_pointer_key_raw(rhs, state, rk);
                    if (has_lk && classify_expr(rhs, state) == NullStatus::ProvenNonNull) {
                        apply_key_refinement(lk, true, state, feasible);
                    } else if (has_rk && classify_expr(lhs, state) == NullStatus::ProvenNonNull) {
                        apply_key_refinement(rk, true, state, feasible);
                    }
                }
                return;
            }
            // Assignment used directly as condition: `if ((p = get()))`.
            if (bo->getOpcode() == BO_Assign) {
                PointerKey key;
                if (extract_pointer_key_raw(bo->getLHS(), state, key)) {
                    apply_key_refinement(key, branch_val, state, feasible);
                }
                return;
            }
        }

        // Overloaded `unique_ptr == nullptr` / `unique_ptr != nullptr`.
        if (const auto* opcall = dyn_cast<CXXOperatorCallExpr>(cond)) {
            const OverloadedOperatorKind ok = opcall->getOperator();
            if ((ok == OO_EqualEqual || ok == OO_ExclaimEqual) && opcall->getNumArgs() == 2) {
                const bool is_ne = ok == OO_ExclaimEqual;
                const Expr* lhs = opcall->getArg(0);
                const Expr* rhs = opcall->getArg(1);
                const Expr* ptr_side = nullptr;
                if (is_null_pointer_literal(context, rhs))
                    ptr_side = lhs;
                else if (is_null_pointer_literal(context, lhs))
                    ptr_side = rhs;
                if (ptr_side) {
                    PointerKey key;
                    if (extract_pointer_key_raw(ptr_side, state, key)) {
                        const bool is_nonnull = is_ne ? branch_val : !branch_val;
                        apply_key_refinement(key, is_nonnull, state, feasible);
                        return;
                    }
                }
            }
            if (ok == OO_Exclaim && opcall->getNumArgs() == 1) {
                refine_condition(opcall->getArg(0), !branch_val, state, feasible);
                return;
            }
        }

        // Comma expression evaluates to its RHS.
        if (const auto* bo = dyn_cast<BinaryOperator>(cond); bo && bo->getOpcode() == BO_Comma) {
            refine_condition(bo->getRHS(), branch_val, state, feasible);
            return;
        }

        // Boolean literal.
        if (const auto* bl = dyn_cast<CXXBoolLiteralExpr>(cond)) {
            if (bl->getValue() != branch_val) feasible = false;
            return;
        }

        // Direct pointer / smart-pointer / nullable_ptr truthiness.
        if (is_trackable_ptr_type(cond->getType())) {
            PointerKey key;
            if (extract_pointer_key_raw(cond, state, key)) {
                apply_key_refinement(key, branch_val, state, feasible);
            }
        }
    }

    static void apply_key_refinement(const PointerKey& key,
                                     bool is_nonnull,
                                     FlowState& state,
                                     bool& feasible) {
        if (is_nonnull) {
            if (state.proven_null.count(key) != 0) {
                feasible = false;
                return;
            }
            state.proven_nonnull.insert(key);
            state.proven_null.erase(key);
            clean_dirty_nonnull_contract(state, key);
            // If `a->b` was evaluated to test non-nullness, every intermediate pointer prefix is
            // also non-null on this path.
            PointerKey prefix;
            prefix.root = key.root;
            if (prefix.root && prefix.root->getType().getNonReferenceType()->isPointerType()) {
                state.proven_nonnull.insert(prefix);
                state.proven_null.erase(prefix);
            }
            for (size_t i = 0; i + 1 < key.fields.size(); ++i) {
                prefix.fields.push_back(key.fields[i]);
                if (!key.fields[i] ||
                    key.fields[i]->getType().getNonReferenceType()->isPointerType()) {
                    state.proven_nonnull.insert(prefix);
                    state.proven_null.erase(prefix);
                }
            }
        } else {
            if (state.proven_nonnull.count(key) != 0) {
                feasible = false;
                return;
            }
            state.proven_null.insert(key);
            state.may_be_null.insert(key);
            state.proven_nonnull.erase(key);
        }
    }

    static std::string describe_expr(const Expr* expr, const FlowState& state) {
        const Expr* peeled = expr ? expr->IgnoreParenImpCasts() : nullptr;
        PointerKey key;
        if (extract_pointer_key_raw(peeled, state, key)) return "'" + key.describe() + "'";
        peeled = strip_trivial_wrappers(peeled);
        if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(peeled))
            return "'" + dre->getDecl()->getNameAsString() + "'";
        if (const auto* me = dyn_cast_or_null<MemberExpr>(peeled))
            return "'" + me->getMemberDecl()->getNameAsString() + "'";
        if (const auto* call = dyn_cast_or_null<CallExpr>(peeled)) {
            if (const FunctionDecl* fn = call->getDirectCallee(); fn && fn->getIdentifier())
                return "return value of '" + fn->getNameAsString() + "'";
        }
        return "pointer expression";
    }

    void check_nonnull_expr(const Expr* expr,
                            SourceRange diag_range,
                            const FlowState& state,
                            const std::string& action,
                            const PreMoveStatusMap* pre_move_status = nullptr) {
        if (!expr) return;
        std::string origin;
        const NullStatus st = classify_expr(expr, state, &origin, pre_move_status);
        if (st == NullStatus::ProvenNonNull) return;
        const std::string who = describe_expr(expr, state);
        if (st == NullStatus::ProvenNull) {
            report(diag_range, "definite null pointer " + action + " of " + who);
            return;
        }
        if (st == NullStatus::MayBeNull) {
            if (!origin.empty() && origin != "nullptr") {
                report(diag_range,
                       action + " of nullable pointer " + who + " (from '" + origin +
                           "') without null check");
            } else {
                report(diag_range,
                       action + " of pointer " + who + " that may be null on at least one path");
            }
            return;
        }
        report(diag_range,
               action + " of unchecked pointer " + who +
                   " (not proven non-null on all paths; add null check, SAFECPP_NONNULL, or "
                   "safecpp::non_null)");
    }

    // Transfer-function & sink-checking visitor for a single CFG statement.
    class AggInitElemCollector;
    class StmtFlow : public RecursiveASTVisitor<StmtFlow> {
        friend class NullSafetyVisitor;
        friend class AggInitElemCollector;
        NullSafetyVisitor& owner;
        const FunctionDecl* enclosing_fn;
        FlowState& state;
        bool diagnose;
        const llvm::DenseSet<const Stmt*>& cfg_stmts;
        const Stmt* root_stmt;
        PreMoveStatusMap& pre_move_ctor_status;
        const llvm::SmallPtrSetImpl<const UnaryOperator*>* typeid_exempt_derefs = nullptr;
        std::set<NonNullContractKey>* sub_exc_dirty = nullptr;
        const FlowState* active_agg_this = nullptr;
        llvm::DenseSet<const CXXDefaultArgExpr*> visited_default_args;

        std::set<PointerKey> expand_obj_aliases(const FlowState& st,
                                                const PointerKey& key,
                                                bool allow_escaped_fallback,
                                                bool include_escaped_suffix) const {
            return owner.expand_obj_aliases(st, key, allow_escaped_fallback,
                                            include_escaped_suffix);
        }

        void invalidate_ref_peers(FlowState& st,
                                  const PointerKey& written,
                                  const PointerKey* skip_key) const {
            owner.invalidate_ref_peers(st, written, skip_key);
        }

        void invalidate_key_and_aliases(FlowState& st,
                                        const PointerKey& key,
                                        const PointerKey* skip_key,
                                        bool allow_escaped_fallback) const {
            owner.invalidate_key_and_aliases(st, key, skip_key, allow_escaped_fallback);
        }

        void invalidate_descendants_and_aliases(FlowState& st,
                                                const PointerKey& obj_key,
                                                bool allow_escaped_fallback,
                                                bool mutable_only) const {
            owner.invalidate_descendants_and_aliases(st, obj_key, allow_escaped_fallback,
                                                     mutable_only);
        }

        void invalidate_mutable_globals(FlowState& st) const {
            owner.invalidate_mutable_globals(st);
        }

        void invalidate_all_escaped(FlowState& st) const { owner.invalidate_all_escaped(st); }

        void invalidate_advanced_pointer(const Expr* ptr_expr) {
            PointerKey key;
            if (!extract_pointer_key_raw(ptr_expr, state, key)) return;
            // Keep ProvenNonNull if it was proven non-null; always invalidate descendant
            // member-path proofs because the pointer now refers to a different object.
            if (state.proven_nonnull.count(key) == 0) {
                invalidate_key_and_descendants(state, key, false);
            } else {
                invalidate_strict_descendants(state, key, true);
            }
        }

        void record_obj_ptr_init_or_assign(const PointerKey& ptr_key,
                                           QualType ptr_ty,
                                           const Expr* rhs,
                                           bool is_reassign) {
            const QualType pt = extract_pointee_type(ptr_ty);
            if (pt.isNull() || !pt->isRecordType()) return;
            if (is_reassign) {
                state.obj_ptr_aliases.erase(ptr_key);
                state.unknown_obj_ptrs.erase(ptr_key);
            }
            if (!rhs) return;
            auto apply_pre_arg = [&](const Expr* e) -> bool {
                if (!e) return false;
                auto sit = state.pre_arg_targets.find(e);
                if (sit != state.pre_arg_targets.end() &&
                    (!sit->second.obj_targets.empty() || sit->second.obj_has_unknown)) {
                    state.obj_ptr_aliases[ptr_key].insert(sit->second.obj_targets.begin(),
                                                          sit->second.obj_targets.end());
                    if (sit->second.obj_has_unknown) state.unknown_obj_ptrs.insert(ptr_key);
                    return true;
                }
                return false;
            };
            if (apply_pre_arg(rhs)) return;
            if (is_null_pointer_literal(owner.context, rhs)) {
                state.unknown_obj_ptrs.erase(ptr_key);
                return;
            }
            const Expr* rstrip = strip_trivial_wrappers(rhs);
            if (apply_pre_arg(rstrip)) return;
            while (const auto* ctor = dyn_cast_or_null<CXXConstructExpr>(rstrip)) {
                if (!is_smart_ptr_type(ctor->getType()) &&
                    !is_non_null_wrapper_type(ctor->getType())) {
                    break;
                }
                if (ctor->getNumArgs() == 0) {
                    state.unknown_obj_ptrs.erase(ptr_key);
                    return;
                }
                const Expr* next_arg = is_shared_ptr_aliasing_ctor(owner.context, ctor)
                                           ? ctor->getArg(1)
                                           : ctor->getArg(0);
                if (isa<CXXDefaultArgExpr>(next_arg)) {
                    state.unknown_obj_ptrs.erase(ptr_key);
                    return;
                }
                if (apply_pre_arg(next_arg)) return;
                rstrip = unwrap_rvalue_ref_expr(next_arg);
                if (apply_pre_arg(rstrip)) return;
            }
            if (!rstrip) {
                state.unknown_obj_ptrs.insert(ptr_key);
                return;
            }
            while (const auto* cast = dyn_cast_or_null<CastExpr>(rstrip)) {
                const CastKind ck = cast->getCastKind();
                if (ck == CK_BitCast || ck == CK_NoOp || ck == CK_DerivedToBase ||
                    ck == CK_UncheckedDerivedToBase || ck == CK_BaseToDerived) {
                    rstrip = strip_trivial_wrappers(cast->getSubExpr());
                    continue;
                }
                break;
            }
            if (const auto* uo = dyn_cast_or_null<UnaryOperator>(rstrip);
                uo && uo->getOpcode() == UO_AddrOf) {
                const Expr* sub = strip_trivial_wrappers(uo->getSubExpr());
                if (!sub) {
                    state.unknown_obj_ptrs.insert(ptr_key);
                    return;
                }
                PointerKey target;
                bool has_target = false;
                if (const auto* deref = dyn_cast<UnaryOperator>(sub);
                    deref && deref->getOpcode() == UO_Deref) {
                    const Expr* dsub = strip_trivial_wrappers(deref->getSubExpr());
                    if (dsub && isa<CXXThisExpr>(dsub)) {
                        target.root = nullptr;
                        has_target = true;
                    } else if (extract_pointer_key_raw(dsub, state, target)) {
                        has_target = true;
                    }
                } else if (extract_pointer_key_raw(sub, state, target)) {
                    has_target = true;
                }
                if (has_target) {
                    // Purely local alias binding only updates `obj_ptr_aliases`; do not mark
                    // `target` escaped until an address/alias actually leaves local tracking
                    // (call/ctor arg, aggregate field, non-local/field/indirect store, or `&alias`).
                    state.obj_ptr_aliases[ptr_key].insert(target);
                    state.unknown_obj_ptrs.erase(ptr_key);
                } else {
                    state.unknown_obj_ptrs.insert(ptr_key);
                }
                return;
            }
            if (rstrip) {
                const QualType rpt = extract_pointee_type(rstrip->getType());
                if (!rpt.isNull() && rpt->isRecordType()) {
                    PointerKey rhs_key;
                    if (extract_pointer_key_raw(rstrip, state, rhs_key)) {
                        auto it = state.obj_ptr_aliases.find(rhs_key);
                        if (it != state.obj_ptr_aliases.end()) {
                            state.obj_ptr_aliases[ptr_key].insert(it->second.begin(),
                                                                  it->second.end());
                        } else if (!(rhs_key == ptr_key)) {
                            state.obj_ptr_aliases[ptr_key].insert(rhs_key);
                        }
                        if (state.unknown_obj_ptrs.count(rhs_key) != 0 ||
                            it == state.obj_ptr_aliases.end()) {
                            state.unknown_obj_ptrs.insert(ptr_key);
                        } else {
                            state.unknown_obj_ptrs.erase(ptr_key);
                        }
                        return;
                    }
                }
            }
            state.unknown_obj_ptrs.insert(ptr_key);
        }

        static QualType leaf_type_of_key(const PointerKey& k) {
            if (!k.fields.empty()) return k.fields.back() ? k.fields.back()->getType() : QualType{};
            if (k.root) return k.root->getType();
            return QualType{};
        }

        static bool is_pure_record_key(const PointerKey& k) {
            if (k.root == nullptr && k.fields.empty()) return true;
            const QualType ty = leaf_type_of_key(k);
            return !ty.isNull() && ty->isRecordType() && !is_trackable_ptr_type(ty) &&
                   !is_non_null_wrapper_type(ty);
        }

        static bool is_record_ptr_key(const PointerKey& k) {
            const QualType raw = leaf_type_of_key(k);
            if (raw.isNull()) return false;
            const QualType pt = extract_pointee_type(raw);
            return !pt.isNull() && pt->isRecordType();
        }

        static const Expr* unwrap_record_init_expr(const Expr* expr) {
            const Expr* e = expr;
            while (e) {
                e = e->IgnoreParens();
                if (const auto* ewc = dyn_cast<ExprWithCleanups>(e)) {
                    e = ewc->getSubExpr();
                    continue;
                }
                if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                    e = mte->getSubExpr();
                    continue;
                }
                if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(e)) {
                    e = bte->getSubExpr();
                    continue;
                }
                if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(e)) {
                    e = fce->getSubExpr();
                    continue;
                }
                if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
                    e = die->getExpr();
                    continue;
                }
                if (const auto* imp = dyn_cast<ImplicitCastExpr>(e);
                    imp && (imp->getCastKind() == CK_NoOp ||
                            imp->getCastKind() == CK_ConstructorConversion)) {
                    e = imp->getSubExpr();
                    continue;
                }
                if (const auto* ctor = dyn_cast<CXXConstructExpr>(e);
                    ctor && ctor->isElidable() && ctor->getNumArgs() == 1) {
                    e = ctor->getArg(0);
                    continue;
                }
                break;
            }
            return e;
        }

        void transfer_zero_init_record_statuses(const PointerKey& prefix,
                                                const RecordDecl* rd,
                                                unsigned depth) {
            if (!rd || !rd->isCompleteDefinition() || depth >= 4) return;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                if (!cxx_rd->hasDefinition() || cxx_rd->hasUserProvidedDefaultConstructor()) return;
            }
            for (const FieldDecl* fd : rd->fields()) {
                if (!fd || fd->isUnnamedBitField()) continue;
                PointerKey fk = prefix;
                fk.fields.push_back(fd);
                const QualType fty = fd->getType();
                if (fd->hasInClassInitializer()) {
                    const Expr* die = fd->getInClassInitializer();
                    if (is_trackable_ptr_type(fty)) {
                        set_key_status(
                            state, fk,
                            owner.classify_expr(die, state, nullptr, &pre_move_ctor_status));
                        if (!fty->isReferenceType()) {
                            record_obj_ptr_init_or_assign(fk, fty, die, /*is_reassign=*/false);
                        }
                    } else if (!fty->isReferenceType() && fty->isRecordType()) {
                        transfer_record_init_statuses(fk, die, depth + 1);
                    }
                } else if (!fty->isReferenceType() && is_trackable_ptr_type(fty)) {
                    set_key_status(state, fk, NullStatus::ProvenNull);
                } else if (!fty->isReferenceType() && fty->isRecordType()) {
                    transfer_zero_init_record_statuses(fk, fty->getAsRecordDecl(), depth + 1);
                }
                if (rd->isUnion()) break;
            }
        }

        void transfer_record_init_statuses(const PointerKey& prefix,
                                           const Expr* init_expr,
                                           unsigned depth) {
            if (!init_expr || depth >= 4) return;
            const Expr* e = unwrap_record_init_expr(init_expr);
            if (!e) return;
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
                if (ctor->requiresZeroInitialization() && ctor->getNumArgs() == 0 &&
                    ctor->getType()->isRecordType()) {
                    transfer_zero_init_record_statuses(prefix, ctor->getType()->getAsRecordDecl(),
                                                       depth);
                }
                return;
            }
            auto apply_field = [&](const FieldDecl* fd, const Expr* raw_elem) {
                const Expr* elem = raw_elem;
                const Expr* snap_elem = raw_elem;
                if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(elem)) {
                    elem = die->getExpr();
                }
                PointerKey fk = prefix;
                fk.fields.push_back(fd);
                const QualType fty = fd->getType();
                if (is_trackable_ptr_type(fty)) {
                    const bool has_die_snap =
                        snap_elem && isa<CXXDefaultInitExpr>(snap_elem) &&
                        (state.pre_expr_status.count(snap_elem) != 0 ||
                         pre_move_ctor_status.count(snap_elem) != 0);
                    const Expr* classify_src = has_die_snap ? snap_elem : elem;
                    const NullStatus st =
                        classify_src ? owner.classify_expr(classify_src, state, nullptr,
                                                           &pre_move_ctor_status)
                                     : NullStatus::ProvenNull;
                    set_key_status(state, fk, st);
                    if (elem && !fty->isReferenceType()) {
                        const bool has_die_alias =
                            snap_elem && isa<CXXDefaultInitExpr>(snap_elem) &&
                            state.pre_arg_targets.count(snap_elem) != 0;
                        record_obj_ptr_init_or_assign(fk, fty, has_die_alias ? snap_elem : elem,
                                                      /*is_reassign=*/false);
                    }
                } else if (!fty->isReferenceType() && fty->isRecordType() && elem) {
                    transfer_record_init_statuses(fk, elem, depth + 1);
                }
            };
#if LLVM_VERSION_MAJOR >= 16
            if (const auto* pl = dyn_cast<CXXParenListInitExpr>(e)) {
                const RecordDecl* rd = pl->getType()->getAsRecordDecl();
                if (!rd || !rd->isCompleteDefinition()) return;
                const auto init_exprs = pl->getInitExprs();
                unsigned idx = 0;
                if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                    idx = cxx_rd->getNumBases();
                }
                for (const FieldDecl* fd : rd->fields()) {
                    if (!fd || fd->isUnnamedBitField()) continue;
                    const Expr* elem = idx < init_exprs.size() ? init_exprs[idx++] : nullptr;
                    apply_field(fd, elem);
                }
                return;
            }
#endif
            const auto* ile = dyn_cast<InitListExpr>(e);
            if (!ile) return;
            const InitListExpr* sem = ile->getSemanticForm() ? ile->getSemanticForm() : ile;
            if (!sem) return;
            const RecordDecl* rd = sem->getType()->getAsRecordDecl();
            if (!rd || !rd->isCompleteDefinition()) return;
            if (rd->isUnion()) {
                const FieldDecl* active = sem->getInitializedFieldInUnion();
                if (!active) return;
                const Expr* elem = sem->getNumInits() > 0 ? sem->getInit(0) : nullptr;
                apply_field(active, elem);
                return;
            }
            unsigned idx = 0;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                idx = cxx_rd->getNumBases();
            }
            for (const FieldDecl* fd : rd->fields()) {
                if (!fd || fd->isUnnamedBitField()) continue;
                const Expr* elem = idx < sem->getNumInits() ? sem->getInit(idx++) : nullptr;
                apply_field(fd, elem);
            }
        }

        void union_obj_ptr_aliases_from_rhs(const PointerKey& ptr_key,
                                            QualType ptr_ty,
                                            const Expr* rhs) {
            const QualType pt = extract_pointee_type(ptr_ty);
            if (pt.isNull() || !pt->isRecordType()) return;
            if (!rhs || is_null_pointer_literal(owner.context, rhs)) return;
            llvm::SmallVector<const Expr*, 4> branches;
            collect_ptr_expr_branches(rhs, branches);
            if (branches.empty()) {
                state.unknown_obj_ptrs.insert(ptr_key);
                return;
            }
            for (const Expr* rstrip : branches) {
                if (const auto* uo = dyn_cast_or_null<UnaryOperator>(rstrip);
                    uo && uo->getOpcode() == UO_AddrOf) {
                    const Expr* sub = strip_trivial_wrappers(uo->getSubExpr());
                    if (!sub) {
                        state.unknown_obj_ptrs.insert(ptr_key);
                        continue;
                    }
                    if (const auto* deref = dyn_cast<UnaryOperator>(sub);
                        deref && deref->getOpcode() == UO_Deref) {
                        const Expr* dsub = strip_trivial_wrappers(deref->getSubExpr());
                        if (dsub && isa<CXXThisExpr>(dsub)) {
                            PointerKey this_key;
                            this_key.root = nullptr;
                            state.obj_ptr_aliases[ptr_key].insert(this_key);
                            continue;
                        }
                        sub = dsub;
                    }
                    std::set<PointerKey> targets;
                    bool has_unknown = false;
                    collect_ref_target_keys(sub, state, targets, has_unknown);
                    for (const auto& t : targets) state.obj_ptr_aliases[ptr_key].insert(t);
                    if (has_unknown || targets.empty()) state.unknown_obj_ptrs.insert(ptr_key);
                    continue;
                }
                if (rstrip && rstrip->getType()->isPointerType() &&
                    rstrip->getType()->getPointeeType()->isRecordType()) {
                    std::set<PointerKey> rkeys;
                    bool has_unknown = false;
                    collect_ref_target_keys(rstrip, state, rkeys, has_unknown);
                    for (const auto& rhs_key : rkeys) {
                        auto it = state.obj_ptr_aliases.find(rhs_key);
                        if (it != state.obj_ptr_aliases.end()) {
                            state.obj_ptr_aliases[ptr_key].insert(it->second.begin(),
                                                                  it->second.end());
                        } else if (!(rhs_key == ptr_key)) {
                            state.obj_ptr_aliases[ptr_key].insert(rhs_key);
                        }
                        if (state.unknown_obj_ptrs.count(rhs_key) != 0 ||
                            it == state.obj_ptr_aliases.end()) {
                            state.unknown_obj_ptrs.insert(ptr_key);
                        }
                    }
                    if (has_unknown || rkeys.empty()) state.unknown_obj_ptrs.insert(ptr_key);
                    continue;
                }
                state.unknown_obj_ptrs.insert(ptr_key);
            }
        }

        void invalidate_assigned_object(const Expr* lhs) {
            if (!lhs) return;
            lhs = strip_lvalue_wrappers(lhs);
            if (!lhs) return;
            if (const auto* deref = dyn_cast<UnaryOperator>(lhs);
                deref && deref->getOpcode() == UO_Deref) {
                const Expr* sub = strip_trivial_wrappers(deref->getSubExpr());
                PointerKey ptr_key;
                if (sub && isa<CXXThisExpr>(sub)) {
                    ptr_key.root = nullptr;
                    invalidate_descendants_and_aliases(state, ptr_key, /*allow_escaped_fallback=*/true,
                                                       /*mutable_only=*/false);
                } else if (extract_pointer_key_raw(sub, state, ptr_key)) {
                    invalidate_descendants_and_aliases(state, ptr_key, /*allow_escaped_fallback=*/true,
                                                       /*mutable_only=*/false);
                }
                return;
            }
            if (const auto* op_deref = dyn_cast<CXXOperatorCallExpr>(lhs);
                op_deref && op_deref->getOperator() == OO_Star && op_deref->getNumArgs() == 1) {
                PointerKey ptr_key;
                // Strip derived-to-base casts (e.g. libstdc++ std::shared_ptr ->
                // std::__shared_ptr_access).
                if (extract_pointer_key_raw(op_deref->getArg(0)->IgnoreParenImpCasts(), state,
                                            ptr_key)) {
                    invalidate_descendants_and_aliases(state, ptr_key, /*allow_escaped_fallback=*/true,
                                                       /*mutable_only=*/false);
                }
                return;
            }
            const Expr* sub_base = nullptr;
            const Expr* sub_idx = nullptr;
            if (extract_ptr_subscript(lhs, sub_base, sub_idx)) {
                const FlowState::ArgAliasSnapshot* pre_obj_snap = nullptr;
                if (auto sit = state.pre_arg_targets.find(sub_base);
                    sit != state.pre_arg_targets.end()) {
                    pre_obj_snap = &sit->second;
                } else if (const Expr* stripped = strip_trivial_wrappers(sub_base);
                           stripped && stripped != sub_base) {
                    if (auto sit = state.pre_arg_targets.find(stripped);
                        sit != state.pre_arg_targets.end()) {
                        pre_obj_snap = &sit->second;
                    }
                }
                bool need_fallback = false;
                if (pre_obj_snap &&
                    (!pre_obj_snap->obj_targets.empty() || pre_obj_snap->obj_has_unknown)) {
                    for (const auto& target : pre_obj_snap->obj_targets) {
                        invalidate_descendants_and_aliases(state, target,
                                                           /*allow_escaped_fallback=*/true,
                                                           /*mutable_only=*/false);
                    }
                    need_fallback =
                        pre_obj_snap->obj_has_unknown || !is_literal_zero_index(sub_idx);
                } else {
                    PointerKey ptr_key;
                    const bool found = extract_pointer_key_raw(sub_base, state, ptr_key);
                    if (found) {
                        invalidate_descendants_and_aliases(state, ptr_key,
                                                           /*allow_escaped_fallback=*/true,
                                                           /*mutable_only=*/false);
                    }
                    need_fallback = !found || !is_literal_zero_index(sub_idx);
                }
                if (need_fallback) {
                    const std::set<PointerKey> esc_objs = state.escaped_obj_keys;
                    for (const auto& esc : esc_objs) {
                        invalidate_descendants_and_aliases(state, esc,
                                                           /*allow_escaped_fallback=*/false,
                                                           /*mutable_only=*/false);
                    }
                    const std::set<PointerKey> unk_objs = state.unknown_obj_ptrs;
                    for (const auto& obj : unk_objs) {
                        invalidate_descendants_and_aliases(state, obj,
                                                           /*allow_escaped_fallback=*/false,
                                                           /*mutable_only=*/false);
                    }
                    invalidate_mutable_globals(state);
                }
                return;
            }
            PointerKey lk;
            if (extract_pointer_key_raw(lhs, state, lk)) {
                invalidate_descendants_and_aliases(state, lk, has_arrow_or_deref(lhs),
                                                   /*mutable_only=*/false);
            } else if (is_cond_or_subscript_lvalue(lhs)) {
                std::set<PointerKey> targets;
                bool has_unknown = false;
                collect_ref_target_keys(lhs, state, targets, has_unknown);
                for (const auto& t : targets) {
                    invalidate_descendants_and_aliases(state, t, has_arrow_or_deref(lhs),
                                                       /*mutable_only=*/false);
                }
                if (has_unknown) {
                    const std::set<PointerKey> esc_objs = state.escaped_obj_keys;
                    for (const auto& esc : esc_objs) {
                        invalidate_descendants_and_aliases(state, esc,
                                                           /*allow_escaped_fallback=*/false,
                                                           /*mutable_only=*/false);
                    }
                    const std::set<PointerKey> unk_objs = state.unknown_obj_ptrs;
                    for (const auto& obj : unk_objs) {
                        invalidate_descendants_and_aliases(state, obj,
                                                           /*allow_escaped_fallback=*/false,
                                                           /*mutable_only=*/false);
                    }
                    invalidate_mutable_globals(state);
                }
            }
        }

        void record_escape_of_addr(const Expr* addr_operand) {
            PointerKey key;
            if (extract_pointer_key_raw(addr_operand, state, key)) {
                state.escaped_keys.insert(key);
                invalidate_key_and_descendants(state, key, true);
            }
        }

    public:
        void collect_receiver_targets(const Expr* recv_expr,
                                      bool default_arrow,
                                      llvm::SmallVectorImpl<std::pair<PointerKey, bool>>& out,
                                      bool& has_unknown) {
            if (!recv_expr) {
                has_unknown = true;
                return;
            }
            const Expr* base = strip_trivial_wrappers(recv_expr);
            while (base) {
                if (const auto* op = dyn_cast<CXXOperatorCallExpr>(base);
                    op && op->getNumArgs() == 1 &&
                    (op->getOperator() == OO_Arrow || op->getOperator() == OO_Star)) {
                    const Expr* inner = op->getArg(0)->IgnoreParenImpCasts();
                    if (inner && (is_smart_ptr_type(inner->getType()) ||
                                  is_non_null_wrapper_type(inner->getType()))) {
                        base = strip_trivial_wrappers(inner);
                        if (op->getOperator() == OO_Arrow || op->getType()->isRecordType()) {
                            default_arrow = true;
                        }
                        continue;
                    }
                }
                if (const auto* uo = dyn_cast<UnaryOperator>(base);
                    uo && (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref)) {
                    base = strip_trivial_wrappers(uo->getSubExpr());
                    default_arrow = true;
                    continue;
                }
                break;
            }
            if (!base) {
                has_unknown = true;
                return;
            }
            llvm::SmallVector<const Expr*, 4> branches;
            collect_ptr_expr_branches(base, branches);
            if (branches.empty()) {
                has_unknown = true;
                return;
            }
            for (const Expr* b : branches) {
                b = strip_trivial_wrappers(b);
                if (!b) {
                    has_unknown = true;
                    continue;
                }
                bool is_arrow = default_arrow || has_arrow_or_deref(b);
                while (const auto* uo = dyn_cast_or_null<UnaryOperator>(b)) {
                    if (uo->getOpcode() != UO_AddrOf && uo->getOpcode() != UO_Deref) break;
                    b = strip_trivial_wrappers(uo->getSubExpr());
                    is_arrow = true;
                }
                if (!b) {
                    has_unknown = true;
                    continue;
                }
                if (isa<CXXThisExpr>(b)) {
                    out.push_back({PointerKey{}, is_arrow});
                    continue;
                }
                PointerKey k;
                if (extract_pointer_key_raw(b, state, k)) {
                    out.push_back({std::move(k), is_arrow});
                } else {
                    std::set<PointerKey> keys;
                    collect_ref_target_keys(b, state, keys, has_unknown);
                    if (keys.empty()) has_unknown = true;
                    for (const auto& rk : keys) out.push_back({rk, is_arrow});
                }
            }
        }

        void invalidate_unknown_obj_receiver(bool is_const_method) {
            const std::set<PointerKey> esc_objs = state.escaped_obj_keys;
            for (const PointerKey& k : esc_objs) {
                invalidate_descendants_and_aliases(state, k, /*allow_escaped_fallback=*/false,
                                                   /*mutable_only=*/is_const_method);
            }
            if (is_const_method) {
                const std::set<PointerKey> const_esc_objs = state.const_escaped_obj_keys;
                for (const PointerKey& k : const_esc_objs) {
                    invalidate_descendants_and_aliases(state, k, /*allow_escaped_fallback=*/false,
                                                       /*mutable_only=*/true);
                }
            } else {
                invalidate_mutable_globals(state);
                invalidate_all_deref_keys(state, nullptr);
            }
        }

        void invalidate_call_escapes(const CallExpr* call) {
            const FunctionDecl* callee = call->getDirectCallee();
            // Const member calls do not invalidate receiver fields (except mutable fields);
            // non-const member calls invalidate all tracked member fields on receiver.
            if (const auto* mc = dyn_cast<CXXMemberCallExpr>(call)) {
                const CXXMethodDecl* md = mc->getMethodDecl();
                const Expr* obj = mc->getImplicitObjectArgument();
                if (obj) obj = obj->IgnoreParenImpCasts();
                if (obj) {
                    llvm::SmallVector<std::pair<PointerKey, bool>, 4> recv_targets;
                    bool has_unknown = false;
                    const FlowState::ReceiverTargetSnapshot* pre_recv = nullptr;
                    if (auto sit = state.pre_receiver_targets.find(mc);
                        sit != state.pre_receiver_targets.end()) {
                        pre_recv = &sit->second;
                        for (const auto& rt : pre_recv->reset_targets) recv_targets.push_back(rt);
                        has_unknown = pre_recv->has_unknown;
                    } else {
                        collect_receiver_targets(obj, is_member_call_arrow(mc), recv_targets,
                                                 has_unknown);
                    }
                    auto invalidate_ptr_target = [&](const PointerKey& k, bool is_arrow,
                                                     const PointerKey* skip) {
                        if (is_pure_record_key(k)) {
                            invalidate_descendants_and_aliases(state, k, is_arrow,
                                                               /*mutable_only=*/false);
                        } else if (!k.fields.empty()) {
                            invalidate_key_and_aliases(state, k, skip, is_arrow);
                        } else {
                            if (!skip || !(k == *skip)) invalidate_key_and_descendants(state, k, true);
                            invalidate_ref_peers(state, k, skip);
                        }
                    };
                    if (!recv_targets.empty() || has_unknown) {
                        // Smart pointer mutations: reset() / release() / swap().
                        if (md && is_smart_ptr_type(obj->getType()) && md->getIdentifier()) {
                            auto record_ptr_slot_assign = [&](const PointerKey& k, QualType ptr_ty,
                                                              const Expr* rhs, bool is_reassign) {
                                if (!k.root || !k.fields.empty()) return;
                                QualType elem;
                                if (is_smart_ptr_type(ptr_ty)) {
                                    if (const auto* rec = ptr_ty.getNonReferenceType()
                                                              .getCanonicalType()
                                                              .getUnqualifiedType()
                                                              ->getAsCXXRecordDecl()) {
                                        if (const auto* cts =
                                                dyn_cast<ClassTemplateSpecializationDecl>(rec)) {
                                            const auto& targs = cts->getTemplateArgs();
                                            if (targs.size() >= 1 &&
                                                targs[0].getKind() == TemplateArgument::Type) {
                                                elem = targs[0].getAsType();
                                            }
                                        }
                                    }
                                } else {
                                    elem = extract_pointee_type(ptr_ty);
                                }
                                if (elem.isNull() || !elem->isPointerType()) return;
                                if (is_reassign) {
                                    state.ptr_slot_aliases.erase(k.root);
                                    state.unknown_ptr_slots.erase(k.root);
                                }
                                if (!rhs || is_null_pointer_literal(owner.context, rhs)) return;
                                const Expr* rstrip = strip_trivial_wrappers(rhs);
                                if (const auto* uo = dyn_cast_or_null<UnaryOperator>(rstrip);
                                    uo && uo->getOpcode() == UO_AddrOf) {
                                    PointerKey tgt;
                                    if (extract_pointer_key_raw(uo->getSubExpr(), state, tgt)) {
                                        state.ptr_slot_aliases[k.root].insert(tgt);
                                        state.escaped_keys.insert(tgt);
                                        if (is_reassign) state.unknown_ptr_slots.erase(k.root);
                                    } else {
                                        state.unknown_ptr_slots.insert(k.root);
                                    }
                                } else {
                                    PointerKey rhs_key;
                                    if (extract_pointer_key_raw(rhs, state, rhs_key) &&
                                        rhs_key.root && rhs_key.fields.empty()) {
                                        auto sit = state.ptr_slot_aliases.find(rhs_key.root);
                                        if (sit != state.ptr_slot_aliases.end()) {
                                            state.ptr_slot_aliases[k.root].insert(
                                                sit->second.begin(), sit->second.end());
                                        }
                                        if (sit == state.ptr_slot_aliases.end() ||
                                            state.unknown_ptr_slots.count(rhs_key.root) != 0) {
                                            state.unknown_ptr_slots.insert(k.root);
                                        }
                                    } else {
                                        state.unknown_ptr_slots.insert(k.root);
                                    }
                                }
                            };
                            auto clear_ptr_aliases = [&](const PointerKey& k) {
                                state.obj_ptr_aliases.erase(k);
                                state.unknown_obj_ptrs.erase(k);
                                if (k.root && k.fields.empty()) {
                                    state.ptr_slot_aliases.erase(k.root);
                                    state.unknown_ptr_slots.erase(k.root);
                                }
                            };
                            auto may_be_clobbered_by_call = [&](const PointerKey& k) {
                                return state.escaped_keys.count(k) != 0 || !k.fields.empty() ||
                                       (k.root && k.root->getType()->isReferenceType()) ||
                                       (k.root && k.root->hasGlobalStorage() &&
                                        !k.root->getType().isConstQualified());
                            };
                            auto is_ptr_slot_smart_ptr = [&](QualType ptr_ty) {
                                if (!is_smart_ptr_type(ptr_ty)) return false;
                                if (const auto* rec = ptr_ty.getNonReferenceType()
                                                          .getCanonicalType()
                                                          .getUnqualifiedType()
                                                          ->getAsCXXRecordDecl()) {
                                    if (const auto* cts =
                                            dyn_cast<ClassTemplateSpecializationDecl>(rec)) {
                                        const auto& targs = cts->getTemplateArgs();
                                        if (targs.size() >= 1 &&
                                            targs[0].getKind() == TemplateArgument::Type) {
                                            return targs[0].getAsType()->isPointerType();
                                        }
                                    }
                                }
                                return false;
                            };
                            const llvm::StringRef mname = md->getName();
                            if (mname == "reset") {
                                const bool has_reset_arg =
                                    call->getNumArgs() >= 1 &&
                                    !isa<CXXDefaultArgExpr>(call->getArg(0));
                                const Expr* reset_arg = has_reset_arg ? call->getArg(0) : nullptr;
                                const QualType obj_ty = obj->getType();
                                const NullStatus new_st =
                                    !has_reset_arg ? NullStatus::ProvenNull
                                                   : owner.classify_expr(reset_arg, state, nullptr,
                                                                         &pre_move_ctor_status);
                                invalidate_all_escaped(state);
                                if (!has_unknown && recv_targets.size() == 1) {
                                    const PointerKey& recv_key = recv_targets[0].first;
                                    const bool is_arrow = recv_targets[0].second;
                                    const bool recv_clobbered = may_be_clobbered_by_call(recv_key);
                                    const NullStatus eff_st =
                                        recv_clobbered ? NullStatus::MayBeNull : new_st;
                                    set_key_status(state, recv_key, eff_st);
                                    if (eff_st != NullStatus::ProvenNonNull &&
                                        is_persistent_nonnull_key(recv_key)) {
                                        state.dirty_nonnull_contracts.insert(
                                            {recv_key, false, false});
                                    }
                                    invalidate_ptr_target(recv_key, is_arrow, &recv_key);
                                    owner.redirty_obj_nonnull_contracts_with_aliases(
                                        state, recv_key, has_unknown);
                                    if (has_reset_arg) {
                                        std::set<NonNullContractKey> rkeys;
                                        owner.collect_expr_nonnull_contracts(
                                            reset_arg, QualType{}, state, rkeys, 0);
                                        if (!rkeys.empty()) {
                                            state.obj_nonnull_contracts[recv_key].insert(
                                                rkeys.begin(), rkeys.end());
                                        }
                                        if (recv_clobbered) {
                                            record_ptr_rhs_escape(reset_arg, obj_ty);
                                        }
                                        record_obj_ptr_init_or_assign(
                                            recv_key, obj_ty, reset_arg,
                                            /*is_reassign=*/!recv_clobbered);
                                        record_ptr_slot_assign(recv_key, obj_ty, reset_arg,
                                                               /*is_reassign=*/!recv_clobbered);
                                        if (recv_clobbered) {
                                            const QualType pt = extract_pointee_type(obj_ty);
                                            if (!pt.isNull() && pt->isRecordType()) {
                                                state.unknown_obj_ptrs.insert(recv_key);
                                            }
                                            if (recv_key.root && recv_key.fields.empty() &&
                                                is_ptr_slot_smart_ptr(obj_ty)) {
                                                state.unknown_ptr_slots.insert(recv_key.root);
                                            }
                                        }
                                    } else if (!recv_clobbered) {
                                        clear_ptr_aliases(recv_key);
                                    }
                                } else {
                                    std::set<NonNullContractKey> rkeys;
                                    if (has_reset_arg) {
                                        owner.collect_expr_nonnull_contracts(
                                            reset_arg, QualType{}, state, rkeys, 0);
                                    }
                                    for (const auto& rt : recv_targets) {
                                        owner.redirty_obj_nonnull_contracts_with_aliases(
                                            state, rt.first, has_unknown);
                                        if (!rkeys.empty()) {
                                            state.obj_nonnull_contracts[rt.first].insert(
                                                rkeys.begin(), rkeys.end());
                                        }
                                        invalidate_ptr_target(rt.first, rt.second, nullptr);
                                        if (has_reset_arg) {
                                            union_obj_ptr_aliases_from_rhs(rt.first, obj_ty,
                                                                           reset_arg);
                                            record_ptr_slot_assign(rt.first, obj_ty, reset_arg,
                                                                   /*is_reassign=*/false);
                                        }
                                    }
                                }
                                return;
                            }
                            if (mname == "release") {
                                if (!has_unknown && recv_targets.size() == 1) {
                                    const PointerKey& recv_key = recv_targets[0].first;
                                    const bool is_arrow = recv_targets[0].second;
                                    const NullStatus rel_st = owner.classify_expr(
                                        obj, state, nullptr, &pre_move_ctor_status);
                                    state.pre_expr_status[mc] = rel_st;
                                    pre_move_ctor_status.erase(mc);
                                    pre_move_ctor_status[mc] = rel_st;
                                    set_key_status(state, recv_key, NullStatus::ProvenNull);
                                    if (is_persistent_nonnull_key(recv_key)) {
                                        state.dirty_nonnull_contracts.insert(
                                            {recv_key, false, false});
                                    }
                                    invalidate_ptr_target(recv_key, is_arrow, &recv_key);
                                    clear_ptr_aliases(recv_key);
                                } else {
                                    if (has_unknown) invalidate_all_escaped(state);
                                    for (const auto& rt : recv_targets) {
                                        invalidate_ptr_target(rt.first, rt.second, nullptr);
                                    }
                                }
                                return;
                            }
                            if (mname == "swap" && call->getNumArgs() == 1) {
                                llvm::SmallVector<std::pair<PointerKey, bool>, 4> other_targets;
                                bool other_unknown = false;
                                collect_receiver_targets(call->getArg(0),
                                                         has_arrow_or_deref(call->getArg(0)),
                                                         other_targets, other_unknown);
                                struct SavedAliasInfo {
                                    std::set<PointerKey> obj_aliases;
                                    bool obj_unknown = false;
                                    std::set<PointerKey> slot_aliases;
                                    bool slot_unknown = false;
                                };
                                auto save_targets =
                                    [&](const llvm::SmallVectorImpl<std::pair<PointerKey, bool>>&
                                            targets,
                                        bool unk) {
                                        SavedAliasInfo info;
                                        info.obj_unknown = unk;
                                        info.slot_unknown = unk;
                                        for (const auto& t : targets) {
                                            if (auto oit = state.obj_ptr_aliases.find(t.first);
                                                oit != state.obj_ptr_aliases.end()) {
                                                info.obj_aliases.insert(oit->second.begin(),
                                                                        oit->second.end());
                                            }
                                            if (state.unknown_obj_ptrs.count(t.first) != 0) {
                                                info.obj_unknown = true;
                                            }
                                            if (t.first.root && t.first.fields.empty()) {
                                                if (auto sit = state.ptr_slot_aliases.find(
                                                        t.first.root);
                                                    sit != state.ptr_slot_aliases.end()) {
                                                    info.slot_aliases.insert(sit->second.begin(),
                                                                             sit->second.end());
                                                }
                                                if (state.unknown_ptr_slots.count(t.first.root) !=
                                                    0) {
                                                    info.slot_unknown = true;
                                                }
                                            }
                                        }
                                        return info;
                                    };
                                const SavedAliasInfo recv_saved =
                                    save_targets(recv_targets, has_unknown);
                                const SavedAliasInfo other_saved =
                                    save_targets(other_targets, other_unknown);
                                invalidate_all_escaped(state);
                                std::set<NonNullContractKey> recv_ckeys;
                                std::set<NonNullContractKey> other_ckeys;
                                for (const auto& rt : recv_targets) {
                                    owner.collect_obj_nonnull_contracts_for_key(state, rt.first,
                                                                                recv_ckeys);
                                    owner.redirty_obj_nonnull_contracts_with_aliases(
                                        state, rt.first, has_unknown);
                                    invalidate_ptr_target(rt.first, rt.second, nullptr);
                                    if (is_persistent_nonnull_key(rt.first)) {
                                        state.dirty_nonnull_contracts.insert(
                                            {rt.first, false, false});
                                    }
                                }
                                for (const auto& ot : other_targets) {
                                    owner.collect_obj_nonnull_contracts_for_key(state, ot.first,
                                                                                other_ckeys);
                                    owner.redirty_obj_nonnull_contracts_with_aliases(
                                        state, ot.first, other_unknown);
                                    invalidate_ptr_target(ot.first, ot.second, nullptr);
                                    if (is_persistent_nonnull_key(ot.first)) {
                                        state.dirty_nonnull_contracts.insert(
                                            {ot.first, false, false});
                                    }
                                }
                                if (!other_ckeys.empty()) {
                                    for (const auto& rt : recv_targets) {
                                        state.obj_nonnull_contracts[rt.first].insert(
                                            other_ckeys.begin(), other_ckeys.end());
                                    }
                                }
                                if (!recv_ckeys.empty()) {
                                    for (const auto& ot : other_targets) {
                                        state.obj_nonnull_contracts[ot.first].insert(
                                            recv_ckeys.begin(), recv_ckeys.end());
                                    }
                                }
                                auto apply_saved = [&](const PointerKey& k,
                                                       const SavedAliasInfo& info,
                                                       bool is_exact) {
                                    if (is_exact) {
                                        clear_ptr_aliases(k);
                                    }
                                    if (!info.obj_aliases.empty()) {
                                        state.obj_ptr_aliases[k].insert(info.obj_aliases.begin(),
                                                                        info.obj_aliases.end());
                                    }
                                    if (info.obj_unknown) {
                                        state.unknown_obj_ptrs.insert(k);
                                    }
                                    if (k.root && k.fields.empty()) {
                                        if (!info.slot_aliases.empty()) {
                                            state.ptr_slot_aliases[k.root].insert(
                                                info.slot_aliases.begin(),
                                                info.slot_aliases.end());
                                        }
                                        if (info.slot_unknown) {
                                            state.unknown_ptr_slots.insert(k.root);
                                        }
                                    }
                                };
                                if (!has_unknown && !other_unknown && recv_targets.size() == 1 &&
                                    other_targets.size() == 1 &&
                                    !may_be_clobbered_by_call(recv_targets[0].first) &&
                                    !may_be_clobbered_by_call(other_targets[0].first)) {
                                    apply_saved(recv_targets[0].first, other_saved, true);
                                    apply_saved(other_targets[0].first, recv_saved, true);
                                } else {
                                    for (const auto& rt : recv_targets) {
                                        apply_saved(rt.first, other_saved, false);
                                    }
                                    for (const auto& ot : other_targets) {
                                        apply_saved(ot.first, recv_saved, false);
                                    }
                                }
                                return;
                            }
                        }
                        // nullable_ptr::reset().
                        if (md && is_nullable_ptr_type(obj->getType()) && md->getIdentifier() &&
                            md->getName() == "reset") {
                            if (!has_unknown && recv_targets.size() == 1) {
                                const PointerKey& recv_key = recv_targets[0].first;
                                const bool is_arrow = recv_targets[0].second;
                                set_key_status(state, recv_key, NullStatus::ProvenNull);
                                invalidate_ptr_target(recv_key, is_arrow, &recv_key);
                                state.obj_ptr_aliases.erase(recv_key);
                                state.unknown_obj_ptrs.erase(recv_key);
                                if (recv_key.root && recv_key.fields.empty()) {
                                    state.ptr_slot_aliases.erase(recv_key.root);
                                    state.unknown_ptr_slots.erase(recv_key.root);
                                }
                            } else {
                                if (has_unknown) invalidate_all_escaped(state);
                                for (const auto& rt : recv_targets) {
                                    invalidate_ptr_target(rt.first, rt.second, nullptr);
                                }
                            }
                            return;
                        }
                        if (!is_known_pure_observer_call(call, md)) {
                            bool is_const_method = false;
                            if (md) {
                                is_const_method = md->isConst();
                            } else if (const FunctionProtoType* proto = extract_callee_proto(mc)) {
                                is_const_method = proto->isConst();
                            }
                            std::set<NonNullContractKey> arg_ckeys;
                            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                                const QualType pty =
                                    (md && i < md->getNumParams()) ? md->getParamDecl(i)->getType()
                                                                   : QualType{};
                                if (is_mutable_alias_holder_type(pty) ||
                                    (pty.isNull() &&
                                     is_mutable_alias_holder_type(call->getArg(i)->getType()))) {
                                    owner.collect_expr_nonnull_contracts(call->getArg(i), pty,
                                                                         state, arg_ckeys, 0);
                                }
                            }
                            if (pre_recv) {
                                for (const auto& dk : pre_recv->direct_keys) {
                                    owner.redirty_obj_nonnull_contracts_for_key(state, dk.first);
                                    if (!arg_ckeys.empty()) {
                                        state.obj_nonnull_contracts[dk.first].insert(
                                            arg_ckeys.begin(), arg_ckeys.end());
                                    }
                                    if (!is_const_method) {
                                        if (dk.second || has_deref_step(dk.first) ||
                                            state.escaped_obj_keys.count(
                                                PointerKey{dk.first.root, {}}) != 0 ||
                                            (dk.first.root &&
                                             (dk.first.root->hasGlobalStorage() ||
                                              dk.first.root->getType()->isReferenceType()))) {
                                            invalidate_all_deref_keys(state, nullptr);
                                        }
                                        invalidate_overlapping_union_members(state, dk.first);
                                        invalidate_strict_descendants(state, dk.first, true);
                                    } else {
                                        invalidate_mutable_descendants(state, dk.first);
                                    }
                                }
                                for (const auto& ok : pre_recv->obj_targets) {
                                    owner.redirty_obj_nonnull_contracts_for_key(state, ok.first);
                                    if (!arg_ckeys.empty()) {
                                        state.obj_nonnull_contracts[ok.first].insert(
                                            arg_ckeys.begin(), arg_ckeys.end());
                                    }
                                    invalidate_descendants_and_aliases(
                                        state, ok.first, ok.second,
                                        /*mutable_only=*/is_const_method);
                                }
                                if (pre_recv->has_unknown || pre_recv->obj_has_unknown) {
                                    for (const PointerKey& ek : state.escaped_obj_keys) {
                                        owner.redirty_obj_nonnull_contracts_for_key(state, ek);
                                    }
                                    invalidate_unknown_obj_receiver(is_const_method);
                                }
                            } else {
                                for (const auto& rt : recv_targets) {
                                    owner.redirty_obj_nonnull_contracts_with_aliases(
                                        state, rt.first, rt.second);
                                    if (!arg_ckeys.empty()) {
                                        state.obj_nonnull_contracts[rt.first].insert(
                                            arg_ckeys.begin(), arg_ckeys.end());
                                    }
                                    invalidate_descendants_and_aliases(
                                        state, rt.first, rt.second,
                                        /*mutable_only=*/is_const_method);
                                }
                                if (has_unknown) {
                                    for (const PointerKey& ek : state.escaped_obj_keys) {
                                        owner.redirty_obj_nonnull_contracts_for_key(state, ek);
                                    }
                                    invalidate_unknown_obj_receiver(is_const_method);
                                }
                            }
                        }
                    }
                }
            }

            // Calling a closure variable (or ref/ptr/conditional alias) or immediately invoked
            // lambda invalidates captured pointer / record / `this` keys.
            if (const auto* opcall = dyn_cast<CXXOperatorCallExpr>(call);
                opcall && opcall->getOperator() == OO_Call && opcall->getNumArgs() >= 1) {
                invalidate_closure_expr_captures(opcall->getArg(0), /*also_escape=*/false);
            }

            // Non-static member operator calls (e.g. operator(), operator[], operator+) also
            // receive an implicit `*this` in arg(0).
            if (const auto* opcall = dyn_cast<CXXOperatorCallExpr>(call)) {
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                    md && !md->isStatic() && opcall->getNumArgs() >= 1 &&
                    !is_known_pure_observer_call(call, md)) {
                    const Expr* recv = opcall->getArg(0)->IgnoreParenImpCasts();
                    std::set<NonNullContractKey> op_arg_ckeys;
                    for (unsigned i = 1; i < call->getNumArgs(); ++i) {
                        const unsigned pi = i - 1;
                        const QualType pty =
                            (pi < md->getNumParams()) ? md->getParamDecl(pi)->getType() : QualType{};
                        if (is_mutable_alias_holder_type(pty) ||
                            (pty.isNull() &&
                             is_mutable_alias_holder_type(call->getArg(i)->getType()))) {
                            owner.collect_expr_nonnull_contracts(call->getArg(i), pty, state,
                                                                 op_arg_ckeys, 0);
                        }
                    }
                    if (auto sit = state.pre_receiver_targets.find(opcall);
                        sit != state.pre_receiver_targets.end()) {
                        const auto& pre_recv = sit->second;
                        for (const auto& dk : pre_recv.direct_keys) {
                            owner.redirty_obj_nonnull_contracts_for_key(state, dk.first);
                            if (!op_arg_ckeys.empty()) {
                                state.obj_nonnull_contracts[dk.first].insert(op_arg_ckeys.begin(),
                                                                             op_arg_ckeys.end());
                            }
                            if (!md->isConst()) {
                                if (dk.second || has_deref_step(dk.first) ||
                                    state.escaped_obj_keys.count(PointerKey{dk.first.root, {}}) !=
                                        0 ||
                                    (dk.first.root &&
                                     (dk.first.root->hasGlobalStorage() ||
                                      dk.first.root->getType()->isReferenceType()))) {
                                    invalidate_all_deref_keys(state, nullptr);
                                }
                                invalidate_overlapping_union_members(state, dk.first);
                                invalidate_strict_descendants(state, dk.first, true);
                            } else {
                                invalidate_mutable_descendants(state, dk.first);
                            }
                        }
                        for (const auto& ok : pre_recv.obj_targets) {
                            owner.redirty_obj_nonnull_contracts_for_key(state, ok.first);
                            if (!op_arg_ckeys.empty()) {
                                state.obj_nonnull_contracts[ok.first].insert(op_arg_ckeys.begin(),
                                                                             op_arg_ckeys.end());
                            }
                            invalidate_descendants_and_aliases(state, ok.first, ok.second,
                                                               /*mutable_only=*/md->isConst());
                        }
                        if (pre_recv.has_unknown || pre_recv.obj_has_unknown) {
                            for (const PointerKey& ek : state.escaped_obj_keys) {
                                owner.redirty_obj_nonnull_contracts_for_key(state, ek);
                            }
                            invalidate_unknown_obj_receiver(md->isConst());
                        }
                    } else {
                        llvm::SmallVector<std::pair<PointerKey, bool>, 4> recv_targets;
                        bool has_unknown = false;
                        collect_receiver_targets(recv, has_arrow_or_deref(recv), recv_targets,
                                                 has_unknown);
                        for (const auto& rt : recv_targets) {
                            owner.redirty_obj_nonnull_contracts_with_aliases(state, rt.first,
                                                                               rt.second);
                            if (!op_arg_ckeys.empty()) {
                                state.obj_nonnull_contracts[rt.first].insert(op_arg_ckeys.begin(),
                                                                             op_arg_ckeys.end());
                            }
                            invalidate_descendants_and_aliases(state, rt.first, rt.second,
                                                               /*mutable_only=*/md->isConst());
                        }
                        if (has_unknown) {
                            for (const PointerKey& ek : state.escaped_obj_keys) {
                                owner.redirty_obj_nonnull_contracts_for_key(state, ek);
                            }
                            invalidate_unknown_obj_receiver(md->isConst());
                        }
                    }
                }
            }

            if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                callee->getName() == "swap" && call->getNumArgs() == 2) {
                std::set<NonNullContractKey> c0;
                std::set<NonNullContractKey> c1;
                owner.collect_expr_nonnull_contracts(call->getArg(0), QualType{}, state, c0, 0);
                owner.collect_expr_nonnull_contracts(call->getArg(1), QualType{}, state, c1, 0);
                std::set<PointerKey> t0;
                std::set<PointerKey> t1;
                bool u0 = false;
                bool u1 = false;
                collect_ref_target_keys(call->getArg(0), state, t0, u0);
                collect_ref_target_keys(call->getArg(1), state, t1, u1);
                (void)u0;
                (void)u1;
                if (!c1.empty()) {
                    for (const PointerKey& k : t0) {
                        state.obj_nonnull_contracts[k].insert(c1.begin(), c1.end());
                    }
                }
                if (!c0.empty()) {
                    for (const PointerKey& k : t1) {
                        state.obj_nonnull_contracts[k].insert(c0.begin(), c0.end());
                    }
                }
            }
            if (!is_known_pure_observer_call(call, callee)) {
                invalidate_arg_escapes(callee, callee ? nullptr : extract_callee_proto(call),
                                       call->getArgs(), call->getNumArgs(),
                                       member_operator_arg_offset(call, callee));
            }
            if (!is_known_pure_non_mutating_call(call, callee)) {
                invalidate_all_escaped(state);
            }
        }

        static unsigned member_operator_arg_offset(const CallExpr* call,
                                                   const FunctionDecl* callee) {
            if (isa<CXXOperatorCallExpr>(call)) {
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                    md && !md->isStatic()) {
                    return 1;
                }
            }
            return 0;
        }

        void check_nonnull_arg(const Expr* arg,
                               SourceRange fallback_range,
                               const FunctionDecl* callee,
                               unsigned param_idx,
                               const std::string& reason) {
            if (!arg) return;
            const Expr* check_arg = arg;
            SourceRange diag_range = arg->getSourceRange();
            if (const auto* def_arg = dyn_cast<CXXDefaultArgExpr>(arg)) {
                if (!def_arg->getExpr()) return;
                if (state.pre_expr_status.count(def_arg) != 0 ||
                    pre_move_ctor_status.count(def_arg) != 0) {
                    check_arg = def_arg;
                } else {
                    check_arg = def_arg->getExpr();
                }
                if (def_arg->getUsedLocation().isValid()) {
                    diag_range = SourceRange(def_arg->getUsedLocation(),
                                             def_arg->getUsedLocation());
                } else {
                    diag_range = fallback_range;
                }
            } else if (!diag_range.isValid()) {
                diag_range = fallback_range;
            }
            const bool param_is_ptr =
                callee && param_idx < callee->getNumParams() &&
                is_trackable_ptr_type(callee->getParamDecl(param_idx)->getType());
            if (!param_is_ptr && !is_trackable_ptr_type(check_arg->getType())) return;
            owner.check_nonnull_expr(check_arg, diag_range, state, reason, &pre_move_ctor_status);
        }

        void invalidate_captured_key(const PointerKey& ck, bool also_escape) {
            if (!ck.root && ck.fields.empty()) {
                if (also_escape) record_escape_obj_and_aliases(ck, false);
                invalidate_descendants_and_aliases(state, ck, /*allow_escaped_fallback=*/false,
                                                   /*mutable_only=*/false);
                return;
            }
            QualType ty;
            if (!ck.fields.empty()) {
                if (!ck.fields.back()) {
                    invalidate_key_and_descendants(state, ck, true);
                    return;
                }
                ty = ck.fields.back()->getType().getNonReferenceType();
            } else if (ck.root) {
                ty = ck.root->getType().getNonReferenceType();
            } else {
                return;
            }
            if (is_trackable_ptr_type(ty)) {
                if (also_escape) record_escape_key_and_aliases(ck, false);
                if (is_persistent_nonnull_key(ck)) {
                    state.dirty_nonnull_contracts.insert({ck, false, false});
                }
                invalidate_key_and_aliases(state, ck, nullptr, /*allow_escaped_fallback=*/false);
            } else if (ty->isRecordType()) {
                if (also_escape) record_escape_obj_and_aliases(ck, false);
                invalidate_descendants_and_aliases(state, ck, /*allow_escaped_fallback=*/false,
                                                   /*mutable_only=*/false);
            } else {
                if (also_escape) state.escaped_keys.insert(ck);
                invalidate_key_and_descendants(state, ck, true);
            }
        }

        void snapshot_obj_ptr_key(const PointerKey& pk,
                                  bool is_const_pointee,
                                  FlowState::PtrCaptureSnapshot& out) const {
            auto& target_set = is_const_pointee ? out.const_obj_targets : out.mut_obj_targets;
            bool& unknown_flag = is_const_pointee ? out.unknown_const_obj : out.unknown_mut_obj;
            target_set.insert(pk);
            bool matched_known_alias = false;
            for (const PointerKey& unk : state.unknown_obj_ptrs) {
                if (pk.has_prefix(unk)) {
                    unknown_flag = true;
                    break;
                }
            }
            for (const auto& kv : state.obj_ptr_aliases) {
                if (!pk.has_prefix(kv.first)) continue;
                matched_known_alias = true;
                llvm::SmallVector<const FieldDecl*, 4> suffix(
                    pk.fields.begin() + kv.first.fields.size(), pk.fields.end());
                for (const PointerKey& tgt : kv.second) {
                    PointerKey mapped;
                    if (append_fields(tgt, suffix, mapped)) target_set.insert(mapped);
                }
            }
            if (!matched_known_alias) unknown_flag = true;
        }

        void snapshot_ptr_slot_key(const PointerKey& pk, FlowState::PtrCaptureSnapshot& out) const {
            if (pk.root && pk.fields.empty()) {
                auto sit = state.ptr_slot_aliases.find(pk.root);
                if (sit != state.ptr_slot_aliases.end() && !sit->second.empty()) {
                    out.ptr_slot_targets.insert(sit->second.begin(), sit->second.end());
                    if (state.unknown_ptr_slots.count(pk.root) != 0) out.unknown_ptr_slot = true;
                    return;
                }
            }
            out.unknown_ptr_slot = true;
        }

        void snapshot_ptr_capture_from_var(const VarDecl* cv,
                                           FlowState::PtrCaptureSnapshot& out) const {
            if (!cv) return;
            const QualType pointee = extract_pointee_type(cv->getType());
            if (pointee.isNull()) return;
            PointerKey pk;
            auto rit = state.ref_aliases.find(cv);
            if (rit != state.ref_aliases.end()) {
                pk = rit->second;
            } else {
                pk.root = cv;
            }
            if (pointee->isRecordType()) {
                snapshot_obj_ptr_key(pk, pointee.isConstQualified(), out);
            } else if (is_trackable_ptr_type(pointee) && !pointee.isConstQualified()) {
                snapshot_ptr_slot_key(pk, out);
            }
        }

        void snapshot_ptr_capture_from_init(QualType cap_ty,
                                            const Expr* cinit,
                                            FlowState::PtrCaptureSnapshot& out) const {
            if (!cinit) return;
            const QualType pointee = extract_pointee_type(cap_ty);
            if (pointee.isNull()) return;
            llvm::SmallVector<const Expr*, 4> branches;
            collect_ptr_expr_branches(cinit, branches);
            for (const Expr* branch : branches) {
                if (const auto* uo = dyn_cast<UnaryOperator>(branch);
                    uo && uo->getOpcode() == UO_AddrOf) {
                    std::set<PointerKey> targets;
                    bool has_unknown = false;
                    collect_ref_target_keys(uo->getSubExpr(), state, targets, has_unknown);
                    if (pointee->isRecordType()) {
                        auto& target_set =
                            pointee.isConstQualified() ? out.const_obj_targets : out.mut_obj_targets;
                        bool& unknown_flag =
                            pointee.isConstQualified() ? out.unknown_const_obj : out.unknown_mut_obj;
                        target_set.insert(targets.begin(), targets.end());
                        if (has_unknown) unknown_flag = true;
                    } else if (is_trackable_ptr_type(pointee) && !pointee.isConstQualified()) {
                        out.ptr_slot_targets.insert(targets.begin(), targets.end());
                        if (has_unknown) out.unknown_ptr_slot = true;
                    }
                    continue;
                }
                std::set<PointerKey> keys;
                bool has_unknown = false;
                collect_ref_target_keys(branch, state, keys, has_unknown);
                if (pointee->isRecordType()) {
                    bool& unknown_flag =
                        pointee.isConstQualified() ? out.unknown_const_obj : out.unknown_mut_obj;
                    for (const auto& pk : keys) {
                        snapshot_obj_ptr_key(pk, pointee.isConstQualified(), out);
                    }
                    if (has_unknown) unknown_flag = true;
                } else if (is_trackable_ptr_type(pointee) && !pointee.isConstQualified()) {
                    for (const auto& pk : keys) {
                        snapshot_ptr_slot_key(pk, out);
                    }
                    if (has_unknown) out.unknown_ptr_slot = true;
                }
            }
        }

        void apply_ptr_capture_snapshot(const FlowState::PtrCaptureSnapshot& snap,
                                        bool also_escape) {
            for (const auto& k : snap.mut_obj_targets) {
                if (also_escape) record_escape_obj_and_aliases(k, /*allow_escaped_fallback=*/false);
                invalidate_descendants_and_aliases(state, k, /*allow_escaped_fallback=*/false,
                                                   /*mutable_only=*/false);
            }
            if (snap.unknown_mut_obj) {
                const std::set<PointerKey> esc = state.escaped_obj_keys;
                for (const auto& k : esc) {
                    invalidate_descendants_and_aliases(state, k, /*allow_escaped_fallback=*/false,
                                                       /*mutable_only=*/false);
                }
            }
            for (const auto& k : snap.const_obj_targets) {
                if (also_escape) {
                    record_const_escape_obj_and_aliases(k, /*allow_escaped_fallback=*/false);
                }
                invalidate_descendants_and_aliases(state, k, /*allow_escaped_fallback=*/false,
                                                   /*mutable_only=*/true);
            }
            if (snap.unknown_const_obj) {
                const std::set<PointerKey> cesc = state.const_escaped_obj_keys;
                for (const auto& k : cesc) {
                    invalidate_descendants_and_aliases(state, k, /*allow_escaped_fallback=*/false,
                                                       /*mutable_only=*/true);
                }
                const std::set<PointerKey> esc = state.escaped_obj_keys;
                for (const auto& k : esc) {
                    invalidate_descendants_and_aliases(state, k, /*allow_escaped_fallback=*/false,
                                                       /*mutable_only=*/true);
                }
            }
            for (const auto& k : snap.ptr_slot_targets) {
                if (also_escape) record_escape_key_and_aliases(k, /*allow_escaped_fallback=*/false);
                invalidate_key_and_aliases(state, k, nullptr, /*allow_escaped_fallback=*/false);
            }
            if (snap.unknown_ptr_slot) {
                const std::set<PointerKey> esc = state.escaped_keys;
                for (const auto& k : esc) {
                    invalidate_key_and_aliases(state, k, nullptr, /*allow_escaped_fallback=*/false);
                }
                invalidate_mutable_globals(state);
            }
        }

        void collect_closure_vars(const Expr* e, std::set<const VarDecl*>& out) const {
            e = unwrap_rvalue_ref_expr(e);
            if (!e) return;
            std::set<PointerKey> targets;
            bool has_unknown = false;
            collect_ref_target_keys(e, state, targets, has_unknown);
            for (const PointerKey& k : targets) {
                if (k.root && k.fields.empty()) out.insert(k.root);
                if (auto oit = state.obj_ptr_aliases.find(k); oit != state.obj_ptr_aliases.end()) {
                    for (const PointerKey& at : oit->second) {
                        if (at.root && at.fields.empty()) out.insert(at.root);
                    }
                }
            }
        }

        void copy_lambda_captures_from_expr(const VarDecl* dst, const Expr* init) {
            if (!dst || !init || !dst->getType()->isRecordType()) return;
            const Expr* src = unwrap_rvalue_ref_expr(init);
            if (const auto* ctor = dyn_cast_or_null<CXXConstructExpr>(src);
                ctor && ctor->getNumArgs() == 1) {
                src = unwrap_rvalue_ref_expr(ctor->getArg(0));
            }
            if (!src || unwrap_lambda_expr(src)) return;
            std::set<const VarDecl*> src_vars;
            collect_closure_vars(src, src_vars);
            for (const VarDecl* sv : src_vars) {
                if (sv == dst) continue;
                if (auto rit = state.lambda_ref_captures.find(sv);
                    rit != state.lambda_ref_captures.end()) {
                    const std::set<PointerKey> caps = rit->second;
                    state.lambda_ref_captures[dst].insert(caps.begin(), caps.end());
                }
                if (auto pit = state.lambda_ptr_captures.find(sv);
                    pit != state.lambda_ptr_captures.end()) {
                    const FlowState::PtrCaptureSnapshot snap = pit->second;
                    auto& dst_snap = state.lambda_ptr_captures[dst];
                    dst_snap.mut_obj_targets.insert(snap.mut_obj_targets.begin(),
                                                    snap.mut_obj_targets.end());
                    dst_snap.const_obj_targets.insert(snap.const_obj_targets.begin(),
                                                      snap.const_obj_targets.end());
                    dst_snap.ptr_slot_targets.insert(snap.ptr_slot_targets.begin(),
                                                     snap.ptr_slot_targets.end());
                    dst_snap.unknown_mut_obj |= snap.unknown_mut_obj;
                    dst_snap.unknown_const_obj |= snap.unknown_const_obj;
                    dst_snap.unknown_ptr_slot |= snap.unknown_ptr_slot;
                }
            }
        }

        void invalidate_closure_expr_captures(const Expr* e, bool also_escape) {
            e = unwrap_rvalue_ref_expr(e);
            if (!e) return;
            if (const LambdaExpr* lam = unwrap_lambda_expr(e)) {
                invalidate_lambda_captures(lam, also_escape);
                return;
            }
            std::set<const VarDecl*> closure_vars;
            collect_closure_vars(e, closure_vars);
            for (const VarDecl* cvd : closure_vars) {
                invalidate_named_lambda_captures(cvd, also_escape);
            }
        }

        void invalidate_named_lambda_captures(const VarDecl* lvar, bool also_escape) {
            if (auto it = state.lambda_ref_captures.find(lvar);
                it != state.lambda_ref_captures.end()) {
                const std::set<PointerKey> caps = it->second;
                for (const auto& ck : caps) {
                    invalidate_captured_key(ck, also_escape);
                }
            }
            if (auto pit = state.lambda_ptr_captures.find(lvar);
                pit != state.lambda_ptr_captures.end()) {
                const FlowState::PtrCaptureSnapshot snap = pit->second;
                apply_ptr_capture_snapshot(snap, also_escape);
            }
        }

        void invalidate_lambda_captures(const LambdaExpr* lam, bool also_escape) {
            if (!lam) return;
            FlowState::PtrCaptureSnapshot ptr_snap;
            unsigned idx = 0;
            for (const LambdaCapture& cap : lam->captures()) {
                const Expr* cinit = lam->capture_init_begin()[idx++];
                if (lam->isInitCapture(&cap) && cinit) {
                    if (const auto* cv = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                        record_capture_escape(cv->getType(), cinit);
                    }
                }
                if (cap.capturesThis()) {
                    PointerKey this_key;
                    this_key.root = nullptr;
                    invalidate_captured_key(this_key, also_escape);
                    continue;
                }
                if (cap.getCaptureKind() == LCK_ByRef && cap.capturesVariable()) {
                    PointerKey ck;
                    if (lam->isInitCapture(&cap) && cinit) {
                        const auto* cv = dyn_cast_or_null<VarDecl>(cap.getCapturedVar());
                        const Expr* target = unwrap_rvalue_ref_expr(cinit);
                        if (target) {
                            std::set<PointerKey> targets;
                            bool has_unknown = false;
                            collect_ref_target_keys(target, state, targets, has_unknown);
                            const QualType nonref_ty =
                                cv ? cv->getType().getNonReferenceType() : target->getType();
                            const bool is_const = cv && nonref_ty.isConstQualified();
                            if (is_const && nonref_ty->isRecordType()) {
                                ptr_snap.const_obj_targets.insert(targets.begin(), targets.end());
                                if (has_unknown) ptr_snap.unknown_const_obj = true;
                            } else if (!is_const) {
                                for (const PointerKey& tk : targets) {
                                    invalidate_captured_key(tk, also_escape);
                                }
                                if (has_unknown) {
                                    if (is_trackable_ptr_type(nonref_ty)) {
                                        ptr_snap.unknown_ptr_slot = true;
                                    } else if (nonref_ty->isRecordType()) {
                                        ptr_snap.unknown_mut_obj = true;
                                    }
                                }
                            }
                        }
                        continue;
                    }
                    if (const auto* cv = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                        auto rit = state.ref_aliases.find(cv);
                        if (rit != state.ref_aliases.end()) {
                            ck = rit->second;
                        } else {
                            ck.root = cv;
                        }
                        invalidate_captured_key(ck, also_escape);
                    }
                    continue;
                }
                if (cap.getCaptureKind() == LCK_ByCopy && cap.capturesVariable()) {
                    if (lam->isInitCapture(&cap) && cinit) {
                        if (const auto* cv = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                            snapshot_ptr_capture_from_init(cv->getType(), cinit, ptr_snap);
                        }
                        continue;
                    }
                    if (const auto* cv = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                        snapshot_ptr_capture_from_var(cv, ptr_snap);
                    }
                }
            }
            if (!ptr_snap.empty()) {
                apply_ptr_capture_snapshot(ptr_snap, also_escape);
            }
        }

        void record_escape_key_and_aliases(const PointerKey& key, bool allow_escaped_fallback) {
            state.escaped_keys.insert(key);
            if (key.root && key.fields.empty()) {
                if (auto it = state.multi_ref_aliases.find(key.root);
                    it != state.multi_ref_aliases.end()) {
                    state.escaped_keys.insert(it->second.begin(), it->second.end());
                }
            }
            if (!key.fields.empty() && !state.obj_ptr_aliases.empty()) {
                for (const PointerKey& k : expand_obj_aliases(
                         state, key, allow_escaped_fallback, /*include_escaped_suffix=*/true)) {
                    state.escaped_keys.insert(k);
                }
            }
        }

        void record_escape_obj_and_aliases(const PointerKey& key, bool allow_escaped_fallback) {
            state.escaped_obj_keys.insert(key);
            if (!state.obj_ptr_aliases.empty()) {
                for (const PointerKey& k : expand_obj_aliases(
                         state, key, allow_escaped_fallback, /*include_escaped_suffix=*/false)) {
                    state.escaped_obj_keys.insert(k);
                }
            }
        }

        void record_const_escape_obj_and_aliases(const PointerKey& key,
                                                 bool allow_escaped_fallback) {
            state.const_escaped_obj_keys.insert(key);
            if (!state.obj_ptr_aliases.empty()) {
                for (const PointerKey& k : expand_obj_aliases(
                         state, key, allow_escaped_fallback, /*include_escaped_suffix=*/false)) {
                    state.const_escaped_obj_keys.insert(k);
                }
            }
        }

        void record_ptr_rhs_escape(const Expr* rhs, QualType lhs_ptr_ty) {
            if (!rhs || !lhs_ptr_ty->isPointerType()) return;
            const bool is_const_pointee = lhs_ptr_ty->getPointeeType().isConstQualified();
            llvm::SmallVector<const Expr*, 4> branches;
            collect_ptr_expr_branches(rhs, branches);
            for (const Expr* rstrip : branches) {
                if (auto sit = state.pre_arg_targets.find(rstrip);
                    sit != state.pre_arg_targets.end() &&
                    (!sit->second.obj_targets.empty() || sit->second.obj_has_unknown)) {
                    for (const auto& ak : sit->second.obj_targets) {
                        if (!is_const_pointee) {
                            record_escape_obj_and_aliases(ak, /*allow_escaped_fallback=*/true);
                        } else {
                            record_const_escape_obj_and_aliases(ak,
                                                                /*allow_escaped_fallback=*/true);
                        }
                    }
                    continue;
                }
                if (const auto* uo = dyn_cast_or_null<UnaryOperator>(rstrip);
                    uo && uo->getOpcode() == UO_AddrOf) {
                    const Expr* target = uo->getSubExpr();
                    std::set<PointerKey> targets;
                    bool has_unknown = false;
                    collect_ref_target_keys(target, state, targets, has_unknown);
                    for (const auto& tk : targets) {
                        if (!is_const_pointee) {
                            if (is_trackable_ptr_type(target->getType())) {
                                record_escape_key_and_aliases(tk, has_arrow_or_deref(target));
                                if (target->getType()->isPointerType() &&
                                    target->getType()->getPointeeType()->isRecordType()) {
                                    if (!target->getType()->getPointeeType().isConstQualified()) {
                                        record_escape_obj_and_aliases(tk,
                                                                      has_arrow_or_deref(target));
                                    } else {
                                        record_const_escape_obj_and_aliases(
                                            tk, has_arrow_or_deref(target));
                                    }
                                }
                            } else if (target->getType()->isRecordType()) {
                                record_escape_obj_and_aliases(tk, has_arrow_or_deref(target));
                            }
                        } else if (target->getType()->isRecordType()) {
                            record_const_escape_obj_and_aliases(tk, has_arrow_or_deref(target));
                        }
                    }
                } else if (rstrip && rstrip->getType()->isPointerType() &&
                           rstrip->getType()->getPointeeType()->isRecordType()) {
                    std::set<PointerKey> keys;
                    bool has_unknown = false;
                    collect_ref_target_keys(rstrip, state, keys, has_unknown);
                    for (const auto& ak : keys) {
                        if (!is_const_pointee) {
                            record_escape_obj_and_aliases(ak, /*allow_escaped_fallback=*/true);
                        } else {
                            record_const_escape_obj_and_aliases(ak,
                                                                /*allow_escaped_fallback=*/true);
                        }
                    }
                }
            }
        }

        static const FunctionProtoType* extract_callee_proto(const CallExpr* call) {
            if (!call) return nullptr;
            const Expr* ce = strip_trivial_wrappers(call->getCallee());
            if (!ce) return nullptr;
            if (const auto* bo = dyn_cast<BinaryOperator>(ce);
                bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
                ce = strip_trivial_wrappers(bo->getRHS());
                if (!ce) return nullptr;
            }
            QualType qt = ce->getType().getNonReferenceType().getCanonicalType();
            if (const auto* mpt = qt->getAs<MemberPointerType>()) {
                return mpt->getPointeeType()->getAs<FunctionProtoType>();
            }
            if (qt->isPointerType() || qt->isBlockPointerType()) {
                qt = qt->getPointeeType().getCanonicalType();
            }
            return qt->getAs<FunctionProtoType>();
        }

        void invalidate_arg_escapes(const FunctionDecl* callee,
                                    const FunctionProtoType* proto,
                                    const Expr* const* args,
                                    unsigned num_args,
                                    unsigned arg_offset) {
            // std::move / std::forward are pure casts and do not mutate their operand directly;
            // the consuming call/ctor/assignment handles rvalue-reference escape/invalidation.
            const bool is_move_or_forward =
                callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                (callee->getName() == "move" || callee->getName() == "forward");
            if (is_move_or_forward) return;

            // Inspect each argument for pointer/reference escapes or std::move.
            auto direct_pointee_type = [](QualType qt) -> QualType {
                qt = qt.getNonReferenceType().getCanonicalType().getUnqualifiedType();
                if (qt->isPointerType()) {
                    QualType pt = qt->getPointeeType();
                    while (pt->isArrayType()) pt = pt->getAsArrayTypeUnsafe()->getElementType();
                    return pt;
                }
                if (is_smart_ptr_type(qt)) {
                    if (const auto* rec = qt->getAsCXXRecordDecl()) {
                        if (const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(rec)) {
                            const auto& targs = cts->getTemplateArgs();
                            if (targs.size() >= 1 && targs[0].getKind() == TemplateArgument::Type) {
                                QualType elem = targs[0].getAsType();
                                while (elem->isArrayType())
                                    elem = elem->getAsArrayTypeUnsafe()->getElementType();
                                return elem;
                            }
                        }
                    }
                    return QualType{};
                }
                return extract_pointee_type(qt);
            };
            auto invalidate_ptr_pointee_escape = [&](const PointerKey& ak, QualType outer_ty,
                                                     bool allow_esc) {
                const QualType pt = direct_pointee_type(outer_ty);
                if (pt.isNull()) return;
                if (!pt.isConstQualified()) {
                    if (pt->isRecordType()) {
                        record_escape_obj_and_aliases(ak, allow_esc);
                        invalidate_descendants_and_aliases(state, ak, allow_esc,
                                                           /*mutable_only=*/false);
                    } else if (is_trackable_ptr_type(pt)) {
                        invalidate_all_deref_keys(state, nullptr);
                        invalidate_strict_descendants(state, ak, /*mark_may_be_null=*/true);
                        if (ak.root && ak.fields.empty()) {
                            auto sit = state.ptr_slot_aliases.find(ak.root);
                            if (sit != state.ptr_slot_aliases.end()) {
                                for (const auto& aliased : sit->second) {
                                    invalidate_key_and_descendants(state, aliased, true);
                                }
                            }
                            if (sit == state.ptr_slot_aliases.end() ||
                                state.unknown_ptr_slots.count(ak.root) != 0) {
                                for (const auto& esc : state.escaped_keys) {
                                    invalidate_key_and_descendants(state, esc, true);
                                }
                                invalidate_mutable_globals(state);
                            }
                        }
                    } else {
                        invalidate_descendants_and_aliases(state, ak, allow_esc,
                                                           /*mutable_only=*/false);
                    }
                } else if (pt->isRecordType()) {
                    record_const_escape_obj_and_aliases(ak, allow_esc);
                    invalidate_descendants_and_aliases(state, ak, allow_esc,
                                                       /*mutable_only=*/true);
                }
            };

            for (unsigned i = arg_offset; i < num_args; ++i) {
                const Expr* arg = args[i];
                if (!arg) continue;
                invalidate_closure_expr_captures(arg, /*also_escape=*/true);
                const unsigned param_idx = i - arg_offset;
                QualType param_ty;
                if (callee && param_idx < callee->getNumParams())
                    param_ty = callee->getParamDecl(param_idx)->getType();
                else if (proto && param_idx < proto->getNumParams())
                    param_ty = proto->getParamType(param_idx);

                // std::move(smart_ptr) passed by value (or to an unknown callee) leaves the smart
                // pointer moved-from (may be null).
                if (param_ty.isNull() || !param_ty->isReferenceType()) {
                    const Expr* stripped = strip_trivial_wrappers(arg);
                    if (const auto* move_call = dyn_cast_or_null<CallExpr>(stripped)) {
                        if (const FunctionDecl* mfn = move_call->getDirectCallee();
                            mfn && mfn->isInStdNamespace() && mfn->getIdentifier() &&
                            mfn->getName() == "move" && move_call->getNumArgs() == 1) {
                            const Expr* moved = move_call->getArg(0);
                            if (is_smart_ptr_type(moved->getType())) {
                                owner.collect_nonnull_contract_keys(
                                    moved, state, state.dirty_nonnull_contracts);
                                std::set<PointerKey> mkeys;
                                bool m_unknown = false;
                                collect_ref_target_keys(moved, state, mkeys, m_unknown);
                                for (const auto& mk : mkeys) {
                                    if (!mk.fields.empty()) {
                                        invalidate_key_and_aliases(state, mk, nullptr,
                                                                   has_arrow_or_deref(moved));
                                    } else {
                                        invalidate_key_and_descendants(state, mk, true);
                                        invalidate_ref_peers(state, mk, nullptr);
                                    }
                                }
                            }
                        }
                    }
                }

                // Reference parameter (lvalue or rvalue): `mutate(p)` / `mutate(obj)` /
                // `consume(std::move(obj))` / `mutate(c ? s : t)` (non-const) or
                // `read(const Obj&)` / `read(const Obj&&)` (may still mutate `mutable` fields /
                // non-const pointees).
                if (!param_ty.isNull() && param_ty->isReferenceType()) {
                    const Expr* ref_arg = param_ty->isRValueReferenceType()
                                              ? unwrap_rvalue_ref_expr(arg)
                                              : arg;
                    if (ref_arg) {
                        std::set<PointerKey> targets;
                        bool has_unknown = false;
                        collect_ref_target_keys(ref_arg, state, targets, has_unknown);
                        const bool is_const_ref = param_ty.getNonReferenceType().isConstQualified();
                        const QualType nonref_param = param_ty.getNonReferenceType();
                        const bool is_ptr_ref =
                            is_trackable_ptr_type(nonref_param) ||
                            is_trackable_ptr_type(ref_arg->getType());
                        const bool is_wrapper_or_ptr_ref =
                            is_ptr_ref || is_non_null_wrapper_type(nonref_param) ||
                            is_non_null_wrapper_type(ref_arg->getType());
                        const bool is_rec_ref =
                            nonref_param->isRecordType() || ref_arg->getType()->isRecordType();
                        const bool allow_esc = has_arrow_or_deref(ref_arg);
                        if (!is_const_ref && is_ptr_ref) {
                            std::set<NonNullContractKey> ckeys;
                            owner.collect_nonnull_contract_keys(ref_arg, state, ckeys);
                            state.dirty_nonnull_contracts.insert(ckeys.begin(), ckeys.end());
                        }
                        for (const auto& ak : targets) {
                            const bool ak_is_rec = is_pure_record_key(ak);
                            if (!is_const_ref) {
                                if (is_ptr_ref && ak_is_rec) {
                                    record_escape_obj_and_aliases(ak, allow_esc);
                                    invalidate_descendants_and_aliases(state, ak, allow_esc,
                                                                       /*mutable_only=*/false);
                                } else if (is_ptr_ref) {
                                    record_escape_key_and_aliases(ak, allow_esc);
                                    const QualType pt = direct_pointee_type(nonref_param);
                                    if (!pt.isNull() && pt->isRecordType()) {
                                        if (!pt.isConstQualified())
                                            record_escape_obj_and_aliases(ak, allow_esc);
                                        else
                                            record_const_escape_obj_and_aliases(ak, allow_esc);
                                    }
                                    if (!ak.fields.empty()) {
                                        invalidate_key_and_aliases(state, ak, nullptr, allow_esc);
                                    } else {
                                        invalidate_key_and_descendants(state, ak, true);
                                        invalidate_ref_peers(state, ak, nullptr);
                                    }
                                } else {
                                    if (is_rec_ref) record_escape_obj_and_aliases(ak, allow_esc);
                                    invalidate_descendants_and_aliases(state, ak, allow_esc,
                                                                       /*mutable_only=*/false);
                                }
                            } else if (!is_wrapper_or_ptr_ref) {
                                if (is_rec_ref) record_const_escape_obj_and_aliases(ak, allow_esc);
                                invalidate_descendants_and_aliases(state, ak, allow_esc,
                                                                   /*mutable_only=*/true);
                            } else {
                                const QualType outer_ty =
                                    (nonref_param->isPointerType() ||
                                     is_smart_ptr_type(nonref_param) ||
                                     is_non_null_wrapper_type(nonref_param) ||
                                     is_nullable_ptr_type(nonref_param))
                                        ? nonref_param
                                        : ref_arg->getType();
                                invalidate_ptr_pointee_escape(ak, outer_ty,
                                                              /*allow_esc=*/true);
                            }
                        }
                    }
                }

                // Passing smart pointers or safecpp pointer wrappers by value can still escape
                // and mutate their pointee even though the caller's wrapper itself cannot be
                // reassigned.
                if ((param_ty.isNull() || !param_ty->isReferenceType()) &&
                    !arg->getType()->isPointerType()) {
                    const QualType val_ty = !param_ty.isNull() ? param_ty : arg->getType();
                    if (is_smart_ptr_type(val_ty) || is_non_null_wrapper_type(val_ty) ||
                        is_nullable_ptr_type(val_ty)) {
                        const Expr* w_arg = arg;
                        if (const auto* wctor =
                                dyn_cast_or_null<CXXConstructExpr>(strip_trivial_wrappers(arg));
                            wctor && wctor->getNumArgs() == 1 &&
                            (is_smart_ptr_type(wctor->getType()) ||
                             is_non_null_wrapper_type(wctor->getType()) ||
                             is_nullable_ptr_type(wctor->getType()))) {
                            w_arg = wctor->getArg(0);
                        }
                        llvm::SmallVector<const Expr*, 4> ptr_branches;
                        collect_ptr_expr_branches(w_arg, ptr_branches);
                        for (const Expr* branch : ptr_branches) {
                            if (auto sit = state.pre_arg_targets.find(branch);
                                sit != state.pre_arg_targets.end() &&
                                (!sit->second.obj_targets.empty() ||
                                 sit->second.obj_has_unknown ||
                                 !sit->second.slot_targets.empty() ||
                                 sit->second.slot_has_unknown)) {
                                const QualType pt = direct_pointee_type(val_ty);
                                if (!pt.isNull() && !pt.isConstQualified()) {
                                    if (pt->isRecordType()) {
                                        for (const auto& ot : sit->second.obj_targets) {
                                            record_escape_obj_and_aliases(ot, true);
                                            invalidate_descendants_and_aliases(state, ot, true,
                                                                               false);
                                        }
                                        if (sit->second.obj_has_unknown) {
                                            invalidate_unknown_obj_receiver(false);
                                        }
                                    } else if (is_trackable_ptr_type(pt)) {
                                        invalidate_all_deref_keys(state, nullptr);
                                        for (const auto& sk : sit->second.slot_targets) {
                                            record_escape_key_and_aliases(sk, true);
                                            invalidate_key_and_aliases(state, sk, nullptr, true);
                                        }
                                        if (sit->second.slot_has_unknown) {
                                            const std::set<PointerKey> esc_keys =
                                                state.escaped_keys;
                                            for (const auto& esc : esc_keys) {
                                                invalidate_key_and_aliases(state, esc, nullptr,
                                                                           true);
                                            }
                                            invalidate_mutable_globals(state);
                                        }
                                    }
                                } else if (!pt.isNull() && pt->isRecordType()) {
                                    for (const auto& ot : sit->second.obj_targets) {
                                        record_const_escape_obj_and_aliases(ot, true);
                                        invalidate_descendants_and_aliases(state, ot, true, true);
                                    }
                                    if (sit->second.obj_has_unknown) {
                                        invalidate_unknown_obj_receiver(true);
                                    }
                                }
                                continue;
                            }
                            PointerKey ak;
                            if (extract_pointer_key_raw(branch, state, ak)) {
                                invalidate_ptr_pointee_escape(ak, val_ty, /*allow_esc=*/true);
                            }
                        }
                    }
                }

                // Passing `&p` / `&obj` / `c ? &s : &t` / `c ? alias1 : alias2` / `obj_ptr` to a
                // pointer parameter (T** / Obj* / const Obj* / void*).
                if (arg->getType()->isPointerType()) {
                    bool is_const_pointee = false;
                    if (!param_ty.isNull() && param_ty->isPointerType()) {
                        is_const_pointee = param_ty->getPointeeType().isConstQualified();
                    } else if (arg->getType()->getPointeeType().isConstQualified()) {
                        is_const_pointee = true;
                    }
                    llvm::SmallVector<const Expr*, 4> ptr_branches;
                    collect_ptr_expr_branches(arg, ptr_branches);
                    for (const Expr* branch : ptr_branches) {
                        if (const auto* uo = dyn_cast_or_null<UnaryOperator>(branch);
                            uo && uo->getOpcode() == UO_AddrOf) {
                            const Expr* target = uo->getSubExpr();
                            std::set<PointerKey> targets;
                            bool has_unknown = false;
                            collect_ref_target_keys(target, state, targets, has_unknown);
                            const bool allow_esc = has_arrow_or_deref(target);
                            if (!is_const_pointee && is_trackable_ptr_type(target->getType())) {
                                owner.collect_nonnull_contract_keys(
                                    target, state, state.dirty_nonnull_contracts);
                            }
                            for (const auto& tk : targets) {
                                if (!is_const_pointee) {
                                    if (is_trackable_ptr_type(target->getType())) {
                                        record_escape_key_and_aliases(tk, allow_esc);
                                        if (target->getType()->isPointerType() &&
                                            target->getType()->getPointeeType()->isRecordType()) {
                                            if (!target->getType()
                                                     ->getPointeeType()
                                                     .isConstQualified()) {
                                                record_escape_obj_and_aliases(tk, allow_esc);
                                            } else {
                                                record_const_escape_obj_and_aliases(tk, allow_esc);
                                            }
                                        }
                                        if (!tk.fields.empty()) {
                                            invalidate_key_and_aliases(state, tk, nullptr,
                                                                       allow_esc);
                                        } else {
                                            invalidate_key_and_descendants(state, tk, true);
                                            invalidate_ref_peers(state, tk, nullptr);
                                        }
                                    } else {
                                        if (target->getType()->isRecordType())
                                            record_escape_obj_and_aliases(tk, allow_esc);
                                        invalidate_descendants_and_aliases(state, tk, allow_esc,
                                                                           /*mutable_only=*/false);
                                    }
                                } else if (!is_trackable_ptr_type(target->getType())) {
                                    if (target->getType()->isRecordType()) {
                                        record_const_escape_obj_and_aliases(tk, allow_esc);
                                    }
                                    invalidate_descendants_and_aliases(state, tk, allow_esc,
                                                                       /*mutable_only=*/true);
                                }
                            }
                            continue;
                        }
                        if (auto sit = state.pre_arg_targets.find(branch);
                            sit != state.pre_arg_targets.end() &&
                            (!sit->second.obj_targets.empty() || sit->second.obj_has_unknown ||
                             !sit->second.slot_targets.empty() || sit->second.slot_has_unknown)) {
                            const bool is_rec_pt =
                                branch->getType()->isPointerType() &&
                                branch->getType()->getPointeeType()->isRecordType();
                            const bool is_ptr_slot =
                                branch->getType()->isPointerType() &&
                                is_trackable_ptr_type(branch->getType()->getPointeeType());
                            if (!is_const_pointee) {
                                if (is_rec_pt) {
                                    for (const auto& ot : sit->second.obj_targets) {
                                        record_escape_obj_and_aliases(ot, true);
                                        invalidate_descendants_and_aliases(state, ot, true, false);
                                    }
                                    if (sit->second.obj_has_unknown) {
                                        invalidate_unknown_obj_receiver(false);
                                    }
                                }
                                if (is_ptr_slot) {
                                    for (const auto& sk : sit->second.slot_targets) {
                                        record_escape_key_and_aliases(sk, true);
                                        if (is_persistent_nonnull_key(sk)) {
                                            state.dirty_nonnull_contracts.insert(
                                                {sk, false, false});
                                        }
                                        invalidate_key_and_aliases(state, sk, nullptr, true);
                                    }
                                    if (sit->second.slot_has_unknown) {
                                        const std::set<PointerKey> esc_keys = state.escaped_keys;
                                        for (const auto& esc : esc_keys) {
                                            invalidate_key_and_aliases(state, esc, nullptr, true);
                                        }
                                        invalidate_mutable_globals(state);
                                    }
                                }
                            } else if (is_rec_pt) {
                                for (const auto& ot : sit->second.obj_targets) {
                                    record_const_escape_obj_and_aliases(ot, true);
                                    invalidate_descendants_and_aliases(state, ot, true, true);
                                }
                                if (sit->second.obj_has_unknown) {
                                    invalidate_unknown_obj_receiver(true);
                                }
                            }
                            continue;
                        }
                        PointerKey ak;
                        bool has_ak = false;
                        if (isa<CXXThisExpr>(strip_trivial_wrappers(branch))) {
                            ak.root = nullptr;
                            has_ak = true;
                        } else {
                            has_ak = extract_pointer_key_raw(branch, state, ak);
                        }
                        if (has_ak) {
                            if (!is_const_pointee) {
                                if (branch->getType()->getPointeeType()->isRecordType()) {
                                    record_escape_obj_and_aliases(ak,
                                                                  /*allow_escaped_fallback=*/true);
                                }
                                invalidate_descendants_and_aliases(state, ak,
                                                                   /*allow_escaped_fallback=*/true,
                                                                   /*mutable_only=*/false);
                                // If `pp` is a pointer-to-pointer variable, callee may write `*pp`.
                                if (ak.root && ak.fields.empty()) {
                                    if (auto cit = state.ptr_slot_nonnull_contracts.find(ak.root);
                                        cit != state.ptr_slot_nonnull_contracts.end()) {
                                        state.dirty_nonnull_contracts.insert(cit->second.begin(),
                                                                             cit->second.end());
                                    }
                                    auto sit = state.ptr_slot_aliases.find(ak.root);
                                    if (sit != state.ptr_slot_aliases.end()) {
                                        for (const auto& aliased : sit->second) {
                                            if (is_persistent_nonnull_key(aliased)) {
                                                state.dirty_nonnull_contracts.insert(
                                                    {aliased, false, false});
                                            }
                                            invalidate_key_and_descendants(state, aliased, true);
                                        }
                                    }
                                    if (sit == state.ptr_slot_aliases.end() ||
                                        state.unknown_ptr_slots.count(ak.root) != 0) {
                                        for (const auto& esc : state.escaped_keys) {
                                            invalidate_key_and_descendants(state, esc, true);
                                        }
                                        invalidate_mutable_globals(state);
                                    }
                                }
                            } else {
                                if (branch->getType()->getPointeeType()->isRecordType()) {
                                    record_const_escape_obj_and_aliases(
                                        ak, /*allow_escaped_fallback=*/true);
                                }
                                invalidate_descendants_and_aliases(state, ak,
                                                                   /*allow_escaped_fallback=*/true,
                                                                   /*mutable_only=*/true);
                            }
                        }
                    }
                }
            }
        }

    public:
        StmtFlow(NullSafetyVisitor& owner,
                 const FunctionDecl* enclosing_fn,
                 FlowState& state,
                 bool diagnose,
                 const llvm::DenseSet<const Stmt*>& cfg_stmts,
                 const Stmt* root_stmt,
                 PreMoveStatusMap& pre_move_ctor_status,
                 const llvm::SmallPtrSetImpl<const UnaryOperator*>* typeid_exempt_derefs = nullptr,
                 std::set<NonNullContractKey>* sub_exc_dirty = nullptr)
            : owner(owner),
              enclosing_fn(enclosing_fn),
              state(state),
              diagnose(diagnose),
              cfg_stmts(cfg_stmts),
              root_stmt(root_stmt),
              pre_move_ctor_status(pre_move_ctor_status),
              typeid_exempt_derefs(typeid_exempt_derefs),
              sub_exc_dirty(sub_exc_dirty) {}

        // Never recurse into nested lambda bodies here (lambdas are analyzed as their own
        // CXXMethodDecl operator()), but still record init-capture escapes.
        bool TraverseLambdaExpr(LambdaExpr* lam) {
            if (!lam) return true;
            unsigned idx = 0;
            for (const LambdaCapture& cap : lam->captures()) {
                const Expr* cinit = lam->capture_init_begin()[idx++];
                if (lam->isInitCapture(&cap) && cinit) {
                    if (const auto* cv = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                        record_capture_escape(cv->getType(), cinit);
                    }
                }
            }
            return true;
        }
        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseRequiresExpr(RequiresExpr*) { return true; }
        bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
        bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
        bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
            if (!e || e->isTypeOperand() || !e->isPotentiallyEvaluated()) return true;
            return RecursiveASTVisitor<StmtFlow>::TraverseCXXTypeidExpr(e);
        }

        bool TraverseStmt(Stmt* s) {
            if (!s) return true;
            if (s != root_stmt && cfg_stmts.count(s) != 0) return true;
            return RecursiveASTVisitor<StmtFlow>::TraverseStmt(s);
        }

        // Traverse aggregate default member initializers at their evaluation point so dereferences,
        // calls, and assignments inside them participate in the caller's state and report at the
        // initialization site without polluting unescaped enclosing `this` proofs.
        bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
            if (!die || owner.default_init_depth >= 4) return true;
            if (!active_agg_this && die != root_stmt && cfg_stmts.count(die) != 0) return true;
            Expr* init = die->getExpr();
            if (!init) return true;
            const auto& sm = owner.context.getSourceManager();
            const SourceLocation expr_loc = sm.getExpansionLoc(init->getBeginLoc());
            const bool expr_in_sys = expr_loc.isValid() && sm.isInSystemHeader(expr_loc);
            const SourceLocation used = die->getUsedLocation();
            const SourceRange fallback_range =
                used.isValid() ? SourceRange(used, used) : die->getSourceRange();
            const SourceRange override_range =
                owner.diag_range_override.isValid() ? owner.diag_range_override : fallback_range;
            const bool enclosing_is_method =
                enclosing_fn && isa<CXXMethodDecl>(enclosing_fn) &&
                !cast<CXXMethodDecl>(enclosing_fn)->isStatic();
            const bool preserve_this =
                enclosing_is_method && state.escaped_obj_keys.count(PointerKey{}) == 0;
            const bool saved_this_esc =
                enclosing_is_method && state.escaped_obj_keys.count(PointerKey{}) != 0;
            const bool saved_this_unk =
                enclosing_is_method && state.unknown_obj_ptrs.count(PointerKey{}) != 0;
            std::set<PointerKey> saved_this_nn;
            std::set<PointerKey> saved_this_null;
            std::set<PointerKey> saved_this_mbn;
            if (preserve_this || active_agg_this) {
                for (const auto& k : state.proven_nonnull)
                    if (!k.root) saved_this_nn.insert(k);
                for (const auto& k : state.proven_null)
                    if (!k.root) saved_this_null.insert(k);
                for (const auto& k : state.may_be_null)
                    if (!k.root) saved_this_mbn.insert(k);
            }
            const bool emit_sub_diags = diagnose && !expr_in_sys;
            llvm::SaveAndRestore<SourceRange> range_guard(owner.diag_range_override,
                                                          override_range);
            llvm::SaveAndRestore<unsigned> depth_guard(owner.default_init_depth,
                                                       owner.default_init_depth + 1);
            auto saved_pre_expr = state.pre_expr_status;
            auto saved_pre_recv = state.pre_receiver_targets;
            auto saved_pre_arg = state.pre_arg_targets;
            FlowState sub_in = state;
            sub_in.pre_expr_status.clear();
            sub_in.pre_receiver_targets.clear();
            sub_in.pre_arg_targets.clear();
            if (active_agg_this) {
                auto erase_this_keys = [](std::set<PointerKey>& set) {
                    for (auto it = set.begin(); it != set.end();) {
                        if (!it->root)
                            it = set.erase(it);
                        else
                            ++it;
                    }
                };
                erase_this_keys(sub_in.proven_nonnull);
                erase_this_keys(sub_in.proven_null);
                erase_this_keys(sub_in.may_be_null);
                sub_in.escaped_obj_keys.erase(PointerKey{});
                sub_in.unknown_obj_ptrs.erase(PointerKey{});
                sub_in.proven_nonnull.insert(active_agg_this->proven_nonnull.begin(),
                                             active_agg_this->proven_nonnull.end());
                sub_in.proven_null.insert(active_agg_this->proven_null.begin(),
                                          active_agg_this->proven_null.end());
                sub_in.may_be_null.insert(active_agg_this->may_be_null.begin(),
                                          active_agg_this->may_be_null.end());
            }
            FlowState sub_exit;
            bool has_normal_exit = false;
            bool cfg_built = false;
            std::set<NonNullContractKey> exc_dirty;
            llvm::SaveAndRestore<const FlowState*> agg_this_guard(active_agg_this, nullptr);
            owner.run_cfg_on_stmt(enclosing_fn, init, sub_in, /*is_fn_body=*/false,
                                  emit_sub_diags, &sub_exit, &has_normal_exit, &cfg_built,
                                  nullptr, nullptr, nullptr,
                                  (!expr_in_sys && sub_exc_dirty) ? &exc_dirty : nullptr);
            if (!expr_in_sys && sub_exc_dirty && !exc_dirty.empty()) {
                sub_exc_dirty->insert(exc_dirty.begin(), exc_dirty.end());
            }
            bool ok = true;
            if (!cfg_built) {
                const bool prev_diag = diagnose;
                diagnose = emit_sub_diags;
                ok = TraverseStmt(init);
                diagnose = prev_diag;
            } else if (has_normal_exit) {
                const bool track_res = is_trackable_ptr_type(die->getType());
                const NullStatus res_st =
                    track_res ? owner.classify_expr(init, sub_exit) : NullStatus::Unchecked;
                state = std::move(sub_exit);
                state.pre_expr_status = std::move(saved_pre_expr);
                state.pre_receiver_targets = std::move(saved_pre_recv);
                state.pre_arg_targets = std::move(saved_pre_arg);
                if (track_res) {
                    state.pre_expr_status[die] = res_st;
                    pre_move_ctor_status.erase(die);
                    pre_move_ctor_status[die] = res_st;
                }
            }
            if (preserve_this || !enclosing_is_method || agg_this_guard.get()) {
                auto erase_this_keys = [](std::set<PointerKey>& set) {
                    for (auto it = set.begin(); it != set.end();) {
                        if (!it->root)
                            it = set.erase(it);
                        else
                            ++it;
                    }
                };
                erase_this_keys(state.proven_nonnull);
                erase_this_keys(state.proven_null);
                erase_this_keys(state.may_be_null);
                if (preserve_this || (agg_this_guard.get() && enclosing_is_method)) {
                    state.proven_nonnull.insert(saved_this_nn.begin(), saved_this_nn.end());
                    state.proven_null.insert(saved_this_null.begin(), saved_this_null.end());
                    state.may_be_null.insert(saved_this_mbn.begin(), saved_this_mbn.end());
                }
                if (agg_this_guard.get()) {
                    if (saved_this_esc) state.escaped_obj_keys.insert(PointerKey{});
                    if (saved_this_unk) state.unknown_obj_ptrs.insert(PointerKey{});
                }
            }
            return ok;
        }

        // Traverse evaluated default argument expressions at the call site so dereferences and
        // side effects inside them participate in the caller's dataflow state.
        bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* dae) {
            if (!dae || owner.default_arg_depth >= 4) return true;
            if (dae != root_stmt && cfg_stmts.count(dae) != 0) return true;
            if (!visited_default_args.insert(dae).second) return true;
            Expr* inner = dae->getExpr();
            if (!inner) return true;
            const auto& sm = owner.context.getSourceManager();
            const SourceLocation expr_loc = sm.getExpansionLoc(inner->getBeginLoc());
            const bool expr_in_sys = expr_loc.isValid() && sm.isInSystemHeader(expr_loc);
            const SourceLocation used = dae->getUsedLocation();
            const SourceRange override_range =
                used.isValid() ? SourceRange(used, used) : owner.diag_range_override;
            const bool emit_sub_diags = diagnose && !expr_in_sys;
            llvm::SaveAndRestore<SourceRange> range_guard(owner.diag_range_override,
                                                          override_range);
            llvm::SaveAndRestore<unsigned> depth_guard(owner.default_arg_depth,
                                                       owner.default_arg_depth + 1);
            auto saved_pre_expr = state.pre_expr_status;
            auto saved_pre_recv = state.pre_receiver_targets;
            auto saved_pre_arg = state.pre_arg_targets;
            FlowState sub_in = state;
            sub_in.pre_expr_status.clear();
            sub_in.pre_receiver_targets.clear();
            sub_in.pre_arg_targets.clear();
            FlowState sub_exit;
            bool has_normal_exit = false;
            bool cfg_built = false;
            std::set<NonNullContractKey> exc_dirty;
            owner.run_cfg_on_stmt(enclosing_fn, inner, sub_in, /*is_fn_body=*/false,
                                  emit_sub_diags, &sub_exit, &has_normal_exit, &cfg_built,
                                  nullptr, nullptr, nullptr,
                                  (!expr_in_sys && sub_exc_dirty) ? &exc_dirty : nullptr);
            if (!expr_in_sys && sub_exc_dirty && !exc_dirty.empty()) {
                sub_exc_dirty->insert(exc_dirty.begin(), exc_dirty.end());
            }
            bool ok = true;
            if (!cfg_built) {
                const bool prev_diag = diagnose;
                diagnose = emit_sub_diags;
                ok = TraverseStmt(inner);
                diagnose = prev_diag;
            } else if (has_normal_exit) {
                const bool track_res = is_trackable_ptr_type(dae->getType());
                const NullStatus res_st =
                    track_res ? owner.classify_expr(inner, sub_exit) : NullStatus::Unchecked;
                state = std::move(sub_exit);
                state.pre_expr_status = std::move(saved_pre_expr);
                state.pre_receiver_targets = std::move(saved_pre_recv);
                state.pre_arg_targets = std::move(saved_pre_arg);
                if (track_res) {
                    state.pre_expr_status[dae] = res_st;
                    pre_move_ctor_status.erase(dae);
                    pre_move_ctor_status[dae] = res_st;
                }
            }
            return ok;
        }

        // Evaluate CXXDefaultArgExpr arguments before pre-order VisitCallExpr/VisitCXXConstructExpr
        // invalidates caller globals or escaped state.
        bool traverse_default_args(Stmt* call) {
            if (!call) return true;
            for (Stmt* child : call->children()) {
                if (auto* dae = dyn_cast_or_null<CXXDefaultArgExpr>(child)) {
                    if (visited_default_args.count(dae) == 0) {
                        if (!TraverseCXXDefaultArgExpr(dae)) return false;
                    }
                }
            }
            return true;
        }

        bool TraverseCallExpr(CallExpr* call) {
            if (!call) return true;
            if (call != root_stmt && cfg_stmts.count(call) != 0) return true;
            if (!traverse_default_args(call)) return false;
            return RecursiveASTVisitor<StmtFlow>::TraverseCallExpr(call);
        }

        bool TraverseCXXMemberCallExpr(CXXMemberCallExpr* call) {
            if (!call) return true;
            if (call != root_stmt && cfg_stmts.count(call) != 0) return true;
            if (!traverse_default_args(call)) return false;
            return RecursiveASTVisitor<StmtFlow>::TraverseCXXMemberCallExpr(call);
        }

        bool TraverseCXXConstructExpr(CXXConstructExpr* ctor) {
            if (!ctor) return true;
            if (ctor != root_stmt && cfg_stmts.count(ctor) != 0) return true;
            if (!traverse_default_args(ctor)) return false;
            return RecursiveASTVisitor<StmtFlow>::TraverseCXXConstructExpr(ctor);
        }

        bool TraverseCXXTemporaryObjectExpr(CXXTemporaryObjectExpr* ctor) {
            if (!ctor) return true;
            if (ctor != root_stmt && cfg_stmts.count(ctor) != 0) return true;
            if (!traverse_default_args(ctor)) return false;
            return RecursiveASTVisitor<StmtFlow>::TraverseCXXTemporaryObjectExpr(ctor);
        }

        // Inline short-circuit && / || and post-order BO_Assign (evaluate RHS before mutating LHS!).
        bool TraverseBinaryOperator(BinaryOperator* bo) {
            if (!bo) return true;
            if (bo != root_stmt && cfg_stmts.count(bo) != 0) return true;
            if (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr) {
                if (!TraverseStmt(bo->getLHS())) return false;
                if (cfg_stmts.count(bo->getRHS()) == 0) {
                    FlowState rhs_state = state;
                    bool rhs_feas = true;
                    owner.refine_condition(bo->getLHS(), bo->getOpcode() == BO_LAnd, rhs_state,
                                           rhs_feas);
                    if (rhs_feas) {
                        StmtFlow rhs_flow(owner, enclosing_fn, rhs_state, diagnose, cfg_stmts,
                                          bo->getRHS(), pre_move_ctor_status, typeid_exempt_derefs,
                                          sub_exc_dirty);
                        rhs_flow.TraverseStmt(bo->getRHS());
                    }
                    FlowState sc_state = state;
                    bool sc_feas = true;
                    owner.refine_condition(bo->getLHS(), bo->getOpcode() != BO_LAnd, sc_state,
                                           sc_feas);
                    if (rhs_feas && sc_feas) {
                        state = std::move(sc_state);
                        merge_state_into(state, rhs_state, /*first=*/false);
                    } else if (rhs_feas) {
                        state = std::move(rhs_state);
                    } else if (sc_feas) {
                        state = std::move(sc_state);
                    }
                }
                return true;
            }
            if (bo->getOpcode() == BO_Assign) {
                // Evaluate RHS and LHS sub-expressions BEFORE mutating LHS in FlowState, so
                // self-referential reassignments like `cur = cur->next` see pre-assignment state.
                if (!TraverseStmt(bo->getRHS())) return false;
                if (!TraverseStmt(bo->getLHS())) return false;
                return VisitBinaryOperator(bo);
            }
            return RecursiveASTVisitor<StmtFlow>::TraverseBinaryOperator(bo);
        }

        // RAV dispatches CompoundAssignOperator (+=, -=, ...) separately from BinaryOperator.
        bool TraverseCompoundAssignOperator(CompoundAssignOperator* bo) {
            if (!bo) return true;
            if (bo != root_stmt && cfg_stmts.count(bo) != 0) return true;
            if ((bo->getOpcode() == BO_AddAssign || bo->getOpcode() == BO_SubAssign) &&
                bo->getLHS()->getType()->isPointerType()) {
                // Evaluate RHS and LHS sub-expressions BEFORE invalidating LHS descendants, so
                // self-referential advances like `s += *s->p` see pre-update state.
                if (!TraverseStmt(bo->getRHS())) return false;
                if (!TraverseStmt(bo->getLHS())) return false;
                return WalkUpFromCompoundAssignOperator(bo);
            }
            return RecursiveASTVisitor<StmtFlow>::TraverseCompoundAssignOperator(bo);
        }

        bool TraverseCXXOperatorCallExpr(CXXOperatorCallExpr* op) {
            if (!op) return true;
            if (op != root_stmt && cfg_stmts.count(op) != 0) return true;
            if (op->getOperator() == OO_Equal && op->getNumArgs() == 2) {
                // Evaluate RHS and LHS sub-expressions BEFORE mutating LHS in FlowState, so
                // self-referential assignments like `s = make_s(*s.p)` observe pre-assignment
                // state. Run non-null argument checks first, then assignment transfer (reading
                // pre-invalidation RHS status for move assignment like `q = std::move(p)`), and
                // finally call-escape invalidation (so `p` is invalidated and self-move/escaped
                // targets remain soundly invalidated).
                if (!TraverseStmt(op->getCallee())) return false;
                if (!TraverseStmt(op->getArg(1))) return false;
                if (!TraverseStmt(op->getArg(0))) return false;
                check_call_nonnull_args(op);
                if (!VisitCXXOperatorCallExpr(op)) return false;
                bool trivial_record_agg_assign = false;
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(op->getDirectCallee());
                    md && md->isTrivial() && op->getArg(0)->getType()->isRecordType()) {
                    const Expr* urhs = unwrap_record_init_expr(op->getArg(1));
                    trivial_record_agg_assign = isa_and_nonnull<InitListExpr>(urhs);
#if LLVM_VERSION_MAJOR >= 16
                    trivial_record_agg_assign =
                        trivial_record_agg_assign || isa_and_nonnull<CXXParenListInitExpr>(urhs);
#endif
                }
                if (!trivial_record_agg_assign && !op->isUnevaluatedBuiltinCall(owner.context)) {
                    invalidate_call_escapes(op);
                }
                return true;
            }
            if (!traverse_default_args(op)) return false;
            return RecursiveASTVisitor<StmtFlow>::TraverseCXXOperatorCallExpr(op);
        }

        bool TraverseConditionalOperator(ConditionalOperator* co) {
            if (!co) return true;
            if (co != root_stmt && cfg_stmts.count(co) != 0) return true;
            if (!TraverseStmt(co->getCond())) return false;
            auto is_in_cfg = [&](const Expr* e) {
                return e && (cfg_stmts.count(e) != 0 || cfg_stmts.count(e->IgnoreParens()) != 0);
            };
            const bool inline_true = !is_in_cfg(co->getTrueExpr());
            const bool inline_false = !is_in_cfg(co->getFalseExpr());
            if (inline_true && inline_false) {
                FlowState t_state = state;
                bool t_feas = true;
                owner.refine_condition(co->getCond(), true, t_state, t_feas);
                if (t_feas) {
                    StmtFlow tf(owner, enclosing_fn, t_state, diagnose, cfg_stmts,
                                co->getTrueExpr(), pre_move_ctor_status, typeid_exempt_derefs,
                                sub_exc_dirty);
                    tf.TraverseStmt(co->getTrueExpr());
                }
                FlowState f_state = state;
                bool f_feas = true;
                owner.refine_condition(co->getCond(), false, f_state, f_feas);
                if (f_feas) {
                    StmtFlow ff(owner, enclosing_fn, f_state, diagnose, cfg_stmts,
                                co->getFalseExpr(), pre_move_ctor_status, typeid_exempt_derefs,
                                sub_exc_dirty);
                    ff.TraverseStmt(co->getFalseExpr());
                }
                const bool capture_res = is_trackable_ptr_type(co->getType());
                const NullStatus t_res =
                    (capture_res && t_feas)
                        ? owner.classify_expr(co->getTrueExpr(), t_state, nullptr,
                                              &pre_move_ctor_status)
                        : NullStatus::Unchecked;
                const NullStatus f_res =
                    (capture_res && f_feas)
                        ? owner.classify_expr(co->getFalseExpr(), f_state, nullptr,
                                              &pre_move_ctor_status)
                        : NullStatus::Unchecked;
                if (t_feas && f_feas) {
                    state = std::move(t_state);
                    merge_state_into(state, f_state, /*first=*/false);
                    if (capture_res) state.pre_expr_status[co] = join_null_status(t_res, f_res);
                } else if (t_feas) {
                    state = std::move(t_state);
                    if (capture_res) state.pre_expr_status[co] = t_res;
                } else if (f_feas) {
                    state = std::move(f_state);
                    if (capture_res) state.pre_expr_status[co] = f_res;
                }
                return true;
            }
            if (inline_true) {
                FlowState t_state = state;
                bool t_feas = true;
                owner.refine_condition(co->getCond(), true, t_state, t_feas);
                if (t_feas) {
                    StmtFlow tf(owner, enclosing_fn, t_state, diagnose, cfg_stmts,
                                co->getTrueExpr(), pre_move_ctor_status, typeid_exempt_derefs,
                                sub_exc_dirty);
                    tf.TraverseStmt(co->getTrueExpr());
                }
            }
            if (inline_false) {
                FlowState f_state = state;
                bool f_feas = true;
                owner.refine_condition(co->getCond(), false, f_state, f_feas);
                if (f_feas) {
                    StmtFlow ff(owner, enclosing_fn, f_state, diagnose, cfg_stmts,
                                co->getFalseExpr(), pre_move_ctor_status, typeid_exempt_derefs,
                                sub_exc_dirty);
                    ff.TraverseStmt(co->getFalseExpr());
                }
            }
            return true;
        }

        bool TraverseBinaryConditionalOperator(BinaryConditionalOperator* bco) {
            if (!bco) return true;
            if (bco != root_stmt && cfg_stmts.count(bco) != 0) return true;
            if (!TraverseStmt(bco->getCommon())) return false;
            const Expr* fe = bco->getFalseExpr();
            const bool inline_false =
                fe && cfg_stmts.count(fe) == 0 && cfg_stmts.count(fe->IgnoreParens()) == 0;
            if (inline_false) {
                FlowState t_state = state;
                bool t_feas = true;
                owner.refine_condition(bco->getCommon(), true, t_state, t_feas);
                FlowState f_state = state;
                bool f_feas = true;
                owner.refine_condition(bco->getCommon(), false, f_state, f_feas);
                if (f_feas) {
                    StmtFlow ff(owner, enclosing_fn, f_state, diagnose, cfg_stmts,
                                bco->getFalseExpr(), pre_move_ctor_status, typeid_exempt_derefs,
                                sub_exc_dirty);
                    ff.TraverseStmt(bco->getFalseExpr());
                }
                const bool capture_res = is_trackable_ptr_type(bco->getType());
                const NullStatus t_res =
                    (capture_res && t_feas)
                        ? owner.classify_expr(bco->getCommon(), t_state, nullptr,
                                              &pre_move_ctor_status)
                        : NullStatus::Unchecked;
                const NullStatus f_res =
                    (capture_res && f_feas)
                        ? owner.classify_expr(bco->getFalseExpr(), f_state, nullptr,
                                              &pre_move_ctor_status)
                        : NullStatus::Unchecked;
                if (t_feas && f_feas) {
                    state = std::move(t_state);
                    merge_state_into(state, f_state, /*first=*/false);
                    if (capture_res) state.pre_expr_status[bco] = join_null_status(t_res, f_res);
                } else if (t_feas) {
                    state = std::move(t_state);
                    if (capture_res) state.pre_expr_status[bco] = t_res;
                } else if (f_feas) {
                    state = std::move(f_state);
                    if (capture_res) state.pre_expr_status[bco] = f_res;
                }
            }
            return true;
        }

        bool VisitDeclStmt(DeclStmt* ds) {
            for (Decl* d : ds->decls()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) continue;
                const Expr* init = vd->getInit();

                // Track local lambda reference captures (variables and `this`) and by-value
                // pointer captures (snapshotting aliased pointee targets at capture time).
                if (init) {
                    if (const auto* lam = unwrap_lambda_expr(init)) {
                        FlowState::PtrCaptureSnapshot ptr_snap;
                        unsigned idx = 0;
                        for (const LambdaCapture& cap : lam->captures()) {
                            const Expr* cinit = lam->capture_init_begin()[idx++];
                            if (cap.capturesThis()) {
                                PointerKey this_key;
                                this_key.root = nullptr;
                                state.lambda_ref_captures[vd].insert(this_key);
                                continue;
                            }
                            if (cap.getCaptureKind() == LCK_ByRef && cap.capturesVariable()) {
                                PointerKey ck;
                                if (lam->isInitCapture(&cap) && cinit) {
                                    const auto* cv =
                                        dyn_cast_or_null<VarDecl>(cap.getCapturedVar());
                                    const Expr* target = unwrap_rvalue_ref_expr(cinit);
                                    if (target) {
                                        std::set<PointerKey> targets;
                                        bool has_unknown = false;
                                        collect_ref_target_keys(target, state, targets,
                                                                has_unknown);
                                        const QualType nonref_ty =
                                            cv ? cv->getType().getNonReferenceType()
                                               : target->getType();
                                        const bool is_const = cv && nonref_ty.isConstQualified();
                                        if (is_const && nonref_ty->isRecordType()) {
                                            ptr_snap.const_obj_targets.insert(targets.begin(),
                                                                              targets.end());
                                            if (has_unknown) ptr_snap.unknown_const_obj = true;
                                        } else if (!is_const) {
                                            state.lambda_ref_captures[vd].insert(targets.begin(),
                                                                                 targets.end());
                                            if (has_unknown) {
                                                if (is_trackable_ptr_type(nonref_ty)) {
                                                    ptr_snap.unknown_ptr_slot = true;
                                                } else if (nonref_ty->isRecordType()) {
                                                    ptr_snap.unknown_mut_obj = true;
                                                }
                                            }
                                        }
                                    }
                                    continue;
                                }
                                if (const auto* cv =
                                        dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                                    auto rit = state.ref_aliases.find(cv);
                                    if (rit != state.ref_aliases.end()) {
                                        ck = rit->second;
                                    } else {
                                        ck.root = cv;
                                    }
                                    state.lambda_ref_captures[vd].insert(ck);
                                }
                                continue;
                            }
                            if (cap.getCaptureKind() == LCK_ByCopy && cap.capturesVariable()) {
                                if (lam->isInitCapture(&cap) && cinit) {
                                    if (const auto* cv =
                                            dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                                        snapshot_ptr_capture_from_init(cv->getType(), cinit,
                                                                       ptr_snap);
                                    }
                                    continue;
                                }
                                if (const auto* cv =
                                        dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                                    snapshot_ptr_capture_from_var(cv, ptr_snap);
                                }
                            }
                        }
                        if (!ptr_snap.empty()) {
                            state.lambda_ptr_captures[vd] = std::move(ptr_snap);
                        }
                    } else if (!vd->getType()->isReferenceType()) {
                        copy_lambda_captures_from_expr(vd, init);
                    }
                }

                // Track local lvalue/rvalue reference aliases `T*& ref = p;` / `S& ref = s;` /
                // `S& ref = *sp;` / `S&& r = std::move(s);` / `int*&& rp = std::move(p);` /
                // `T*& r = c ? p : q;` / `S& r = c ? s1 : s2;` / `T*& r = pick_ref(&p);`.
                if (vd->getType()->isReferenceType() && init) {
                    if (vd->getType().getNonReferenceType()->isRecordType()) {
                        const Expr* ext = init;
                        while (ext) {
                            if (const auto* pe = dyn_cast<ParenExpr>(ext))
                                ext = pe->getSubExpr();
                            else if (const auto* ewc = dyn_cast<ExprWithCleanups>(ext))
                                ext = ewc->getSubExpr();
                            else if (const auto* imp = dyn_cast<ImplicitCastExpr>(ext))
                                ext = imp->getSubExpr();
                            else
                                break;
                        }
                        if (const auto* mte = dyn_cast_or_null<MaterializeTemporaryExpr>(ext);
                            mte && mte->getExtendingDecl() == vd) {
                            owner.record_obj_nonnull_contracts(PointerKey{vd, {}}, mte, state, 0);
                        }
                    }
                    const Expr* ref_init = vd->getType()->isRValueReferenceType()
                                               ? unwrap_rvalue_ref_expr(init)
                                               : init;
                    if (!vd->getType().getNonReferenceType().isConstQualified() &&
                        is_trackable_ptr_type(vd->getType())) {
                        std::set<NonNullContractKey> ckeys;
                        owner.collect_nonnull_contract_keys(ref_init, state, ckeys);
                        if (!ckeys.empty()) {
                            state.ref_nonnull_contracts[vd].insert(ckeys.begin(), ckeys.end());
                        }
                    }
                    std::set<PointerKey> targets;
                    bool has_unknown = false;
                    collect_ref_target_keys(ref_init, state, targets, has_unknown);
                    if (!has_unknown && targets.size() == 1) {
                        state.ref_aliases[vd] = *targets.begin();
                    } else if (is_trackable_ptr_type(vd->getType())) {
                        if (!targets.empty()) {
                            state.multi_ref_aliases[vd].insert(targets.begin(), targets.end());
                        }
                        if (has_unknown) {
                            state.unknown_ref_vars.insert(vd);
                        }
                        if (diagnose && is_decl_annotated_nonnull(vd, vd->getType())) {
                            owner.check_nonnull_expr(
                                init, init->getSourceRange(), state,
                                "initialization of SAFECPP_NONNULL variable '" +
                                    vd->getNameAsString() + "'",
                                &pre_move_ctor_status);
                        }
                        PointerKey rk;
                        rk.root = vd;
                        set_key_status(
                            state, rk,
                            owner.classify_expr(init, state, nullptr, &pre_move_ctor_status));
                    } else if (vd->getType().getNonReferenceType()->isRecordType()) {
                        PointerKey rk;
                        rk.root = vd;
                        if (!targets.empty()) {
                            state.obj_ptr_aliases[rk].insert(targets.begin(), targets.end());
                        }
                        if (has_unknown) {
                            state.unknown_obj_ptrs.insert(rk);
                        }
                    }
                    continue;
                }

                // Track non-const void* aliases (`void* buf = &p_slot;` / `void* buf = &s;`) so
                // subsequent writes such as placement `new (buf)` invalidate the aliased target.
                if (vd->getType()->isPointerType() &&
                    vd->getType()->getPointeeType()->isVoidType() &&
                    !vd->getType()->getPointeeType().isConstQualified() && init) {
                    const Expr* stripped = strip_trivial_wrappers(init);
                    if (const auto* imp = dyn_cast_or_null<ImplicitCastExpr>(stripped);
                        imp && imp->getCastKind() == CK_BitCast) {
                        stripped = strip_trivial_wrappers(imp->getSubExpr());
                    }
                    if (const auto* uo = dyn_cast_or_null<UnaryOperator>(stripped);
                        uo && uo->getOpcode() == UO_AddrOf) {
                        if (is_trackable_ptr_type(uo->getSubExpr()->getType())) {
                            std::set<NonNullContractKey> ckeys;
                            owner.collect_nonnull_contract_keys(uo->getSubExpr(), state, ckeys);
                            if (!ckeys.empty()) {
                                state.ptr_slot_nonnull_contracts[vd].insert(ckeys.begin(),
                                                                            ckeys.end());
                            }
                        }
                        PointerKey target;
                        if (extract_pointer_key_raw(uo->getSubExpr(), state, target)) {
                            const QualType t_ty = uo->getSubExpr()->getType();
                            if (is_trackable_ptr_type(t_ty)) {
                                state.ptr_slot_aliases[vd].insert(target);
                                state.escaped_keys.insert(target);
                                if (t_ty->isPointerType() &&
                                    t_ty->getPointeeType()->isRecordType()) {
                                    if (!t_ty->getPointeeType().isConstQualified()) {
                                        record_escape_obj_and_aliases(
                                            target, has_arrow_or_deref(uo->getSubExpr()));
                                    } else {
                                        record_const_escape_obj_and_aliases(
                                            target, has_arrow_or_deref(uo->getSubExpr()));
                                    }
                                }
                            } else if (t_ty->isRecordType()) {
                                record_escape_obj_and_aliases(target,
                                                              has_arrow_or_deref(uo->getSubExpr()));
                            }
                        }
                    }
                }

                // Track pointer-to-pointer / pointer-to-member-pointer aliases `T** pp = &p;`.
                if (vd->getType()->isPointerType() &&
                    (vd->getType()->getPointeeType()->isPointerType() ||
                     vd->getType()->getPointeeType()->isMemberPointerType()) &&
                    init) {
                    const Expr* stripped = strip_trivial_wrappers(init);
                    if (const auto* uo = dyn_cast_or_null<UnaryOperator>(stripped);
                        uo && uo->getOpcode() == UO_AddrOf) {
                        if (is_trackable_ptr_type(uo->getSubExpr()->getType())) {
                            std::set<NonNullContractKey> ckeys;
                            owner.collect_nonnull_contract_keys(uo->getSubExpr(), state, ckeys);
                            if (!ckeys.empty()) {
                                state.ptr_slot_nonnull_contracts[vd].insert(ckeys.begin(),
                                                                            ckeys.end());
                            }
                        }
                        PointerKey target;
                        if (extract_pointer_key_raw(uo->getSubExpr(), state, target)) {
                            state.ptr_slot_aliases[vd].insert(target);
                            state.unknown_ptr_slots.erase(vd);
                            state.escaped_keys.insert(target);
                            const QualType t_ty = uo->getSubExpr()->getType();
                            if (t_ty->isPointerType() &&
                                t_ty->getPointeeType()->isRecordType()) {
                                if (!t_ty->getPointeeType().isConstQualified()) {
                                    record_escape_obj_and_aliases(
                                        target, has_arrow_or_deref(uo->getSubExpr()));
                                } else {
                                    record_const_escape_obj_and_aliases(
                                        target, has_arrow_or_deref(uo->getSubExpr()));
                                }
                            }
                        } else {
                            state.unknown_ptr_slots.insert(vd);
                            std::set<PointerKey> esc_targets;
                            bool esc_unknown = false;
                            collect_ref_target_keys(uo->getSubExpr(), state, esc_targets,
                                                    esc_unknown);
                            const bool allow_esc = has_arrow_or_deref(uo->getSubExpr());
                            const QualType t_ty = uo->getSubExpr()->getType();
                            for (const PointerKey& et : esc_targets) {
                                if (is_pure_record_key(et)) {
                                    record_escape_obj_and_aliases(et, allow_esc);
                                } else {
                                    record_escape_key_and_aliases(et, allow_esc);
                                    if (t_ty->isPointerType() &&
                                        t_ty->getPointeeType()->isRecordType()) {
                                        if (!t_ty->getPointeeType().isConstQualified()) {
                                            record_escape_obj_and_aliases(et, allow_esc);
                                        } else {
                                            record_const_escape_obj_and_aliases(et, allow_esc);
                                        }
                                    }
                                }
                            }
                        }
                    } else if (!is_null_pointer_literal(owner.context, init)) {
                        PointerKey rhs_key;
                        if (extract_pointer_key_raw(init, state, rhs_key) && rhs_key.root &&
                            rhs_key.fields.empty()) {
                            if (auto cit = state.ptr_slot_nonnull_contracts.find(rhs_key.root);
                                cit != state.ptr_slot_nonnull_contracts.end()) {
                                state.ptr_slot_nonnull_contracts[vd].insert(cit->second.begin(),
                                                                            cit->second.end());
                            }
                            auto sit = state.ptr_slot_aliases.find(rhs_key.root);
                            if (sit != state.ptr_slot_aliases.end()) {
                                state.ptr_slot_aliases[vd].insert(sit->second.begin(),
                                                                  sit->second.end());
                            }
                            if (sit == state.ptr_slot_aliases.end() ||
                                state.unknown_ptr_slots.count(rhs_key.root) != 0) {
                                state.unknown_ptr_slots.insert(vd);
                            }
                        } else {
                            state.unknown_ptr_slots.insert(vd);
                        }
                    }
                }

                const QualType elem_ty = owner.unwrap_nonzero_array_type(vd->getType());
                if (vd->hasGlobalStorage() &&
                    vd->isThisDeclarationADefinition() != VarDecl::DeclarationOnly &&
                    !elem_ty.isNull() && elem_ty->isRecordType() && diagnose &&
                    (!init || !is_zero_init_ctor_expr(init))) {
                    owner.check_implicit_zero_init_record(vd);
                }

                if ((vd->getType()->isRecordType() || vd->getType()->isArrayType()) && init) {
                    PointerKey rec_key;
                    rec_key.root = vd;
                    owner.record_obj_nonnull_contracts(rec_key, init, state, /*depth=*/0);
                } else if (vd->getType()->isPointerType() &&
                           vd->getType()->getPointeeType()->isRecordType() && init) {
                    std::set<NonNullContractKey> pkeys;
                    owner.collect_expr_nonnull_contracts(init, QualType{}, state, pkeys, 0);
                    if (!pkeys.empty()) {
                        state.obj_nonnull_contracts[PointerKey{vd, {}}].insert(pkeys.begin(),
                                                                               pkeys.end());
                    }
                }
                if (vd->getType()->isRecordType() && init) {
                    PointerKey rec_key;
                    rec_key.root = vd;
                    transfer_record_init_statuses(rec_key, init, /*depth=*/0);
                    if (isa<DecompositionDecl>(vd)) {
                        if (const auto* ctor =
                                dyn_cast_or_null<CXXConstructExpr>(unwrap_record_init_expr(init));
                            ctor && ctor->getNumArgs() >= 1 && ctor->getConstructor() &&
                            (ctor->getConstructor()->isCopyConstructor() ||
                             ctor->getConstructor()->isMoveConstructor())) {
                            PointerKey src_rec;
                            if (extract_pointer_key_raw(ctor->getArg(0), state, src_rec)) {
                                const unsigned src_fields =
                                    static_cast<unsigned>(src_rec.fields.size());
                                size_t src_pending_steps = 0;
                                for (const auto& [bidx, brd] : src_rec.base_steps) {
                                    (void)brd;
                                    if (bidx == src_fields) ++src_pending_steps;
                                }
                                const CXXRecordDecl* decomp_rec =
                                    vd->getType().getNonReferenceType()->getAsCXXRecordDecl();
                                auto copy_descendants = [&](const std::set<PointerKey>& src_set,
                                                            std::set<PointerKey>& dst_set) {
                                    std::vector<PointerKey> to_add;
                                    for (const PointerKey& k : src_set) {
                                        if (!k.has_prefix(src_rec) ||
                                            k.fields.size() <= src_fields) {
                                            continue;
                                        }
                                        PointerKey nk = rec_key;
                                        for (size_t i = src_fields; i < k.fields.size(); ++i) {
                                            nk.fields.push_back(k.fields[i]);
                                        }
                                        size_t skipped = 0;
                                        llvm::SmallVector<const CXXRecordDecl*, 4> rem_at_src;
                                        for (const auto& [bidx, brd] : k.base_steps) {
                                            if (bidx == src_fields) {
                                                if (skipped < src_pending_steps) {
                                                    ++skipped;
                                                } else {
                                                    rem_at_src.push_back(brd);
                                                }
                                            }
                                        }
                                        if (!rem_at_src.empty() && decomp_rec &&
                                            has_ambiguous_base(decomp_rec, rem_at_src.back())) {
                                            const unsigned dst_idx =
                                                static_cast<unsigned>(rec_key.fields.size());
                                            for (const CXXRecordDecl* brd : rem_at_src) {
                                                nk.base_steps.push_back({dst_idx, brd});
                                            }
                                        }
                                        for (const auto& [bidx, brd] : k.base_steps) {
                                            if (bidx > src_fields) {
                                                nk.base_steps.push_back(
                                                    {static_cast<unsigned>(bidx - src_fields +
                                                                           rec_key.fields.size()),
                                                     brd});
                                            }
                                        }
                                        to_add.push_back(std::move(nk));
                                    }
                                    dst_set.insert(to_add.begin(), to_add.end());
                                };
                                copy_descendants(state.proven_nonnull, state.proven_nonnull);
                                copy_descendants(state.proven_null, state.proven_null);
                                copy_descendants(state.may_be_null, state.may_be_null);
                            }
                        }
                    }
                }

                if (init && diagnose && vd->hasGlobalStorage() &&
                    vd->isThisDeclarationADefinition() != VarDecl::DeclarationOnly &&
                    vd->getType()->isPointerType()) {
                    owner.check_nonnull_addr_leak(init, vd->getType(), init->getSourceRange(),
                                                  state);
                }

                if (!is_trackable_ptr_type(vd->getType())) {
                    if (!init && vd->hasGlobalStorage() &&
                        vd->isThisDeclarationADefinition() != VarDecl::DeclarationOnly &&
                        !elem_ty.isNull() && is_trackable_ptr_type(elem_ty) && diagnose &&
                        is_decl_annotated_nonnull(vd, vd->getType())) {
                        owner.report(
                            SourceRange(vd->getLocation(), vd->getLocation()),
                            "definite null pointer implicit zero-initialization of "
                            "SAFECPP_NONNULL variable '" +
                                vd->getNameAsString() + "'");
                    }
                    continue;
                }

                PointerKey key;
                key.root = vd;
                if (!init) {
                    // Static/global locals are implicitly zero-initialized to null; default-
                    // constructed smart pointers / nullable_ptrs are also null; uninitialized raw
                    // automatic pointers are unchecked (and caught by definite-init gate too).
                    if (vd->hasGlobalStorage() &&
                        vd->isThisDeclarationADefinition() != VarDecl::DeclarationOnly) {
                        if (diagnose && is_decl_annotated_nonnull(vd, vd->getType())) {
                            owner.report(
                                SourceRange(vd->getLocation(), vd->getLocation()),
                                "definite null pointer implicit zero-initialization of "
                                "SAFECPP_NONNULL variable '" +
                                    vd->getNameAsString() + "'");
                        }
                        set_key_status(state, key, NullStatus::ProvenNull);
                    } else if (is_smart_ptr_type(vd->getType()) ||
                               is_nullable_ptr_type(vd->getType())) {
                        set_key_status(state, key, NullStatus::ProvenNull);
                    } else {
                        set_key_status(state, key, NullStatus::Unchecked);
                    }
                    continue;
                }

                // Initializing a SAFECPP_NONNULL / _Nonnull local variable requires a non-null init.
                if (diagnose && is_decl_annotated_nonnull(vd, vd->getType())) {
                    owner.check_nonnull_expr(init, init->getSourceRange(), state,
                                             "initialization of SAFECPP_NONNULL variable '" +
                                                 vd->getNameAsString() + "'",
                                             &pre_move_ctor_status);
                }
                const NullStatus init_st =
                    owner.classify_expr(init, state, nullptr, &pre_move_ctor_status);
                set_key_status(state, key, init_st);
                record_obj_ptr_init_or_assign(key, vd->getType(), init, /*is_reassign=*/false);
            }
            return true;
        }

        bool VisitUnaryOperator(UnaryOperator* uo) {
            if (!uo) return true;
            if (uo->getOpcode() == UO_Deref) {
                if (diagnose && uo->getSubExpr()->getType()->isPointerType() &&
                    (!typeid_exempt_derefs || typeid_exempt_derefs->count(uo) == 0)) {
                    owner.check_nonnull_expr(uo->getSubExpr(), uo->getSourceRange(), state,
                                             "dereference", &pre_move_ctor_status);
                }
                return true;
            }
            if (uo->getOpcode() == UO_PreInc || uo->getOpcode() == UO_PostInc ||
                uo->getOpcode() == UO_PreDec || uo->getOpcode() == UO_PostDec) {
                if (uo->getSubExpr()->getType()->isPointerType()) {
                    if (diagnose &&
                        owner.classify_expr(uo->getSubExpr(), state, nullptr,
                                            &pre_move_ctor_status) == NullStatus::ProvenNull) {
                        owner.report(uo->getSourceRange(),
                                     "pointer increment/decrement on definite null pointer " +
                                         describe_expr(uo->getSubExpr(), state));
                    }
                    invalidate_advanced_pointer(uo->getSubExpr());
                }
            }
            return true;
        }

        bool VisitMemberExpr(MemberExpr* me) {
            if (!me) return true;
            if (me->isArrow() && diagnose) {
                const ValueDecl* member = me->getMemberDecl();
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(member);
                    md && md->isStatic()) {
                    return true;
                }
                if (const auto* vd = dyn_cast_or_null<VarDecl>(member);
                    vd && vd->isStaticDataMember()) {
                    return true;
                }
                if (isa_and_nonnull<EnumConstantDecl>(member)) {
                    return true;
                }
                const Expr* base = me->getBase();
                // VisitCXXOperatorCallExpr already diagnoses smart-pointer operator->().
                if (const auto* op =
                        dyn_cast_or_null<CXXOperatorCallExpr>(strip_trivial_wrappers(base));
                    op && op->getOperator() == OO_Arrow && op->getNumArgs() == 1 &&
                    is_smart_ptr_type(op->getArg(0)->IgnoreParenImpCasts()->getType())) {
                    return true;
                }
                if (base && base->getType()->isPointerType() &&
                    !isa<CXXThisExpr>(strip_trivial_wrappers(base))) {
                    owner.check_nonnull_expr(base, me->getSourceRange(), state, "member access",
                                             &pre_move_ctor_status);
                }
            }
            return true;
        }

        bool VisitArraySubscriptExpr(ArraySubscriptExpr* arr) {
            if (!arr || !diagnose) return true;
            const Expr* base = arr->getBase();
            if (!base) return true;
            const Expr* raw_base = base->IgnoreParenImpCasts();
            // Direct array subscript `buf[i]` (where `buf` is a ConstantArrayType / array) is not
            // a pointer dereference; `p[i]` where `p` is a pointer IS a dereference.
            if (raw_base->getType()->isPointerType()) {
                owner.check_nonnull_expr(base, arr->getSourceRange(), state, "subscript",
                                         &pre_move_ctor_status);
            }
            return true;
        }

        static bool key_is_nonnull_contract(const PointerKey& k, std::string& reason_out) {
            if (k.fields.empty()) {
                if (k.root && is_decl_annotated_nonnull(k.root, k.root->getType())) {
                    reason_out = "assignment to SAFECPP_NONNULL variable '" +
                                 k.root->getNameAsString() + "'";
                    return true;
                }
                return false;
            }
            const FieldDecl* fd = k.fields.back();
            if (fd && is_decl_annotated_nonnull(fd, fd->getType())) {
                reason_out =
                    "assignment to SAFECPP_NONNULL field '" + fd->getNameAsString() + "'";
                return true;
            }
            return false;
        }

        void check_nonnull_targets(const std::set<PointerKey>& targets,
                                   const Expr* rhs,
                                   SourceRange range,
                                   bool& checked_nn) {
            if (!diagnose || checked_nn) return;
            for (const PointerKey& tk : targets) {
                std::string reason;
                if (!key_is_nonnull_contract(tk, reason)) continue;
                owner.check_nonnull_expr(rhs, range, state, reason, &pre_move_ctor_status);
                checked_nn = true;
                break;
            }
        }

        bool VisitBinaryOperator(BinaryOperator* bo) {
            if (!bo) return true;
            const BinaryOperatorKind op = bo->getOpcode();

            // Pointer-to-member dereference `p->*pm` and `obj.*pm`.
            if ((op == BO_PtrMemI || op == BO_PtrMemD) && diagnose) {
                if (op == BO_PtrMemI) {
                    owner.check_nonnull_expr(bo->getLHS(), bo->getSourceRange(), state,
                                             "pointer-to-member dereference",
                                             &pre_move_ctor_status);
                }
                owner.check_nonnull_expr(bo->getRHS(), bo->getSourceRange(), state,
                                         "member pointer dereference", &pre_move_ctor_status);
                return true;
            }

            // Definite null pointer arithmetic `p + k` / `p - k` / `p += k` / `p -= k` (k != 0).
            if (op == BO_Add || op == BO_Sub || op == BO_AddAssign || op == BO_SubAssign) {
                const Expr* ptr_op = nullptr;
                const Expr* int_op = nullptr;
                if (bo->getLHS()->getType()->isPointerType() &&
                    bo->getRHS()->getType()->isIntegerType()) {
                    ptr_op = bo->getLHS();
                    int_op = bo->getRHS();
                } else if (op == BO_Add && bo->getRHS()->getType()->isPointerType() &&
                           bo->getLHS()->getType()->isIntegerType()) {
                    ptr_op = bo->getRHS();
                    int_op = bo->getLHS();
                }
                if (ptr_op && diagnose && !is_zero_int_constant(owner.context, int_op)) {
                    if (owner.classify_expr(ptr_op, state, nullptr, &pre_move_ctor_status) ==
                        NullStatus::ProvenNull) {
                        owner.report(bo->getSourceRange(),
                                     "pointer arithmetic on definite null pointer " +
                                         describe_expr(ptr_op, state));
                    }
                }
                if (ptr_op && (op == BO_AddAssign || op == BO_SubAssign) &&
                    !is_zero_int_constant(owner.context, int_op)) {
                    invalidate_advanced_pointer(ptr_op);
                }
            }

            // Assignment `lhs = rhs`.
            if (op == BO_Assign) {
                const Expr* lhs = strip_lvalue_wrappers(bo->getLHS());
                if (!lhs) return true;
                const Expr* rhs = bo->getRHS();

                // Indirect pointer write `*pp = rhs` / `pp[i] = rhs` / `*slot = rhs` /
                // `slot.ref() = rhs`: invalidate aliased pointer variables and update
                // object-pointer alias targets.
                const Expr* indirect_slot_sub = nullptr;
                bool indirect_is_zero_idx = true;
                if (lhs->getType()->isPointerType() || lhs->getType()->isMemberPointerType()) {
                    const Expr* sub_base = nullptr;
                    const Expr* sub_idx = nullptr;
                    if (const auto* deref = dyn_cast<UnaryOperator>(lhs);
                        deref && deref->getOpcode() == UO_Deref) {
                        indirect_slot_sub = deref->getSubExpr();
                    } else if (extract_ptr_subscript(lhs, sub_base, sub_idx)) {
                        indirect_slot_sub = sub_base;
                        indirect_is_zero_idx = is_zero_int_constant(owner.context, sub_idx);
                    } else if (const auto* op_deref = dyn_cast<CXXOperatorCallExpr>(lhs);
                               op_deref && op_deref->getOperator() == OO_Star &&
                               op_deref->getNumArgs() == 1) {
                        const Expr* inner = op_deref->getArg(0)->IgnoreParenImpCasts();
                        if (inner && (is_smart_ptr_type(inner->getType()) ||
                                      is_non_null_wrapper_type(inner->getType()))) {
                            indirect_slot_sub = inner;
                        }
                    } else if (const auto* mc = dyn_cast<CXXMemberCallExpr>(lhs);
                               mc && mc->getMethodDecl() && mc->getMethodDecl()->getIdentifier() &&
                               mc->getMethodDecl()->getName() == "ref") {
                        const Expr* inner = mc->getImplicitObjectArgument();
                        if (inner) inner = inner->IgnoreParenImpCasts();
                        if (inner && is_non_null_wrapper_type(inner->getType())) {
                            indirect_slot_sub = inner;
                        }
                    }
                }
                if (indirect_slot_sub) {
                    const NullStatus rhs_st =
                        owner.classify_expr(rhs, state, nullptr, &pre_move_ctor_status);
                    PointerKey slot_key;
                    const bool has_slot_key =
                        indirect_is_zero_idx && extract_pointer_key_raw(lhs, state, slot_key);
                    PointerKey pp_key;
                    std::set<PointerKey> pp_targets;
                    bool is_unknown_pp = true;
                    const FlowState::ArgAliasSnapshot* pre_slot_snap = nullptr;
                    if (auto sit = state.pre_arg_targets.find(indirect_slot_sub);
                        sit != state.pre_arg_targets.end()) {
                        pre_slot_snap = &sit->second;
                    } else if (const Expr* stripped = strip_trivial_wrappers(indirect_slot_sub);
                               stripped && stripped != indirect_slot_sub) {
                        if (auto sit = state.pre_arg_targets.find(stripped);
                            sit != state.pre_arg_targets.end()) {
                            pre_slot_snap = &sit->second;
                        }
                    }
                    if (pre_slot_snap &&
                        (!pre_slot_snap->slot_targets.empty() || pre_slot_snap->slot_has_unknown)) {
                        pp_targets = pre_slot_snap->slot_targets;
                        is_unknown_pp = !indirect_is_zero_idx || pre_slot_snap->slot_has_unknown;
                    } else if (extract_pointer_key_raw(indirect_slot_sub, state, pp_key) &&
                               pp_key.root && pp_key.fields.empty()) {
                        auto it = state.ptr_slot_aliases.find(pp_key.root);
                        if (it != state.ptr_slot_aliases.end()) {
                            pp_targets = it->second;
                            is_unknown_pp = !indirect_is_zero_idx ||
                                            (state.unknown_ptr_slots.count(pp_key.root) != 0);
                        }
                    }
                    std::set<NonNullContractKey> pp_ckeys;
                    if (pp_key.root && pp_key.fields.empty()) {
                        if (auto cit = state.ptr_slot_nonnull_contracts.find(pp_key.root);
                            cit != state.ptr_slot_nonnull_contracts.end()) {
                            pp_ckeys = cit->second;
                        }
                    }
                    bool checked_nn = false;
                    check_nonnull_targets(pp_targets, rhs, bo->getSourceRange(), checked_nn);
                    if (diagnose && !checked_nn && !pp_ckeys.empty()) {
                        const NonNullContractKey& ck = *pp_ckeys.begin();
                        std::string kind;
                        const std::string label = describe_nonnull_contract(ck, kind);
                        owner.check_nonnull_expr(rhs, bo->getSourceRange(), state,
                                                 "assignment to SAFECPP_NONNULL " + kind + " '" +
                                                     label + "'",
                                                 &pre_move_ctor_status);
                        checked_nn = true;
                    }
                    if (rhs_st != NullStatus::ProvenNonNull && !pp_ckeys.empty()) {
                        const bool in_ctor = enclosing_fn && isa<CXXConstructorDecl>(enclosing_fn);
                        for (const auto& ck : pp_ckeys) {
                            if (ck.is_array_elem || in_ctor) {
                                state.dirty_nonnull_contracts.insert(ck);
                            }
                        }
                    }
                    if (diagnose) {
                        owner.check_nonnull_addr_leak(rhs, lhs->getType(), bo->getSourceRange(),
                                                      state);
                    }
                    for (const auto& target : pp_targets) {
                        invalidate_key_and_aliases(state, target, nullptr,
                                                   /*allow_escaped_fallback=*/true);
                    }
                    if (is_unknown_pp) {
                        const std::set<PointerKey> esc_keys = state.escaped_keys;
                        for (const auto& esc : esc_keys) {
                            invalidate_key_and_aliases(state, esc, nullptr,
                                                       /*allow_escaped_fallback=*/true);
                        }
                        const std::set<PointerKey> esc_objs = state.escaped_obj_keys;
                        for (const auto& obj : esc_objs) {
                            invalidate_descendants_and_aliases(state, obj,
                                                               /*allow_escaped_fallback=*/false,
                                                               /*mutable_only=*/false);
                        }
                        const std::set<PointerKey> cesc_objs = state.const_escaped_obj_keys;
                        for (const auto& obj : cesc_objs) {
                            invalidate_descendants_and_aliases(state, obj,
                                                               /*allow_escaped_fallback=*/false,
                                                               /*mutable_only=*/true);
                        }
                        const std::set<PointerKey> unk_objs = state.unknown_obj_ptrs;
                        for (const auto& obj : unk_objs) {
                            invalidate_descendants_and_aliases(state, obj,
                                                               /*allow_escaped_fallback=*/false,
                                                               /*mutable_only=*/false);
                        }
                        invalidate_mutable_globals(state);
                    }
                    invalidate_all_deref_keys(state, nullptr);
                    if (lhs->getType()->isPointerType() &&
                        lhs->getType()->getPointeeType()->isRecordType()) {
                        if (!is_unknown_pp && pp_targets.size() == 1) {
                            record_obj_ptr_init_or_assign(*pp_targets.begin(), lhs->getType(), rhs,
                                                          /*is_reassign=*/true);
                        } else {
                            for (const auto& target : pp_targets) {
                                union_obj_ptr_aliases_from_rhs(target, lhs->getType(), rhs);
                            }
                            if (is_unknown_pp) {
                                const std::set<PointerKey> esc_keys = state.escaped_keys;
                                for (const auto& esc : esc_keys) {
                                    if (is_record_ptr_key(esc)) {
                                        union_obj_ptr_aliases_from_rhs(esc, lhs->getType(), rhs);
                                    }
                                }
                            }
                        }
                    }
                    record_ptr_rhs_escape(rhs, lhs->getType());
                    if (has_slot_key) {
                        set_key_status(state, slot_key, rhs_st);
                    }
                    return true;
                }

                // Track non-const void* reassignment (`buf = &p_slot;` / `buf = &s;`).
                if (lhs->getType()->isPointerType() &&
                    lhs->getType()->getPointeeType()->isVoidType() &&
                    !lhs->getType()->getPointeeType().isConstQualified()) {
                    PointerKey vk;
                    if (extract_pointer_key_raw(lhs, state, vk) && vk.root && vk.fields.empty()) {
                        const Expr* rstrip = strip_trivial_wrappers(rhs);
                        if (const auto* imp = dyn_cast_or_null<ImplicitCastExpr>(rstrip);
                            imp && imp->getCastKind() == CK_BitCast) {
                            rstrip = strip_trivial_wrappers(imp->getSubExpr());
                        }
                        if (const auto* uo = dyn_cast_or_null<UnaryOperator>(rstrip);
                            uo && uo->getOpcode() == UO_AddrOf) {
                            if (is_trackable_ptr_type(uo->getSubExpr()->getType())) {
                                std::set<NonNullContractKey> ckeys;
                                owner.collect_nonnull_contract_keys(uo->getSubExpr(), state, ckeys);
                                if (!ckeys.empty()) {
                                    state.ptr_slot_nonnull_contracts[vk.root].insert(ckeys.begin(),
                                                                                     ckeys.end());
                                }
                            }
                            PointerKey tgt;
                            if (extract_pointer_key_raw(uo->getSubExpr(), state, tgt)) {
                                const QualType t_ty = uo->getSubExpr()->getType();
                                if (is_trackable_ptr_type(t_ty)) {
                                    state.ptr_slot_aliases[vk.root].insert(tgt);
                                    state.escaped_keys.insert(tgt);
                                    if (t_ty->isPointerType() &&
                                        t_ty->getPointeeType()->isRecordType()) {
                                        if (!t_ty->getPointeeType().isConstQualified()) {
                                            record_escape_obj_and_aliases(
                                                tgt, has_arrow_or_deref(uo->getSubExpr()));
                                        } else {
                                            record_const_escape_obj_and_aliases(
                                                tgt, has_arrow_or_deref(uo->getSubExpr()));
                                        }
                                    }
                                } else if (t_ty->isRecordType()) {
                                    record_escape_obj_and_aliases(
                                        tgt, has_arrow_or_deref(uo->getSubExpr()));
                                }
                            }
                        }
                    }
                }

                // Pointer-to-pointer / pointer-to-member-pointer reassignment `pp = &q`.
                if (lhs->getType()->isPointerType() &&
                    (lhs->getType()->getPointeeType()->isPointerType() ||
                     lhs->getType()->getPointeeType()->isMemberPointerType())) {
                    PointerKey pp_key;
                    if (extract_pointer_key_raw(lhs, state, pp_key) && pp_key.root &&
                        pp_key.fields.empty()) {
                        const Expr* rstrip = strip_trivial_wrappers(rhs);
                        if (const auto* uo = dyn_cast_or_null<UnaryOperator>(rstrip);
                            uo && uo->getOpcode() == UO_AddrOf) {
                            if (is_trackable_ptr_type(uo->getSubExpr()->getType())) {
                                std::set<NonNullContractKey> ckeys;
                                owner.collect_nonnull_contract_keys(uo->getSubExpr(), state, ckeys);
                                if (!ckeys.empty()) {
                                    state.ptr_slot_nonnull_contracts[pp_key.root].insert(
                                        ckeys.begin(), ckeys.end());
                                }
                            }
                            PointerKey tgt;
                            if (extract_pointer_key_raw(uo->getSubExpr(), state, tgt)) {
                                state.ptr_slot_aliases[pp_key.root].insert(tgt);
                                state.unknown_ptr_slots.erase(pp_key.root);
                                state.escaped_keys.insert(tgt);
                                const QualType t_ty = uo->getSubExpr()->getType();
                                if (t_ty->isPointerType() &&
                                    t_ty->getPointeeType()->isRecordType()) {
                                    if (!t_ty->getPointeeType().isConstQualified()) {
                                        record_escape_obj_and_aliases(
                                            tgt, has_arrow_or_deref(uo->getSubExpr()));
                                    } else {
                                        record_const_escape_obj_and_aliases(
                                            tgt, has_arrow_or_deref(uo->getSubExpr()));
                                    }
                                }
                            } else {
                                state.unknown_ptr_slots.insert(pp_key.root);
                                std::set<PointerKey> esc_targets;
                                bool esc_unknown = false;
                                collect_ref_target_keys(uo->getSubExpr(), state, esc_targets,
                                                        esc_unknown);
                                const bool allow_esc = has_arrow_or_deref(uo->getSubExpr());
                                const QualType t_ty = uo->getSubExpr()->getType();
                                for (const PointerKey& et : esc_targets) {
                                    if (is_pure_record_key(et)) {
                                        record_escape_obj_and_aliases(et, allow_esc);
                                    } else {
                                        record_escape_key_and_aliases(et, allow_esc);
                                        if (t_ty->isPointerType() &&
                                            t_ty->getPointeeType()->isRecordType()) {
                                            if (!t_ty->getPointeeType().isConstQualified()) {
                                                record_escape_obj_and_aliases(et, allow_esc);
                                            } else {
                                                record_const_escape_obj_and_aliases(et, allow_esc);
                                            }
                                        }
                                    }
                                }
                            }
                        } else if (!is_null_pointer_literal(owner.context, rhs)) {
                            PointerKey rhs_key;
                            if (extract_pointer_key_raw(rhs, state, rhs_key) && rhs_key.root &&
                                rhs_key.fields.empty()) {
                                if (auto cit = state.ptr_slot_nonnull_contracts.find(rhs_key.root);
                                    cit != state.ptr_slot_nonnull_contracts.end()) {
                                    state.ptr_slot_nonnull_contracts[pp_key.root].insert(
                                        cit->second.begin(), cit->second.end());
                                }
                                auto sit = state.ptr_slot_aliases.find(rhs_key.root);
                                if (sit != state.ptr_slot_aliases.end()) {
                                    state.ptr_slot_aliases[pp_key.root].insert(sit->second.begin(),
                                                                               sit->second.end());
                                }
                                if (sit == state.ptr_slot_aliases.end() ||
                                    state.unknown_ptr_slots.count(rhs_key.root) != 0) {
                                    state.unknown_ptr_slots.insert(pp_key.root);
                                }
                            } else {
                                state.unknown_ptr_slots.insert(pp_key.root);
                            }
                        }
                    }
                }

                // Direct pointer / member-path reassignment `p = rhs` or `s->p = rhs`.
                if (is_trackable_ptr_type(lhs->getType())) {
                    const NullStatus rhs_st =
                        owner.classify_expr(rhs, state, nullptr, &pre_move_ctor_status);
                    // Writing to a SAFECPP_NONNULL field or variable (directly or through a
                    // reference alias / conditional / subscript lvalue) requires non-null rhs.
                    std::set<NonNullContractKey> lhs_ckeys;
                    owner.collect_nonnull_contract_keys(lhs, state, lhs_ckeys);
                    if (diagnose) {
                        bool checked_nn = false;
                        if (const auto* me = dyn_cast<MemberExpr>(lhs)) {
                            if (const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
                                fd && is_decl_annotated_nonnull(fd, fd->getType())) {
                                owner.check_nonnull_expr(rhs, bo->getSourceRange(), state,
                                                         "assignment to SAFECPP_NONNULL field '" +
                                                             fd->getNameAsString() + "'",
                                                         &pre_move_ctor_status);
                                checked_nn = true;
                            }
                        } else if (const auto* dre = dyn_cast<DeclRefExpr>(lhs)) {
                            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl());
                                vd && is_decl_annotated_nonnull(vd, vd->getType())) {
                                owner.check_nonnull_expr(rhs, bo->getSourceRange(), state,
                                                         "assignment to SAFECPP_NONNULL variable '" +
                                                             vd->getNameAsString() + "'",
                                                         &pre_move_ctor_status);
                                checked_nn = true;
                            }
                        }
                        if (!checked_nn) {
                            std::set<PointerKey> resolved_targets;
                            bool dummy_unknown = false;
                            collect_ref_target_keys(lhs, state, resolved_targets, dummy_unknown);
                            check_nonnull_targets(resolved_targets, rhs, bo->getSourceRange(),
                                                  checked_nn);
                        }
                        if (!checked_nn && !lhs_ckeys.empty()) {
                            const NonNullContractKey& ck = *lhs_ckeys.begin();
                            std::string kind;
                            const std::string label = describe_nonnull_contract(ck, kind);
                            owner.check_nonnull_expr(rhs, bo->getSourceRange(), state,
                                                     "assignment to SAFECPP_NONNULL " + kind +
                                                         " '" + label + "'",
                                                     &pre_move_ctor_status);
                            checked_nn = true;
                        }
                    }
                    if (rhs_st != NullStatus::ProvenNonNull && !lhs_ckeys.empty()) {
                        const bool in_ctor = enclosing_fn && isa<CXXConstructorDecl>(enclosing_fn);
                        for (const auto& ck : lhs_ckeys) {
                            if (ck.is_array_elem || in_ctor) {
                                state.dirty_nonnull_contracts.insert(ck);
                            }
                        }
                    } else if (rhs_st == NullStatus::ProvenNonNull) {
                        NonNullContractKey ack;
                        bool all_zero_idx = false;
                        if (owner.extract_array_nonnull_contract_key(lhs, state, ack,
                                                                     all_zero_idx) &&
                            ack.is_unit_array && all_zero_idx) {
                            state.dirty_nonnull_contracts.erase(ack);
                        }
                    }
                    PointerKey lk;
                    if (extract_pointer_key_raw(lhs, state, lk)) {
                        if (!lk.fields.empty() ||
                            (lk.root && (lk.root->hasGlobalStorage() ||
                                         lk.root->getType()->isReferenceType()))) {
                            if (diagnose) {
                                owner.check_nonnull_addr_leak(rhs, lhs->getType(),
                                                              bo->getSourceRange(), state);
                            }
                            record_ptr_rhs_escape(rhs, lhs->getType());
                        }
                        set_key_status(state, lk, rhs_st);
                        record_obj_ptr_init_or_assign(lk, lhs->getType(), rhs,
                                                      /*is_reassign=*/true);
                        if (lhs->getType()->isPointerType()) {
                            const QualType pt = lhs->getType()->getPointeeType();
                            const bool is_rec_ptr = pt->isRecordType();
                            const bool is_mut_slot =
                                !lk.fields.empty() && !pt.isConstQualified() &&
                                (pt->isPointerType() || pt->isVoidType() ||
                                 pt->isMemberPointerType());
                            if (is_rec_ptr || is_mut_slot) {
                                std::set<NonNullContractKey> rkeys;
                                owner.collect_expr_nonnull_contracts(
                                    rhs, is_mut_slot ? lhs->getType() : QualType{}, state, rkeys,
                                    0);
                                if (!rkeys.empty()) {
                                    for (const PointerKey& ek :
                                         expand_obj_aliases(state, lk, has_arrow_or_deref(lhs),
                                                            /*include_escaped_suffix=*/true)) {
                                        state.obj_nonnull_contracts[ek].insert(rkeys.begin(),
                                                                               rkeys.end());
                                    }
                                }
                            }
                        }
                        if (!lk.fields.empty()) {
                            invalidate_key_and_aliases(state, lk, &lk, has_arrow_or_deref(lhs));
                        } else {
                            invalidate_ref_peers(state, lk, &lk);
                            if (lk.root && lhs->getType()->isPointerType() &&
                                lhs->getType()->getPointeeType()->isRecordType()) {
                                if (auto mrit = state.multi_ref_aliases.find(lk.root);
                                    mrit != state.multi_ref_aliases.end()) {
                                    const std::set<PointerKey> mtargets = mrit->second;
                                    for (const auto& t : mtargets) {
                                        union_obj_ptr_aliases_from_rhs(t, lhs->getType(), rhs);
                                    }
                                }
                                if (state.unknown_ref_vars.count(lk.root) != 0) {
                                    const std::set<PointerKey> esc_keys = state.escaped_keys;
                                    for (const auto& esc : esc_keys) {
                                        if (is_record_ptr_key(esc)) {
                                            union_obj_ptr_aliases_from_rhs(esc, lhs->getType(),
                                                                           rhs);
                                        }
                                    }
                                }
                            }
                        }
                    } else {
                        record_ptr_rhs_escape(rhs, lhs->getType());
                        if (is_cond_or_subscript_lvalue(lhs)) {
                            std::set<PointerKey> targets;
                            bool has_unknown = false;
                            collect_ref_target_keys(lhs, state, targets, has_unknown);
                            const bool is_rec_ptr =
                                lhs->getType()->isPointerType() &&
                                lhs->getType()->getPointeeType()->isRecordType();
                            for (const auto& t : targets) {
                                if (is_pure_record_key(t) ||
                                    (is_ptrmem_lvalue(lhs) && is_record_ptr_key(t))) {
                                    invalidate_descendants_and_aliases(
                                        state, t, has_arrow_or_deref(lhs),
                                        /*mutable_only=*/false);
                                } else {
                                    invalidate_key_and_aliases(state, t, nullptr,
                                                               has_arrow_or_deref(lhs));
                                    if (is_rec_ptr && is_record_ptr_key(t)) {
                                        union_obj_ptr_aliases_from_rhs(t, lhs->getType(), rhs);
                                    }
                                }
                            }
                            if (has_unknown) {
                                const std::set<PointerKey> esc_keys = state.escaped_keys;
                                for (const auto& esc : esc_keys) {
                                    invalidate_key_and_aliases(state, esc, nullptr,
                                                               /*allow_escaped_fallback=*/true);
                                    if (is_rec_ptr && is_record_ptr_key(esc)) {
                                        union_obj_ptr_aliases_from_rhs(esc, lhs->getType(), rhs);
                                    }
                                }
                                const std::set<PointerKey> esc_objs = state.escaped_obj_keys;
                                for (const auto& obj : esc_objs) {
                                    invalidate_descendants_and_aliases(
                                        state, obj, /*allow_escaped_fallback=*/false,
                                        /*mutable_only=*/false);
                                }
                                const std::set<PointerKey> unk_objs = state.unknown_obj_ptrs;
                                for (const auto& obj : unk_objs) {
                                    invalidate_descendants_and_aliases(
                                        state, obj, /*allow_escaped_fallback=*/false,
                                        /*mutable_only=*/false);
                                }
                                invalidate_mutable_globals(state);
                            }
                        }
                    }
                } else if (lhs->getType()->isRecordType()) {
                    PointerKey lk;
                    if (extract_pointer_key_raw(lhs, state, lk)) {
                        for (const PointerKey& ek :
                             expand_obj_aliases(state, lk, has_arrow_or_deref(lhs),
                                                /*include_escaped_suffix=*/true)) {
                            owner.record_obj_nonnull_contracts(ek, rhs, state, /*depth=*/0);
                        }
                    } else if (is_cond_or_subscript_lvalue(lhs)) {
                        std::set<PointerKey> targets;
                        bool has_unknown = false;
                        collect_ref_target_keys(lhs, state, targets, has_unknown);
                        for (const auto& t : targets) {
                            owner.record_obj_nonnull_contracts(t, rhs, state, /*depth=*/0);
                        }
                    }
                    invalidate_assigned_object(lhs);
                } else if (isa<MemberExpr>(lhs)) {
                    PointerKey lk;
                    const bool found_lk = extract_pointer_key_raw(lhs, state, lk);
                    const bool allow_escaped =
                        has_arrow_or_deref(lhs) || (found_lk && has_ref_member_in_key(lk));
                    if (found_lk) {
                        if (state.obj_ptr_aliases.empty() && state.unknown_obj_ptrs.empty() &&
                            (!allow_escaped || state.escaped_obj_keys.empty())) {
                            invalidate_overlapping_union_members(state, lk);
                        } else {
                            for (const PointerKey& k :
                                 expand_obj_aliases(state, lk, allow_escaped,
                                                    /*include_escaped_suffix=*/true)) {
                                invalidate_overlapping_union_members(state, k);
                            }
                        }
                    } else if (is_cond_or_subscript_lvalue(lhs)) {
                        std::set<PointerKey> targets;
                        bool has_unknown = false;
                        collect_ref_target_keys(lhs, state, targets, has_unknown);
                        for (const auto& t : targets) {
                            for (const PointerKey& k :
                                 expand_obj_aliases(state, t, allow_escaped,
                                                    /*include_escaped_suffix=*/true)) {
                                invalidate_overlapping_union_members(state, k);
                            }
                        }
                    }
                }
            }
            return true;
        }

        void record_capture_escape(QualType fty, const Expr* elem) {
            if (!elem || isa<CXXDefaultInitExpr>(elem)) return;
            if (fty->isReferenceType()) {
                const Expr* ref_elem =
                    fty->isRValueReferenceType() ? unwrap_rvalue_ref_expr(elem) : elem;
                if (!ref_elem) return;
                std::set<PointerKey> targets;
                bool has_unknown = false;
                collect_ref_target_keys(ref_elem, state, targets, has_unknown);
                const bool is_const = fty.getNonReferenceType().isConstQualified();
                const bool allow_fb = has_arrow_or_deref(ref_elem);
                const QualType elem_ty = ref_elem->getType();
                if (!is_const && is_trackable_ptr_type(elem_ty)) {
                    owner.collect_nonnull_contract_keys(ref_elem, state,
                                                        state.dirty_nonnull_contracts);
                }
                for (const PointerKey& ek : targets) {
                    const bool ek_is_rec = is_pure_record_key(ek);
                    if (!is_const) {
                        if (ek_is_rec) {
                            record_escape_obj_and_aliases(ek, allow_fb);
                        } else if (is_trackable_ptr_type(elem_ty)) {
                            record_escape_key_and_aliases(ek, allow_fb);
                        }
                    } else if (ek_is_rec || elem_ty->isRecordType()) {
                        record_const_escape_obj_and_aliases(ek, allow_fb);
                    }
                }
                return;
            }
            if (fty->isPointerType() && !fty->getPointeeType().isConstQualified() &&
                (fty->getPointeeType()->isVoidType() || fty->getPointeeType()->isPointerType() ||
                 fty->getPointeeType()->isMemberPointerType())) {
                llvm::SmallVector<const Expr*, 4> branches;
                collect_ptr_expr_branches(elem, branches);
                for (const Expr* b : branches) {
                    const Expr* stripped = strip_trivial_wrappers(b);
                    if (const auto* imp = dyn_cast_or_null<ImplicitCastExpr>(stripped);
                        imp && imp->getCastKind() == CK_BitCast) {
                        stripped = strip_trivial_wrappers(imp->getSubExpr());
                    }
                    if (!stripped) continue;
                    if (const auto* uo = dyn_cast<UnaryOperator>(stripped);
                        uo && uo->getOpcode() == UO_AddrOf) {
                        if (uo->getSubExpr() &&
                            is_trackable_ptr_type(uo->getSubExpr()->getType())) {
                            owner.collect_nonnull_contract_keys(
                                uo->getSubExpr(), state, state.dirty_nonnull_contracts);
                        }
                        continue;
                    }
                    PointerKey pk;
                    if (extract_pointer_key_raw(stripped, state, pk) && pk.root &&
                        pk.fields.empty()) {
                        if (auto cit = state.ptr_slot_nonnull_contracts.find(pk.root);
                            cit != state.ptr_slot_nonnull_contracts.end()) {
                            state.dirty_nonnull_contracts.insert(cit->second.begin(),
                                                                 cit->second.end());
                        }
                        if (auto sit = state.ptr_slot_aliases.find(pk.root);
                            sit != state.ptr_slot_aliases.end()) {
                            for (const PointerKey& t : sit->second) {
                                if (is_persistent_nonnull_key(t)) {
                                    state.dirty_nonnull_contracts.insert({t, false, false});
                                }
                            }
                        }
                    }
                }
            }
            record_ptr_rhs_escape(elem, fty);
        }

        void record_init_field_escape(const FieldDecl* fd, const Expr* elem) {
            if (!fd) return;
            record_capture_escape(fd->getType(), elem);
        }

        void process_aggregate_inits(const Expr* origin,
                                     QualType agg_ty,
                                     const Expr* const* inits,
                                     unsigned num_inits,
                                     const Expr* array_filler,
                                     const FieldDecl* union_field,
                                     bool is_paren_init) {
            if (!origin) return;
            auto validate_default_init_nonnull = [&](const FieldDecl* fd,
                                                     const CXXDefaultInitExpr* die) {
                if (!diagnose || !fd || !die) return;
                if (!is_trackable_ptr_type(fd->getType()) ||
                    !is_decl_annotated_nonnull(fd, fd->getType())) {
                    return;
                }
                if (state.pre_expr_status.count(die) == 0 &&
                    pre_move_ctor_status.count(die) == 0) {
                    return;
                }
                const SourceLocation used = die->getUsedLocation();
                const SourceRange range =
                    used.isValid() ? SourceRange(used, used) : origin->getSourceRange();
                owner.check_nonnull_expr(die, range, state,
                                         "initialization of SAFECPP_NONNULL field '" +
                                             fd->getNameAsString() + "'",
                                         &pre_move_ctor_status);
            };
            if (agg_ty->isArrayType()) {
                if (!diagnose) return;
                const QualType elem_ty = owner.unwrap_nonzero_array_type(agg_ty);
                if (elem_ty.isNull() || !elem_ty->isRecordType()) return;
                if (array_filler) {
                    const Expr* fstrip = strip_trivial_wrappers(array_filler);
                    if (const auto* f_ile = dyn_cast<InitListExpr>(fstrip)) {
                        const InitListExpr* f_sem =
                            f_ile->getSemanticForm() ? f_ile->getSemanticForm() : f_ile;
                        process_aggregate_inits(origin, f_sem->getType(), f_sem->getInits(),
                                                f_sem->getNumInits(), f_sem->getArrayFiller(),
                                                f_sem->getInitializedFieldInUnion(),
                                                /*is_paren_init=*/false);
                        return;
                    }
#if LLVM_VERSION_MAJOR >= 16
                    if (const auto* f_pl = dyn_cast<CXXParenListInitExpr>(fstrip)) {
                        const auto f_inits = f_pl->getInitExprs();
                        process_aggregate_inits(origin, f_pl->getType(), f_inits.data(),
                                                static_cast<unsigned>(f_inits.size()),
                                                f_pl->getArrayFiller(),
                                                f_pl->getInitializedFieldInUnion(),
                                                /*is_paren_init=*/true);
                        return;
                    }
#endif
                    if (isa<ImplicitValueInitExpr>(fstrip) ||
                        owner.is_zero_init_ctor_expr(fstrip)) {
                        const RecordDecl* erd = elem_ty->getAsRecordDecl();
                        const std::string rec_name = (erd && erd->getIdentifier())
                                                         ? erd->getNameAsString()
                                                         : "array element";
                        owner.check_implicit_zero_init_record_fields(
                            origin->getBeginLoc(), "value-initialized '" + rec_name + "'", erd,
                            /*depth=*/0);
                        return;
                    }
                }
                for (unsigned i = 0; i < num_inits; ++i) {
                    const Expr* elem = inits[i];
                    if (!elem) continue;
                    const Expr* estrip = strip_trivial_wrappers(elem);
                    if (const auto* e_ile = dyn_cast<InitListExpr>(estrip)) {
                        const InitListExpr* e_sem =
                            e_ile->getSemanticForm() ? e_ile->getSemanticForm() : e_ile;
                        process_aggregate_inits(origin, e_sem->getType(), e_sem->getInits(),
                                                e_sem->getNumInits(), e_sem->getArrayFiller(),
                                                e_sem->getInitializedFieldInUnion(),
                                                /*is_paren_init=*/false);
                    }
#if LLVM_VERSION_MAJOR >= 16
                    else if (const auto* e_pl = dyn_cast<CXXParenListInitExpr>(estrip)) {
                        const auto e_inits = e_pl->getInitExprs();
                        process_aggregate_inits(origin, e_pl->getType(), e_inits.data(),
                                                static_cast<unsigned>(e_inits.size()),
                                                e_pl->getArrayFiller(),
                                                e_pl->getInitializedFieldInUnion(),
                                                /*is_paren_init=*/true);
                    }
#endif
                    else if (isa<ImplicitValueInitExpr>(estrip)) {
                        const RecordDecl* erd = elem_ty->getAsRecordDecl();
                        const std::string rec_name = (erd && erd->getIdentifier())
                                                         ? erd->getNameAsString()
                                                         : "array element";
                        owner.check_implicit_zero_init_record_fields(
                            origin->getBeginLoc(), "value-initialized '" + rec_name + "'", erd,
                            /*depth=*/0);
                        break;
                    }
                }
                return;
            }
            const RecordDecl* rd = agg_ty->getAsRecordDecl();
            if (!rd) return;
            if (rd->isUnion()) {
                const FieldDecl* active = union_field;
                if (!active && is_paren_init && num_inits > 0) {
                    for (const FieldDecl* fd : rd->fields()) {
                        if (!fd->isUnnamedBitField()) {
                            active = fd;
                            break;
                        }
                    }
                }
                if (!active) return;
                const Expr* init_expr = num_inits > 0 ? inits[0] : nullptr;
                if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(init_expr)) {
                    TraverseCXXDefaultInitExpr(const_cast<CXXDefaultInitExpr*>(die));
                    validate_default_init_nonnull(active, die);
                    return;
                }
                if (init_expr) record_init_field_escape(active, init_expr);
                if (!diagnose) return;
                const QualType fty = active->getType();
                if (!is_trackable_ptr_type(fty) || !is_decl_annotated_nonnull(active, fty)) return;
                const SourceRange fallback = origin->getSourceRange();
                if (init_expr) {
                    const SourceRange range =
                        init_expr->getSourceRange().isValid() ? init_expr->getSourceRange()
                                                              : fallback;
                    owner.check_nonnull_expr(init_expr, range, state,
                                             "initialization of SAFECPP_NONNULL field '" +
                                                 active->getNameAsString() + "'",
                                             &pre_move_ctor_status);
                } else {
                    owner.report(fallback, "definite null pointer initialization of "
                                           "SAFECPP_NONNULL field '" +
                                               active->getNameAsString() +
                                               "' of pointer expression");
                }
                return;
            }
            unsigned idx = 0;
            if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                for (const CXXBaseSpecifier& base : cxx_rd->bases()) {
                    const unsigned bi = idx++;
                    if (!diagnose || !is_paren_init) continue;
                    const RecordDecl* brd = base.getType()->getAsRecordDecl();
                    if (!brd) continue;
                    const bool is_zero =
                        bi >= num_inits || !inits[bi] ||
                        isa<ImplicitValueInitExpr>(strip_trivial_wrappers(inits[bi])) ||
                        owner.is_zero_init_ctor_expr(strip_trivial_wrappers(inits[bi]));
                    if (is_zero) {
                        const std::string base_name =
                            brd->getIdentifier() ? brd->getNameAsString() : "base";
                        owner.check_implicit_zero_init_record_fields(
                            origin->getBeginLoc(), "value-initialized '" + base_name + "'", brd,
                            /*depth=*/0);
                    }
                }
            }
            FlowState agg_this_state;
            auto populate_agg_this = [&](const auto& self, const PointerKey& prefix,
                                         const Expr* raw_elem, QualType fty,
                                         unsigned depth) -> void {
                if (depth >= 4 || fty->isReferenceType()) return;
                if (is_trackable_ptr_type(fty)) {
                    const NullStatus st =
                        raw_elem ? owner.classify_expr(raw_elem, state, nullptr,
                                                       &pre_move_ctor_status)
                                 : NullStatus::ProvenNull;
                    set_key_status(agg_this_state, prefix, st);
                    return;
                }
                if (!fty->isRecordType() || !raw_elem) return;
                const Expr* ue = unwrap_record_init_expr(raw_elem);
                if (!ue) return;
                auto walk_sub = [&](QualType sub_ty, const Expr* const* sub_inits,
                                    unsigned sub_n, const FieldDecl* sub_union) {
                    const RecordDecl* srd = sub_ty->getAsRecordDecl();
                    if (!srd || !srd->isCompleteDefinition()) return;
                    if (srd->isUnion()) {
                        if (sub_union && sub_n > 0) {
                            PointerKey fk = prefix;
                            fk.fields.push_back(sub_union);
                            self(self, fk, sub_inits[0], sub_union->getType(), depth + 1);
                        }
                        return;
                    }
                    unsigned sidx = 0;
                    if (const auto* cxx_srd = dyn_cast<CXXRecordDecl>(srd)) {
                        sidx = cxx_srd->getNumBases();
                    }
                    for (const FieldDecl* sfd : srd->fields()) {
                        if (!sfd || sfd->isUnnamedBitField()) continue;
                        const Expr* selem = sidx < sub_n ? sub_inits[sidx++] : nullptr;
                        PointerKey fk = prefix;
                        fk.fields.push_back(sfd);
                        self(self, fk, selem, sfd->getType(), depth + 1);
                    }
                };
                if (const auto* sub_ile = dyn_cast<InitListExpr>(ue)) {
                    const InitListExpr* sub_sem =
                        sub_ile->getSemanticForm() ? sub_ile->getSemanticForm() : sub_ile;
                    walk_sub(sub_sem->getType(), sub_sem->getInits(), sub_sem->getNumInits(),
                             sub_sem->getInitializedFieldInUnion());
                }
#if LLVM_VERSION_MAJOR >= 16
                else if (const auto* sub_pl = dyn_cast<CXXParenListInitExpr>(ue)) {
                    const auto sub_inits = sub_pl->getInitExprs();
                    walk_sub(sub_pl->getType(), sub_inits.data(),
                             static_cast<unsigned>(sub_inits.size()),
                             sub_pl->getInitializedFieldInUnion());
                }
#endif
            };
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isUnnamedBitField()) continue;
                if (idx >= num_inits) {
                    if (is_paren_init && diagnose && !fd->hasInClassInitializer()) {
                        const QualType fty = fd->getType();
                        if (is_trackable_ptr_type(fty) && is_decl_annotated_nonnull(fd, fty)) {
                            owner.report(origin->getSourceRange(),
                                         "definite null pointer initialization of "
                                         "SAFECPP_NONNULL field '" +
                                             fd->getNameAsString() + "' of pointer expression");
                        } else if (!fty->isReferenceType()) {
                            const QualType elem_ty = owner.unwrap_nonzero_array_type(fty);
                            if (!elem_ty.isNull() && elem_ty->isRecordType()) {
                                const RecordDecl* erd = elem_ty->getAsRecordDecl();
                                const std::string rec_name = (erd && erd->getIdentifier())
                                                                 ? erd->getNameAsString()
                                                                 : "object";
                                owner.check_implicit_zero_init_record_fields(
                                    origin->getBeginLoc(), "value-initialized '" + rec_name + "'",
                                    erd, /*depth=*/0);
                            }
                        }
                    }
                    continue;
                }
                const Expr* elem = inits[idx++];
                if (!elem) continue;
                if (const auto* die = dyn_cast<CXXDefaultInitExpr>(elem)) {
                    const bool uses_this = owner.expr_uses_enclosing_this(die->getExpr(), rd);
                    {
                        llvm::SaveAndRestore<const FlowState*> agg_guard(
                            active_agg_this, uses_this ? &agg_this_state : active_agg_this);
                        TraverseCXXDefaultInitExpr(const_cast<CXXDefaultInitExpr*>(die));
                    }
                    validate_default_init_nonnull(fd, die);
                    if (is_trackable_ptr_type(fd->getType()) && !fd->getType()->isReferenceType()) {
                        PointerKey fk;
                        fk.root = nullptr;
                        fk.fields.push_back(fd);
                        set_key_status(agg_this_state, fk,
                                       owner.classify_expr(die, state, nullptr,
                                                           &pre_move_ctor_status));
                    }
                    continue;
                }
                const QualType fty = fd->getType();
                {
                    PointerKey fk;
                    fk.root = nullptr;
                    fk.fields.push_back(fd);
                    populate_agg_this(populate_agg_this, fk, elem, fty, /*depth=*/0);
                }

                // Record escapes into aggregate fields (e.g. `Reset r{p};`, `ObjReset r{s};`,
                // `ResetPtr r{&p};`). Aggregate init does not run user code yet, so defer
                // invalidation to subsequent calls / destructors.
                record_init_field_escape(fd, elem);

                if (!diagnose) continue;
                const Expr* estrip = strip_trivial_wrappers(elem);
                if (isa<ImplicitValueInitExpr>(estrip) ||
                    (is_paren_init && owner.is_zero_init_ctor_expr(estrip))) {
                    const QualType elem_ty = owner.unwrap_nonzero_array_type(fty);
                    if (!elem_ty.isNull() && elem_ty->isRecordType()) {
                        const RecordDecl* erd = elem_ty->getAsRecordDecl();
                        const std::string rec_name =
                            (erd && erd->getIdentifier()) ? erd->getNameAsString() : "object";
                        owner.check_implicit_zero_init_record_fields(
                            origin->getBeginLoc(), "value-initialized '" + rec_name + "'", erd,
                            /*depth=*/0);
                    }
                }
                if (!is_trackable_ptr_type(fty)) continue;
                if (!is_decl_annotated_nonnull(fd, fty)) continue;
                const SourceRange range =
                    elem->getSourceRange().isValid() ? elem->getSourceRange()
                                                     : origin->getSourceRange();
                owner.check_nonnull_expr(elem, range, state,
                                         "initialization of SAFECPP_NONNULL field '" +
                                             fd->getNameAsString() + "'",
                                         &pre_move_ctor_status);
            }
        }

        void process_semantic_init_list(const InitListExpr* ile, const InitListExpr* sem) {
            if (!ile || !sem) return;
            process_aggregate_inits(ile, sem->getType(), sem->getInits(), sem->getNumInits(),
                                    sem->getArrayFiller(), sem->getInitializedFieldInUnion(),
                                    /*is_paren_init=*/false);
        }

        bool VisitInitListExpr(InitListExpr* ile) {
            if (!ile) return true;
            // Process once per logical InitListExpr; RAV visits the syntactic form when it exists
            // and shouldVisitImplicitCode() is false.
            if (ile->isSemanticForm() && ile->getSyntacticForm()) return true;
            const InitListExpr* sem = ile->getSemanticForm() ? ile->getSemanticForm() : ile;
            process_semantic_init_list(ile, sem);
            return true;
        }

#if LLVM_VERSION_MAJOR >= 16
        bool VisitCXXParenListInitExpr(CXXParenListInitExpr* plie) {
            if (!plie) return true;
            const auto inits = plie->getInitExprs();
            process_aggregate_inits(plie, plie->getType(), inits.data(),
                                    static_cast<unsigned>(inits.size()), plie->getArrayFiller(),
                                    plie->getInitializedFieldInUnion(), /*is_paren_init=*/true);
            return true;
        }
#endif

        bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr* op) {
            if (!op) return true;
            const OverloadedOperatorKind ok = op->getOperator();
            // Smart-pointer dereference (*up, up->m, up[i]). Strip derived-to-base casts
            // (e.g., libstdc++ std::shared_ptr -> std::__shared_ptr_access).
            if ((ok == OO_Star || ok == OO_Arrow || ok == OO_Subscript) && op->getNumArgs() >= 1) {
                const Expr* recv = op->getArg(0)->IgnoreParenImpCasts();
                if (recv && is_smart_ptr_type(recv->getType()) && diagnose) {
                    const std::string act = ok == OO_Arrow
                                                ? "member access"
                                                : (ok == OO_Subscript ? "subscript" : "dereference");
                    owner.check_nonnull_expr(recv, op->getSourceRange(), state,
                                             "smart pointer " + act, &pre_move_ctor_status);
                }
            }
            // Smart-pointer / nullable_ptr assignment `up = rhs`, or whole-object assignment
            // `s = rhs` / `*sp = rhs`.
            if (ok == OO_Equal && op->getNumArgs() == 2) {
                const Expr* lhs = strip_lvalue_wrappers(op->getArg(0));
                const Expr* rhs = op->getArg(1);
                if (lhs && is_trackable_ptr_type(lhs->getType())) {
                    const NullStatus rhs_st =
                        owner.classify_expr(rhs, state, nullptr, &pre_move_ctor_status);
                    std::set<NonNullContractKey> lhs_ckeys;
                    owner.collect_nonnull_contract_keys(lhs, state, lhs_ckeys);
                    if (diagnose && !lhs_ckeys.empty()) {
                        const NonNullContractKey& ck = *lhs_ckeys.begin();
                        std::string kind;
                        const std::string label = describe_nonnull_contract(ck, kind);
                        owner.check_nonnull_expr(rhs, op->getSourceRange(), state,
                                                 "assignment to SAFECPP_NONNULL " + kind + " '" +
                                                     label + "'",
                                                 &pre_move_ctor_status);
                    }
                    if (rhs_st != NullStatus::ProvenNonNull && !lhs_ckeys.empty()) {
                        const bool in_ctor = enclosing_fn && isa<CXXConstructorDecl>(enclosing_fn);
                        for (const auto& ck : lhs_ckeys) {
                            if (ck.is_array_elem || in_ctor) {
                                state.dirty_nonnull_contracts.insert(ck);
                            }
                        }
                    } else if (rhs_st == NullStatus::ProvenNonNull) {
                        NonNullContractKey ack;
                        bool all_zero_idx = false;
                        if (owner.extract_array_nonnull_contract_key(lhs, state, ack,
                                                                     all_zero_idx) &&
                            ack.is_unit_array && all_zero_idx) {
                            state.dirty_nonnull_contracts.erase(ack);
                        }
                    }
                    PointerKey lk;
                    if (extract_pointer_key_raw(lhs, state, lk)) {
                        set_key_status(state, lk, rhs_st);
                        record_obj_ptr_init_or_assign(lk, lhs->getType(), rhs,
                                                      /*is_reassign=*/true);
                        if (lhs->getType()->isPointerType()) {
                            const QualType pt = lhs->getType()->getPointeeType();
                            const bool is_rec_ptr = pt->isRecordType();
                            const bool is_mut_slot =
                                !lk.fields.empty() && !pt.isConstQualified() &&
                                (pt->isPointerType() || pt->isVoidType() ||
                                 pt->isMemberPointerType());
                            if (is_rec_ptr || is_mut_slot) {
                                std::set<NonNullContractKey> rkeys;
                                owner.collect_expr_nonnull_contracts(
                                    rhs, is_mut_slot ? lhs->getType() : QualType{}, state, rkeys,
                                    0);
                                if (!rkeys.empty()) {
                                    for (const PointerKey& ek :
                                         expand_obj_aliases(state, lk, has_arrow_or_deref(lhs),
                                                            /*include_escaped_suffix=*/true)) {
                                        state.obj_nonnull_contracts[ek].insert(rkeys.begin(),
                                                                               rkeys.end());
                                    }
                                }
                            }
                        }
                        if (!lk.fields.empty()) {
                            invalidate_key_and_aliases(state, lk, &lk, has_arrow_or_deref(lhs));
                        } else {
                            invalidate_ref_peers(state, lk, &lk);
                        }
                    } else if (is_cond_or_subscript_lvalue(lhs)) {
                        std::set<PointerKey> targets;
                        bool has_unknown = false;
                        collect_ref_target_keys(lhs, state, targets, has_unknown);
                        for (const auto& t : targets) {
                            if (is_pure_record_key(t) ||
                                (is_ptrmem_lvalue(lhs) && is_record_ptr_key(t))) {
                                invalidate_descendants_and_aliases(state, t,
                                                                   has_arrow_or_deref(lhs),
                                                                   /*mutable_only=*/false);
                            } else {
                                invalidate_key_and_aliases(state, t, nullptr,
                                                           has_arrow_or_deref(lhs));
                            }
                        }
                        if (has_unknown) {
                            const std::set<PointerKey> esc_keys = state.escaped_keys;
                            for (const auto& esc : esc_keys) {
                                invalidate_key_and_aliases(state, esc, nullptr,
                                                           /*allow_escaped_fallback=*/false);
                            }
                            const std::set<PointerKey> esc_objs = state.escaped_obj_keys;
                            for (const auto& obj : esc_objs) {
                                invalidate_descendants_and_aliases(
                                    state, obj, /*allow_escaped_fallback=*/false,
                                    /*mutable_only=*/false);
                            }
                            const std::set<PointerKey> cesc_objs = state.const_escaped_obj_keys;
                            for (const auto& obj : cesc_objs) {
                                invalidate_descendants_and_aliases(
                                    state, obj, /*allow_escaped_fallback=*/false,
                                    /*mutable_only=*/true);
                            }
                            const std::set<PointerKey> unk_objs = state.unknown_obj_ptrs;
                            for (const auto& obj : unk_objs) {
                                invalidate_descendants_and_aliases(
                                    state, obj, /*allow_escaped_fallback=*/false,
                                    /*mutable_only=*/false);
                            }
                            invalidate_mutable_globals(state);
                        }
                    }
                } else if (lhs && lhs->getType()->isRecordType()) {
                    PointerKey lk;
                    if (extract_pointer_key_raw(lhs, state, lk)) {
                        for (const PointerKey& ek :
                             expand_obj_aliases(state, lk, has_arrow_or_deref(lhs),
                                                /*include_escaped_suffix=*/true)) {
                            owner.record_obj_nonnull_contracts(ek, rhs, state, /*depth=*/0);
                        }
                    }
                    invalidate_assigned_object(lhs);
                    if (extract_pointer_key_raw(lhs, state, lk)) {
                        const Expr* urhs = unwrap_record_init_expr(rhs);
                        bool is_agg = isa_and_nonnull<InitListExpr>(urhs);
#if LLVM_VERSION_MAJOR >= 16
                        is_agg = is_agg || isa_and_nonnull<CXXParenListInitExpr>(urhs);
#endif
                        if (is_agg) {
                            transfer_record_init_statuses(lk, rhs, /*depth=*/0);
                        }
                    }
                }
            }
            return true;
        }

        void check_call_nonnull_args(CallExpr* call) {
            if (!call || call->isUnevaluatedBuiltinCall(owner.context)) return;

            const FunctionDecl* callee = call->getDirectCallee();

            // Indirect function pointer call `fp(args...)` must prove `fp` is non-null.
            if (diagnose && !callee && !isa<CXXOperatorCallExpr>(call) &&
                !isa<CXXMemberCallExpr>(call)) {
                const Expr* callee_expr = call->getCallee();
                if (callee_expr && callee_expr->getType()->isFunctionPointerType()) {
                    owner.check_nonnull_expr(callee_expr, call->getSourceRange(), state,
                                             "function pointer call", &pre_move_ctor_status);
                }
            }

            // Check non-null argument requirements before applying post-call invalidation.
            if (diagnose && callee) {
                const unsigned arg_offset = member_operator_arg_offset(call, callee);
                for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                    const unsigned param_idx = i - arg_offset;
                    if (is_function_param_nonnull(callee, param_idx)) {
                        std::string fn_name = callee->getNameAsString();
                        if (fn_name.empty()) fn_name = "callee";
                        check_nonnull_arg(call->getArg(i), call->getSourceRange(), callee,
                                          param_idx,
                                          "argument " + std::to_string(param_idx + 1) +
                                              " to non-null parameter of '" + fn_name + "'");
                    } else if (is_c_nonnull_arg(owner.context, call, callee, param_idx)) {
                        check_nonnull_arg(call->getArg(i), call->getSourceRange(), callee,
                                          param_idx,
                                          "argument " + std::to_string(param_idx + 1) +
                                              " to C function '" + callee->getNameAsString() +
                                              "'");
                    }
                }
            } else if (diagnose) {
                if (const FunctionProtoType* proto = extract_callee_proto(call)) {
                    for (unsigned i = 0; i < call->getNumArgs() && i < proto->getNumParams(); ++i) {
                        const QualType pty = proto->getParamType(i);
                        if (!type_has_nonnull_qualifier(pty)) continue;
                        const Expr* arg = call->getArg(i);
                        SourceRange range =
                            (arg && arg->getSourceRange().isValid()) ? arg->getSourceRange()
                                                                     : call->getSourceRange();
                        owner.check_nonnull_expr(arg, range, state,
                                                 "argument " + std::to_string(i + 1) +
                                                     " to non-null parameter of indirect callee",
                                                 &pre_move_ctor_status);
                    }
                }
            }
        }

        bool VisitCallExpr(CallExpr* call) {
            if (!call) return true;
            if (call->isUnevaluatedBuiltinCall(owner.context)) return true;

            check_call_nonnull_args(call);
            invalidate_call_escapes(call);
            return true;
        }

        bool VisitCXXBindTemporaryExpr(CXXBindTemporaryExpr* bte) {
            if (!bte || !bte->getSubExpr()) return true;
            std::set<NonNullContractKey> ckeys;
            owner.collect_expr_nonnull_contracts(bte->getSubExpr(), QualType{}, state, ckeys, 0);
            if (!ckeys.empty()) {
                state.temp_nonnull_contracts[bte].insert(ckeys.begin(), ckeys.end());
            }
            return true;
        }

        bool VisitCXXConstructExpr(CXXConstructExpr* ctor) {
            if (!ctor) return true;
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (diagnose && cd && cd->isDefaultConstructor() && cd->isDefaulted() &&
                cd->hasBody() && cd->getParent() &&
                owner.record_has_deferred_nonnull_field(cd->getParent()) &&
                owner.checked_defaulted_ctors.insert(cd).second) {
                llvm::SaveAndRestore<SourceRange> rg(owner.diag_range_override, SourceRange());
                llvm::SaveAndRestore<unsigned> di_guard(owner.default_init_depth, 0);
                llvm::SaveAndRestore<unsigned> da_guard(owner.default_arg_depth, 0);
                owner.analyze_function(cd);
            }
            // Capture pre-move status before argument escape invalidation clears the source key.
            if ((is_smart_ptr_type(ctor->getType()) || is_nullable_ptr_type(ctor->getType())) &&
                ctor->getNumArgs() >= 1) {
                state.pre_expr_status.erase(ctor);
                pre_move_ctor_status.erase(ctor);
                const NullStatus ctor_st =
                    owner.classify_expr(ctor, state, nullptr, &pre_move_ctor_status);
                state.pre_expr_status[ctor] = ctor_st;
                pre_move_ctor_status[ctor] = ctor_st;
            }
            const QualType ctor_elem_ty = owner.unwrap_nonzero_array_type(ctor->getType());
            if (diagnose && ctor->requiresZeroInitialization() && ctor->getNumArgs() == 0 &&
                !ctor_elem_ty.isNull() && ctor_elem_ty->isRecordType() && cd &&
                cd->isDefaulted() && !cd->isUserProvided()) {
                const RecordDecl* rd = ctor_elem_ty->getAsRecordDecl();
                const std::string rec_name =
                    (rd && rd->getIdentifier()) ? rd->getNameAsString() : "object";
                const SourceLocation loc =
                    ctor->getLocation().isValid() ? ctor->getLocation() : ctor->getBeginLoc();
                owner.check_implicit_zero_init_record_fields(
                    loc, "value-initialized '" + rec_name + "'", rd, /*depth=*/0);
            }
            if (diagnose && cd) {
                const CXXRecordDecl* rec = cd->getParent();
                const std::string ctor_name =
                    (rec && rec->getIdentifier()) ? rec->getNameAsString() : "constructor";
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    if (!is_function_param_nonnull(cd, i)) continue;
                    check_nonnull_arg(ctor->getArg(i), ctor->getSourceRange(), cd, i,
                                      "argument " + std::to_string(i + 1) +
                                          " to non-null parameter of '" + ctor_name + "'");
                }
            }
            invalidate_arg_escapes(cd, nullptr, ctor->getArgs(), ctor->getNumArgs(),
                                   /*arg_offset=*/0);
            if (!is_known_pure_ctor(cd)) {
                invalidate_all_escaped(state);
            }
            return true;
        }

        bool VisitCXXNewExpr(CXXNewExpr* ne) {
            if (!ne) return true;
            if (is_std_placement_new(ne)) {
                const NullStatus buf_st = owner.classify_expr(ne->getPlacementArg(0), state,
                                                              nullptr, &pre_move_ctor_status);
                state.pre_expr_status.erase(ne);
                pre_move_ctor_status.erase(ne);
                state.pre_expr_status[ne] = buf_st;
                pre_move_ctor_status[ne] = buf_st;
            }
            const FunctionDecl* op_new = ne->getOperatorNew();
            const unsigned n_place = ne->getNumPlacementArgs();
            if (n_place > 0) {
                const unsigned place_offset = ne->passAlignment() ? 2u : 1u;
                if (diagnose && op_new) {
                    for (unsigned i = 0; i < n_place; ++i) {
                        const unsigned param_idx = i + place_offset;
                        if (!is_function_param_nonnull(op_new, param_idx)) continue;
                        check_nonnull_arg(ne->getPlacementArg(i), ne->getSourceRange(), op_new,
                                          param_idx,
                                          "placement argument " + std::to_string(i + 1) +
                                              " to non-null parameter of 'operator new'");
                    }
                }
                llvm::SmallVector<const Expr*, 4> new_args;
                new_args.reserve(n_place + place_offset);
                for (unsigned p = 0; p < place_offset; ++p) {
                    new_args.push_back(nullptr);
                }
                for (unsigned i = 0; i < n_place; ++i) {
                    new_args.push_back(ne->getPlacementArg(i));
                }
                invalidate_arg_escapes(op_new, nullptr, new_args.data(),
                                       static_cast<unsigned>(new_args.size()), /*arg_offset=*/0);
            }
            invalidate_all_escaped(state);
            return true;
        }

        bool VisitCXXDeleteExpr(CXXDeleteExpr* de) {
            if (!de) return true;
            owner.redirty_ptr_dtor_contracts(de, state);
            if (const Expr* arg = de->getArgument()) {
                PointerKey arg_key;
                if (extract_pointer_key_raw(arg, state, arg_key)) {
                    invalidate_descendants_and_aliases(state, arg_key,
                                                       /*allow_escaped_fallback=*/true,
                                                       /*mutable_only=*/false);
                }
            }
            invalidate_all_escaped(state);
            return true;
        }

        bool VisitReturnStmt(ReturnStmt* ret) {
            if (!ret || !diagnose || !enclosing_fn) return true;
            const Expr* val = ret->getRetValue();
            if (!val) return true;
            if (is_function_return_nonnull(enclosing_fn)) {
                owner.check_nonnull_expr(val, ret->getSourceRange(), state,
                                         "return from non-null function '" +
                                             enclosing_fn->getNameAsString() + "'",
                                         &pre_move_ctor_status);
            }
            owner.check_nonnull_addr_leak(val, enclosing_fn->getReturnType(),
                                          ret->getSourceRange(), state);
            const QualType rty = enclosing_fn->getReturnType();
            if (rty->isReferenceType() && !rty.getNonReferenceType().isConstQualified() &&
                is_trackable_ptr_type(rty.getNonReferenceType())) {
                std::set<NonNullContractKey> leaked;
                owner.collect_nonnull_contract_keys(val, state, leaked);
                for (const NonNullContractKey& ck : leaked) {
                    std::string kind;
                    const std::string label = describe_nonnull_contract(ck, kind);
                    owner.report(ret->getSourceRange(),
                                 "escaping mutable reference to SAFECPP_NONNULL " + kind + " '" +
                                     label + "'");
                }
            }
            return true;
        }
    };

    class UnevaluatedStmtCollector : public RecursiveASTVisitor<UnevaluatedStmtCollector> {
        ASTContext& context;
        llvm::DenseSet<const Stmt*>& out;
        bool inside_unevaluated = false;

        bool is_unevaluated_node(const Stmt* stmt) const {
            if (isa<UnaryExprOrTypeTraitExpr>(stmt) || isa<CXXNoexceptExpr>(stmt) ||
                isa<RequiresExpr>(stmt))
                return true;
            if (const auto* tid = dyn_cast<CXXTypeidExpr>(stmt)) {
                return tid->isTypeOperand() || !tid->isPotentiallyEvaluated();
            }
            if (const auto* call = dyn_cast<CallExpr>(stmt)) {
                return call->isUnevaluatedBuiltinCall(context);
            }
            return false;
        }

    public:
        UnevaluatedStmtCollector(ASTContext& context, llvm::DenseSet<const Stmt*>& out)
            : context(context), out(out) {}

        bool TraverseDecltypeTypeLoc(DecltypeTypeLoc loc, bool = true) {
            if (const auto* dt = loc.getTypePtr(); dt && dt->getUnderlyingExpr()) {
                llvm::SaveAndRestore<bool> guard(inside_unevaluated, true);
                return TraverseStmt(dt->getUnderlyingExpr());
            }
            return true;
        }

        bool TraverseDecltypeType(DecltypeType* t, bool = true) {
            if (t && t->getUnderlyingExpr()) {
                llvm::SaveAndRestore<bool> guard(inside_unevaluated, true);
                return TraverseStmt(t->getUnderlyingExpr());
            }
            return true;
        }

        bool TraverseStmt(Stmt* stmt) {
            if (!stmt) return true;
            if (inside_unevaluated || is_unevaluated_node(stmt)) {
                out.insert(stmt);
                llvm::SaveAndRestore<bool> guard(inside_unevaluated, true);
                return RecursiveASTVisitor<UnevaluatedStmtCollector>::TraverseStmt(stmt);
            }
            return RecursiveASTVisitor<UnevaluatedStmtCollector>::TraverseStmt(stmt);
        }
    };

    class TypeidExemptDerefCollector : public RecursiveASTVisitor<TypeidExemptDerefCollector> {
        llvm::SmallPtrSetImpl<const UnaryOperator*>& out;

    public:
        explicit TypeidExemptDerefCollector(llvm::SmallPtrSetImpl<const UnaryOperator*>& out)
            : out(out) {}

        bool TraverseLambdaExpr(LambdaExpr*) { return true; }
        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseRequiresExpr(RequiresExpr*) { return true; }

        bool TraverseCXXTypeidExpr(CXXTypeidExpr* te) {
            if (!te) return true;
            if (!te->isTypeOperand() && te->isPotentiallyEvaluated()) {
                if (const Expr* op = te->getExprOperand()) {
                    const Expr* stripped = op->IgnoreParenImpCasts();
                    if (const auto* uo = dyn_cast_or_null<UnaryOperator>(stripped);
                        uo && uo->getOpcode() == UO_Deref) {
                        out.insert(uo);
                    }
                }
            }
            return RecursiveASTVisitor<TypeidExemptDerefCollector>::TraverseCXXTypeidExpr(te);
        }
    };

    struct RecvTrigger {
        const CallExpr* call;
        const Expr* obj;
        bool default_arrow;
    };

    class AggInitElemCollector : public RecursiveASTVisitor<AggInitElemCollector> {
        ASTContext& ctx;
        llvm::DenseSet<const Expr*>& out;
        llvm::DenseMap<const Expr*, llvm::SmallVector<RecvTrigger, 1>>& recv_triggers;
        llvm::DenseSet<const Expr*>& arg_alias_exprs;

        static bool is_snapshot_alias_ptr_type(QualType qt) {
            const QualType pt = extract_pointee_type(qt);
            if (pt.isNull()) return false;
            return pt->isRecordType() || (is_trackable_ptr_type(pt) && !pt.isConstQualified());
        }

        void record_arg_alias(const Expr* arg) {
            if (!arg || isa<CXXDefaultArgExpr>(arg)) return;
            if (isa<CXXDefaultInitExpr>(arg)) {
                if (is_snapshot_alias_ptr_type(arg->getType())) arg_alias_exprs.insert(arg);
                return;
            }
            if (is_null_pointer_literal(ctx, arg)) return;
            if (!is_snapshot_alias_ptr_type(arg->getType())) return;
            const Expr* cur = arg;
            while (cur) {
                if (isa<ConditionalOperator>(cur) || isa<BinaryConditionalOperator>(cur)) {
                    if (const auto* co = dyn_cast<ConditionalOperator>(cur)) {
                        record_arg_alias(co->getTrueExpr());
                        record_arg_alias(co->getFalseExpr());
                    } else if (const auto* bco = dyn_cast<BinaryConditionalOperator>(cur)) {
                        record_arg_alias(bco->getCommon());
                        record_arg_alias(bco->getFalseExpr());
                    }
                    break;
                }
                arg_alias_exprs.insert(cur);
                if (const auto* pe = dyn_cast<ParenExpr>(cur)) {
                    cur = pe->getSubExpr();
                } else if (const auto* ewc = dyn_cast<ExprWithCleanups>(cur)) {
                    cur = ewc->getSubExpr();
                } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(cur)) {
                    cur = mte->getSubExpr();
                } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(cur)) {
                    cur = bte->getSubExpr();
                } else if (const auto* ove = dyn_cast<OpaqueValueExpr>(cur)) {
                    cur = ove->getSourceExpr();
                } else if (const auto* imp = dyn_cast<ImplicitCastExpr>(cur)) {
                    const CastKind ck = imp->getCastKind();
                    if (ck == CK_LValueToRValue || ck == CK_NoOp || ck == CK_BitCast ||
                        ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase ||
                        ck == CK_BaseToDerived) {
                        cur = imp->getSubExpr();
                    } else {
                        break;
                    }
                } else if (const auto* wctor = dyn_cast<CXXConstructExpr>(cur);
                           wctor && wctor->getNumArgs() >= 1 &&
                           (is_smart_ptr_type(wctor->getType()) ||
                            is_non_null_wrapper_type(wctor->getType()) ||
                            is_nullable_ptr_type(wctor->getType()))) {
                    cur = is_shared_ptr_aliasing_ctor(ctx, wctor) ? wctor->getArg(1)
                                                                  : wctor->getArg(0);
                } else {
                    break;
                }
            }
        }

        void record_elem(const Expr* elem) {
            if (!elem) return;
            if (isa<CXXDefaultInitExpr>(elem)) {
                if (is_trackable_ptr_type(elem->getType())) out.insert(elem);
                return;
            }
            if (!is_trackable_ptr_type(elem->getType())) return;
            const Expr* cur = elem;
            while (cur) {
                if (isa<CXXConstructExpr>(cur) || isa<ConditionalOperator>(cur) ||
                    isa<BinaryConditionalOperator>(cur) || isa<CXXNewExpr>(cur)) {
                    break;
                }
                out.insert(cur);
                if (const auto* pe = dyn_cast<ParenExpr>(cur)) {
                    cur = pe->getSubExpr();
                } else if (const auto* ewc = dyn_cast<ExprWithCleanups>(cur)) {
                    cur = ewc->getSubExpr();
                } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(cur)) {
                    cur = mte->getSubExpr();
                } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(cur)) {
                    cur = bte->getSubExpr();
                } else if (const auto* ove = dyn_cast<OpaqueValueExpr>(cur)) {
                    cur = ove->getSourceExpr();
                } else {
                    break;
                }
            }
        }

    public:
        AggInitElemCollector(
            ASTContext& ctx,
            llvm::DenseSet<const Expr*>& out,
            llvm::DenseMap<const Expr*, llvm::SmallVector<RecvTrigger, 1>>& recv_triggers,
            llvm::DenseSet<const Expr*>& arg_alias_exprs)
            : ctx(ctx), out(out), recv_triggers(recv_triggers), arg_alias_exprs(arg_alias_exprs) {}

        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
        bool TraverseRequiresExpr(RequiresExpr*) { return true; }
        bool TraverseCXXTypeidExpr(CXXTypeidExpr* te) {
            if (!te || te->isTypeOperand() || !te->isPotentiallyEvaluated()) return true;
            return TraverseStmt(te->getExprOperand());
        }
        bool TraverseLambdaExpr(LambdaExpr* le) {
            if (!le) return true;
            for (const Expr* init : le->capture_inits()) {
                if (init) TraverseStmt(const_cast<Expr*>(init));
            }
            return true;
        }

        bool VisitInitListExpr(InitListExpr* ile) {
            if (!ile) return true;
            if (ile->isSemanticForm() && ile->getSyntacticForm()) return true;
            const InitListExpr* sem = ile->getSemanticForm() ? ile->getSemanticForm() : ile;
            if (!sem || !sem->getType()->isRecordType()) return true;
            for (unsigned i = 0; i < sem->getNumInits(); ++i) {
                const Expr* elem = sem->getInit(i);
                record_elem(elem);
                record_arg_alias(elem);
            }
            return true;
        }

#if LLVM_VERSION_MAJOR >= 16
        bool VisitCXXParenListInitExpr(CXXParenListInitExpr* pl) {
            if (!pl || !pl->getType()->isRecordType()) return true;
            for (const Expr* elem : pl->getInitExprs()) {
                record_elem(elem);
                record_arg_alias(elem);
            }
            return true;
        }
#endif

        bool VisitCallExpr(CallExpr* ce) {
            if (!ce || ce->isUnevaluatedBuiltinCall(ctx)) return true;
            const FunctionDecl* callee = ce->getDirectCallee();
            if (const auto* mc = dyn_cast<CXXMemberCallExpr>(ce)) {
                const Expr* obj = mc->getImplicitObjectArgument();
                if (obj) obj = obj->IgnoreParenImpCasts();
                const Expr* trigger = mc->getCallee() ? mc->getCallee()->IgnoreParens() : nullptr;
                if (const auto* bo = dyn_cast_or_null<BinaryOperator>(trigger);
                    bo && (bo->getOpcode() == BO_PtrMemI || bo->getOpcode() == BO_PtrMemD)) {
                    const Expr* lhs = bo->getLHS() ? bo->getLHS()->IgnoreParenImpCasts() : nullptr;
                    if (lhs && !isa<ConditionalOperator>(lhs) &&
                        !isa<BinaryConditionalOperator>(lhs)) {
                        trigger = lhs;
                    } else if (bo->getRHS()) {
                        trigger = bo->getRHS()->IgnoreParenImpCasts();
                    }
                }
                if (obj && trigger) {
                    recv_triggers[trigger].push_back({ce, obj, is_member_call_arrow(mc)});
                }
                if (const CXXMethodDecl* md = mc->getMethodDecl();
                    obj && md && md->getIdentifier() && md->getName() == "reset" &&
                    (is_smart_ptr_type(obj->getType()) || is_nullable_ptr_type(obj->getType())) &&
                    mc->getNumArgs() >= 1) {
                    const Expr* reset_arg = mc->getArg(0);
                    if (reset_arg && !isa<CXXDefaultArgExpr>(reset_arg)) {
                        record_elem(reset_arg);
                        record_arg_alias(reset_arg);
                    }
                }
            } else if (const auto* opcall = dyn_cast<CXXOperatorCallExpr>(ce)) {
                if (opcall->getOperator() == OO_Equal && opcall->getNumArgs() == 2) {
                    const Expr* rhs = opcall->getArg(1);
                    if (rhs && !isa<CXXDefaultInitExpr>(rhs)) {
                        record_elem(rhs);
                        record_arg_alias(rhs);
                    }
                }
                if (opcall->getOperator() == OO_Subscript && opcall->getNumArgs() >= 1) {
                    const Expr* recv = opcall->getArg(0);
                    if (recv && is_smart_ptr_type(recv->IgnoreParenImpCasts()->getType())) {
                        record_elem(recv);
                        record_elem(recv->IgnoreParenImpCasts());
                        record_arg_alias(recv);
                    }
                }
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                    md && !md->isStatic() && opcall->getNumArgs() >= 1) {
                    const Expr* recv = opcall->getArg(0)->IgnoreParenImpCasts();
                    if (recv) {
                        recv_triggers[recv].push_back({ce, recv, has_arrow_or_deref(recv)});
                    }
                }
            }
            if (!callee && !isa<CXXOperatorCallExpr>(ce) && !isa<CXXMemberCallExpr>(ce)) {
                const Expr* callee_expr = ce->getCallee();
                if (callee_expr && callee_expr->getType()->isFunctionPointerType()) {
                    record_elem(callee_expr);
                }
            } else if (const Expr* callee_expr = ce->getCallee()) {
                if (const auto* bo = dyn_cast_or_null<BinaryOperator>(callee_expr->IgnoreParens());
                    bo && (bo->getOpcode() == BO_PtrMemI || bo->getOpcode() == BO_PtrMemD)) {
                    if (bo->getOpcode() == BO_PtrMemI) record_elem(bo->getLHS());
                    record_elem(bo->getRHS());
                }
            }
            if (callee) {
                const unsigned arg_offset = StmtFlow::member_operator_arg_offset(ce, callee);
                for (unsigned i = arg_offset; i < ce->getNumArgs(); ++i) {
                    const unsigned param_idx = i - arg_offset;
                    const Expr* arg = ce->getArg(i);
                    if (arg && !isa<CXXDefaultArgExpr>(arg)) {
                        if (is_function_param_nonnull(callee, param_idx) ||
                            is_c_nonnull_arg(ctx, ce, callee, param_idx)) {
                            record_elem(arg);
                        }
                        if (param_idx >= callee->getNumParams() ||
                            !callee->getParamDecl(param_idx)->getType()->isReferenceType() ||
                            callee->getParamDecl(param_idx)
                                ->getType()
                                .getNonReferenceType()
                                .isConstQualified()) {
                            record_arg_alias(arg);
                        }
                    }
                }
            } else if (const FunctionProtoType* proto = StmtFlow::extract_callee_proto(ce)) {
                for (unsigned i = 0; i < ce->getNumArgs(); ++i) {
                    const Expr* arg = ce->getArg(i);
                    if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                    if (i < proto->getNumParams()) {
                        if (type_has_nonnull_qualifier(proto->getParamType(i))) {
                            record_elem(arg);
                        }
                        if (!proto->getParamType(i)->isReferenceType() ||
                            proto->getParamType(i).getNonReferenceType().isConstQualified()) {
                            record_arg_alias(arg);
                        }
                    } else {
                        record_arg_alias(arg);
                    }
                }
            } else {
                for (unsigned i = 0; i < ce->getNumArgs(); ++i) {
                    record_arg_alias(ce->getArg(i));
                }
            }
            return true;
        }

        bool VisitCXXConstructExpr(CXXConstructExpr* ce) {
            if (!ce) return true;
            const CXXConstructorDecl* cd = ce->getConstructor();
            if (!cd) return true;
            const bool is_ptr_wrapper_ctor =
                is_smart_ptr_type(ce->getType()) || is_nullable_ptr_type(ce->getType()) ||
                is_non_null_wrapper_type(ce->getType());
            for (unsigned i = 0; i < ce->getNumArgs(); ++i) {
                const Expr* arg = ce->getArg(i);
                if (!arg || isa<CXXDefaultArgExpr>(arg)) continue;
                if (is_ptr_wrapper_ctor || is_function_param_nonnull(cd, i)) {
                    record_elem(arg);
                }
                if (i >= cd->getNumParams() ||
                    !cd->getParamDecl(i)->getType()->isReferenceType() ||
                    cd->getParamDecl(i)->getType().getNonReferenceType().isConstQualified()) {
                    record_arg_alias(arg);
                }
            }
            return true;
        }

        bool VisitCXXNewExpr(CXXNewExpr* ne) {
            if (!ne) return true;
            const unsigned n_place = ne->getNumPlacementArgs();
            if (n_place == 0) return true;
            const bool is_std_place = is_std_placement_new(ne);
            const FunctionDecl* op_new = ne->getOperatorNew();
            const unsigned place_offset = ne->passAlignment() ? 2u : 1u;
            for (unsigned i = 0; i < n_place; ++i) {
                const Expr* parg = ne->getPlacementArg(i);
                if (!parg || isa<CXXDefaultArgExpr>(parg)) continue;
                record_arg_alias(parg);
                if ((is_std_place && i == 0) ||
                    (op_new && is_function_param_nonnull(op_new, i + place_offset))) {
                    record_elem(parg);
                }
            }
            return true;
        }

        bool VisitArraySubscriptExpr(ArraySubscriptExpr* ase) {
            if (!ase) return true;
            const Expr* base = ase->getBase();
            if (base && is_trackable_ptr_type(base->getType())) {
                record_elem(base);
                record_arg_alias(base);
            }
            return true;
        }

        bool VisitBinaryOperator(BinaryOperator* bo) {
            if (!bo) return true;
            if (bo->getOpcode() == BO_PtrMemI) {
                const Expr* lhs = bo->getLHS();
                if (lhs && is_trackable_ptr_type(lhs->getType())) {
                    record_elem(lhs);
                    record_arg_alias(lhs);
                }
            } else if (bo->getOpcode() == BO_Assign) {
                const Expr* rhs = bo->getRHS();
                if (rhs && !isa<CXXDefaultInitExpr>(rhs)) {
                    record_elem(rhs);
                    record_arg_alias(rhs);
                }
            }
            return true;
        }
    };

    bool run_cfg_on_stmt(const FunctionDecl* fn,
                         Stmt* root_stmt,
                         const FlowState& start_state,
                         bool is_fn_body,
                         bool emit_diags,
                         FlowState* joined_exit_out,
                         bool* has_normal_exit_out,
                         bool* cfg_built_out,
                         const llvm::DenseSet<const FieldDecl*>* omitted_ctor_fields,
                         const std::vector<PointerKey>* checked_ctor_fields,
                         const CXXConstructorDecl* active_checked_ctor,
                         std::set<NonNullContractKey>* exc_dirty_out = nullptr) {
        if (cfg_built_out) *cfg_built_out = false;
        if (!root_stmt) return true;
        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.PruneTriviallyFalseEdges = true;
        opts.AddEHEdges = true;
        // Emit aggregate init lists and pointer value sub-expressions so earlier elements in
        // `{p, (p = &x, 0)}` / `(p, (p = &x, 0))` are snapshotted at their exact evaluation point.
        opts.setAlwaysAdd(Stmt::InitListExprClass);
        opts.setAlwaysAdd(Stmt::CXXDefaultInitExprClass);
        opts.setAlwaysAdd(Stmt::CXXBindTemporaryExprClass);
#if LLVM_VERSION_MAJOR >= 16
        opts.setAlwaysAdd(Stmt::CXXParenListInitExprClass);
#endif
        opts.setAlwaysAdd(Stmt::ImplicitCastExprClass);
        opts.setAlwaysAdd(Stmt::DeclRefExprClass);
        opts.setAlwaysAdd(Stmt::MemberExprClass);
        opts.setAlwaysAdd(Stmt::ArraySubscriptExprClass);
        opts.setAlwaysAdd(Stmt::UnaryOperatorClass);
        opts.setAlwaysAdd(Stmt::CStyleCastExprClass);
        opts.setAlwaysAdd(Stmt::CXXStaticCastExprClass);
        opts.setAlwaysAdd(Stmt::CXXReinterpretCastExprClass);
        opts.setAlwaysAdd(Stmt::CXXConstCastExprClass);
        opts.setAlwaysAdd(Stmt::CXXFunctionalCastExprClass);
        llvm::DenseSet<const Stmt*> unevaluated_stmts;
        UnevaluatedStmtCollector(context, unevaluated_stmts).TraverseStmt(root_stmt);
        llvm::SmallPtrSet<const UnaryOperator*, 4> typeid_exempt_derefs;
        TypeidExemptDerefCollector(typeid_exempt_derefs).TraverseStmt(root_stmt);
        std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, root_stmt, &context, opts);
        if (!cfg) return !is_fn_body;
        if (cfg_built_out) *cfg_built_out = true;
        if (cfg->size() > 4096) {
            const SourceLocation err_loc = fn ? fn->getLocation() : root_stmt->getBeginLoc();
            report(err_loc,
                   "incomplete null-safety CFG analysis (function exceeds 4096 CFG blocks)");
            return false;
        }

        auto apply_implicit_dtor = [&](const CFGElement& elem, FlowState& state) {
            auto id = elem.getAs<CFGImplicitDtor>();
            if (!id) return;
            const CXXDestructorDecl* dtor = id->getDestructorDecl(context);
            if (!dtor || dtor->isTrivial()) return;
            if (auto aod = elem.getAs<CFGAutomaticObjDtor>()) {
                if (const VarDecl* vd = aod->getVarDecl()) {
                    redirty_obj_nonnull_contracts_for_key(state, PointerKey{vd, {}});
                    for (auto it = state.obj_nonnull_contracts.begin();
                         it != state.obj_nonnull_contracts.end();) {
                        if (it->first.root == vd) {
                            it = state.obj_nonnull_contracts.erase(it);
                        } else {
                            ++it;
                        }
                    }
                }
            } else if (auto td = elem.getAs<CFGTemporaryDtor>()) {
                if (const CXXBindTemporaryExpr* bte = td->getBindTemporaryExpr()) {
                    if (auto it = state.temp_nonnull_contracts.find(bte);
                        it != state.temp_nonnull_contracts.end()) {
                        state.dirty_nonnull_contracts.insert(it->second.begin(),
                                                             it->second.end());
                        state.temp_nonnull_contracts.erase(it);
                    }
                }
            } else if (auto md = elem.getAs<CFGMemberDtor>()) {
                if (const FieldDecl* fd = md->getFieldDecl()) {
                    PointerKey fk;
                    fk.root = nullptr;
                    fk.fields.push_back(fd);
                    redirty_obj_nonnull_contracts_for_key(state, fk);
                }
            } else if (elem.getAs<CFGBaseDtor>()) {
                redirty_obj_nonnull_contracts_for_key(state, PointerKey{nullptr, {}});
            } else if (auto dd = elem.getAs<CFGDeleteDtor>()) {
                if (const CXXDeleteExpr* de = dd->getDeleteExpr()) {
                    redirty_ptr_dtor_contracts(de, state);
                }
            }
            invalidate_all_escaped(state);
        };

        llvm::DenseSet<const Stmt*> cfg_stmts;
        llvm::DenseSet<const CXXDefaultInitExpr*> agg_this_default_inits;
        llvm::DenseMap<const Expr*, llvm::SmallVector<const Expr*, 2>> arm_to_conds;
        llvm::DenseSet<const Expr*> agg_init_exprs;
        llvm::DenseMap<const Expr*, llvm::SmallVector<RecvTrigger, 1>> recv_triggers;
        llvm::DenseSet<const Expr*> arg_alias_exprs;
        AggInitElemCollector(context, agg_init_exprs, recv_triggers, arg_alias_exprs)
            .TraverseStmt(root_stmt);
        auto register_agg_this_default_inits = [&](const Stmt* s) {
            if (!s) return;
            auto scan_agg = [&](QualType agg_ty, const Expr* const* inits, unsigned n) {
                const RecordDecl* rd = agg_ty->getAsRecordDecl();
                if (!rd || rd->isUnion()) return;
                for (unsigned i = 0; i < n; ++i) {
                    if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(inits[i])) {
                        if (expr_uses_enclosing_this(die->getExpr(), rd)) {
                            agg_this_default_inits.insert(die);
                        }
                    }
                }
            };
            if (const auto* ile = dyn_cast<InitListExpr>(s)) {
                const InitListExpr* sem = ile->getSemanticForm() ? ile->getSemanticForm() : ile;
                if (sem && sem->getType()->isRecordType()) {
                    scan_agg(sem->getType(), sem->getInits(), sem->getNumInits());
                }
            }
#if LLVM_VERSION_MAJOR >= 16
            else if (const auto* pl = dyn_cast<CXXParenListInitExpr>(s)) {
                if (pl->getType()->isRecordType()) {
                    const auto inits = pl->getInitExprs();
                    scan_agg(pl->getType(), inits.data(), static_cast<unsigned>(inits.size()));
                }
            }
#endif
        };
        auto register_cond_arm = [&](const Expr* arm, const Expr* cond_op) {
            if (!arm || !cond_op) return;
            arm_to_conds[arm].push_back(cond_op);
            if (const Expr* stripped = arm->IgnoreParens(); stripped && stripped != arm) {
                arm_to_conds[stripped].push_back(cond_op);
            }
        };
        auto register_cond_stmt = [&](const Stmt* s) {
            if (!s) return;
            if (const auto* co = dyn_cast<ConditionalOperator>(s);
                co && is_trackable_ptr_type(co->getType())) {
                register_cond_arm(co->getTrueExpr(), co);
                register_cond_arm(co->getFalseExpr(), co);
            } else if (const auto* bco = dyn_cast<BinaryConditionalOperator>(s);
                       bco && is_trackable_ptr_type(bco->getType())) {
                register_cond_arm(bco->getFalseExpr(), bco);
            }
        };
        for (const CFGBlock* block : *cfg) {
            if (!block) continue;
            for (const CFGElement& elem : *block) {
                if (auto cs = elem.getAs<CFGStmt>()) {
                    if (const Stmt* s = cs->getStmt()) {
                        cfg_stmts.insert(s);
                        register_cond_stmt(s);
                        register_agg_this_default_inits(s);
                    }
                }
            }
            register_cond_stmt(block->getTerminator().getStmt());
        }
        auto capture_cond_arm_result = [&](const Stmt* s, FlowState& st, PreMoveStatusMap& pm) {
            const auto* e = dyn_cast_or_null<Expr>(s);
            if (!e) return;
            if (auto rit = recv_triggers.find(e); rit != recv_triggers.end()) {
                StmtFlow snap_flow(*this, fn, st, /*diagnose=*/false, cfg_stmts, s, pm,
                                   &typeid_exempt_derefs);
                for (const RecvTrigger& rt : rit->second) {
                    FlowState::ReceiverTargetSnapshot snap;
                    llvm::SmallVector<std::pair<PointerKey, bool>, 4> rtargets;
                    snap_flow.collect_receiver_targets(rt.obj, rt.default_arrow, rtargets,
                                                       snap.has_unknown);
                    for (const auto& [rk, is_arrow] : rtargets) {
                        snap.direct_keys.insert({rk, is_arrow});
                        for (const PointerKey& unk : st.unknown_obj_ptrs) {
                            if (rk.has_prefix(unk)) {
                                snap.obj_has_unknown = true;
                                break;
                            }
                        }
                        bool matched_alias = false;
                        bool strict_mapped = false;
                        for (const auto& kv : st.obj_ptr_aliases) {
                            if (!rk.has_prefix(kv.first)) continue;
                            matched_alias = true;
                            const bool is_strict = kv.first.fields.size() < rk.fields.size();
                            llvm::SmallVector<const FieldDecl*, 4> suffix(
                                rk.fields.begin() + kv.first.fields.size(), rk.fields.end());
                            for (const PointerKey& atgt : kv.second) {
                                PointerKey mapped;
                                if (append_fields(atgt, suffix, mapped)) {
                                    snap.obj_targets.insert({mapped, is_arrow});
                                    if (is_strict) {
                                        snap.reset_targets.insert({mapped, is_arrow});
                                        strict_mapped = true;
                                    }
                                }
                            }
                        }
                        if (!matched_alias) {
                            snap.obj_targets.insert({rk, is_arrow});
                        }
                        if (!strict_mapped) {
                            snap.reset_targets.insert({rk, is_arrow});
                        }
                    }
                    st.pre_receiver_targets.erase(rt.call);
                    st.pre_receiver_targets.emplace(rt.call, std::move(snap));
                }
            }
            if (arg_alias_exprs.count(e) != 0 && !is_null_pointer_literal(context, e)) {
                FlowState::ArgAliasSnapshot snap;
                const Expr* alias_src = e;
                if (const auto* die = dyn_cast<CXXDefaultInitExpr>(alias_src)) {
                    alias_src = die->getExpr();
                }
                const Expr* target_e = strip_trivial_wrappers(alias_src);
                while (const auto* wctor = dyn_cast_or_null<CXXConstructExpr>(target_e)) {
                    if (!is_smart_ptr_type(wctor->getType()) &&
                        !is_non_null_wrapper_type(wctor->getType()) &&
                        !is_nullable_ptr_type(wctor->getType())) {
                        break;
                    }
                    if (wctor->getNumArgs() == 0) {
                        target_e = nullptr;
                        break;
                    }
                    target_e = strip_trivial_wrappers(
                        is_shared_ptr_aliasing_ctor(context, wctor) ? wctor->getArg(1)
                                                                    : wctor->getArg(0));
                }
                const QualType pt = extract_pointee_type(e->getType());
                bool captured = false;
                if (target_e && !pt.isNull() && !is_null_pointer_literal(context, target_e)) {
                    if (const auto* uo = dyn_cast<UnaryOperator>(target_e);
                        uo && uo->getOpcode() == UO_AddrOf) {
                        std::set<PointerKey> targets;
                        bool has_unknown = false;
                        collect_ref_target_keys(uo->getSubExpr(), st, targets, has_unknown);
                        if (pt->isRecordType()) {
                            snap.obj_targets.insert(targets.begin(), targets.end());
                            if (has_unknown) snap.obj_has_unknown = true;
                            captured = true;
                        } else if (is_trackable_ptr_type(pt) && !pt.isConstQualified()) {
                            snap.slot_targets.insert(targets.begin(), targets.end());
                            if (has_unknown) snap.slot_has_unknown = true;
                            captured = true;
                        }
                    } else {
                        PointerKey pk;
                        if (isa<CXXThisExpr>(target_e)) {
                            pk.root = nullptr;
                            if (pt->isRecordType()) {
                                snap.obj_targets.insert(pk);
                                captured = true;
                            }
                        } else if (extract_pointer_key_raw(target_e, st, pk)) {
                            if (pt->isRecordType()) {
                                bool matched_alias = false;
                                for (const PointerKey& unk : st.unknown_obj_ptrs) {
                                    if (pk.has_prefix(unk)) {
                                        snap.obj_has_unknown = true;
                                        break;
                                    }
                                }
                                for (const auto& kv : st.obj_ptr_aliases) {
                                    if (!pk.has_prefix(kv.first)) continue;
                                    matched_alias = true;
                                    llvm::SmallVector<const FieldDecl*, 4> suffix(
                                        pk.fields.begin() + kv.first.fields.size(),
                                        pk.fields.end());
                                    for (const PointerKey& tgt : kv.second) {
                                        PointerKey mapped;
                                        if (append_fields(tgt, suffix, mapped)) {
                                            snap.obj_targets.insert(mapped);
                                        }
                                    }
                                }
                                if (!matched_alias && st.proven_null.count(pk) == 0) {
                                    snap.obj_targets.insert(pk);
                                    snap.obj_has_unknown = true;
                                }
                                captured = true;
                            } else if (is_trackable_ptr_type(pt) && !pt.isConstQualified()) {
                                if (pk.root && pk.fields.empty()) {
                                    if (auto sit = st.ptr_slot_aliases.find(pk.root);
                                        sit != st.ptr_slot_aliases.end() && !sit->second.empty()) {
                                        snap.slot_targets.insert(sit->second.begin(),
                                                                 sit->second.end());
                                        if (st.unknown_ptr_slots.count(pk.root) != 0) {
                                            snap.slot_has_unknown = true;
                                        }
                                    } else if (st.proven_null.count(pk) == 0) {
                                        snap.slot_has_unknown = true;
                                    }
                                } else if (st.proven_null.count(pk) == 0) {
                                    snap.slot_has_unknown = true;
                                }
                                captured = true;
                            }
                        }
                    }
                }
                if (captured) {
                    st.pre_arg_targets.erase(e);
                    st.pre_arg_targets.emplace(e, std::move(snap));
                }
            }
            if (agg_init_exprs.count(e) != 0 && !isa<CXXConstructExpr>(e) &&
                !isa<ConditionalOperator>(e) && !isa<BinaryConditionalOperator>(e) &&
                !isa<CXXNewExpr>(e) && !(isa<CXXMemberCallExpr>(e) && pm.count(e) != 0) &&
                !(isa<CXXDefaultInitExpr>(e) && st.pre_expr_status.count(e) != 0)) {
                st.pre_expr_status.erase(e);
                pm.erase(e);
                const Expr* classify_src = e;
                if (const auto* die = dyn_cast<CXXDefaultInitExpr>(e)) {
                    classify_src = die->getExpr();
                }
                const NullStatus es = classify_expr(classify_src, st, nullptr, &pm);
                st.pre_expr_status[e] = es;
                pm[e] = es;
            }
            auto it = arm_to_conds.find(e);
            if (it == arm_to_conds.end()) return;
            const NullStatus arm_st = classify_expr(e, st, nullptr, &pm);
            for (const Expr* cond_op : it->second) {
                st.pre_expr_status[cond_op] = arm_st;
            }
        };
        auto prepare_cond_terminator_edge = [&](const CFGTerminator& term, bool branch_val,
                                                FlowState& edge_state,
                                                const PreMoveStatusMap& pm) {
            const Stmt* ts = term.getStmt();
            if (const auto* co = dyn_cast_or_null<ConditionalOperator>(ts);
                co && is_trackable_ptr_type(co->getType())) {
                edge_state.pre_expr_status.erase(co);
            } else if (const auto* bco = dyn_cast_or_null<BinaryConditionalOperator>(ts);
                       bco && is_trackable_ptr_type(bco->getType())) {
                edge_state.pre_expr_status.erase(bco);
                if (branch_val) {
                    edge_state.pre_expr_status[bco] =
                        classify_expr(bco->getCommon(), edge_state, nullptr, &pm);
                }
            }
        };

        const unsigned nblocks = cfg->getNumBlockIDs();
        std::vector<FlowState> in_states(nblocks);
        std::vector<bool> visited(nblocks, false);
        std::deque<const CFGBlock*> worklist;
        const CFGBlock* entry = &cfg->getEntry();
        in_states[entry->getBlockID()] = start_state;
        visited[entry->getBlockID()] = true;
        worklist.push_back(entry);

        using KnownBoolMap = llvm::DenseMap<const Expr*, bool>;

        auto refine_active_condition = [&](const auto& self, const Expr* cond, bool branch_val,
                                           const KnownBoolMap& known, FlowState& edge_state,
                                           bool& feasible) -> void {
            cond = strip_trivial_wrappers(cond);
            if (!cond || !feasible) return;
            if (auto it = known.find(cond); it != known.end()) {
                if (it->second != branch_val) feasible = false;
                return;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(cond); uo && uo->getOpcode() == UO_LNot) {
                self(self, uo->getSubExpr(), !branch_val, known, edge_state, feasible);
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(cond);
                bo && (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr)) {
                // In Clang's CFG, LHS of every BO_LAnd/BO_LOr was already evaluated and refined
                // in an earlier block unless short-circuited (caught by `known` above). Refining
                // only RHS avoids reapplying stale LHS proofs after RHS mutates the pointer.
                self(self, bo->getRHS(), branch_val, known, edge_state, feasible);
                return;
            }
            refine_condition(cond, branch_val, edge_state, feasible);
        };

        auto is_pure_logical_expr = [&](const auto& self, const Expr* e) -> bool {
            if (!e) return true;
            if (cfg_stmts.count(e) != 0) return true;
            if (const auto* pe = dyn_cast<ParenExpr>(e)) return self(self, pe->getSubExpr());
            if (const auto* imp = dyn_cast<ImplicitCastExpr>(e);
                imp && imp->getCastKind() == CK_NoOp) {
                return self(self, imp->getSubExpr());
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(e); uo && uo->getOpcode() == UO_LNot) {
                return self(self, uo->getSubExpr());
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e);
                bo && (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr)) {
                return self(self, bo->getLHS()) && self(self, bo->getRHS());
            }
            return false;
        };

        auto is_pure_logical_block = [&](const CFGBlock* b) -> bool {
            if (!b || b->succ_size() != 2) return false;
            const CFGTerminator bterm = b->getTerminator();
            if (!bterm.isStmtBranch() || !is_branch_terminator_stmt(bterm.getStmt())) return false;
            const Expr* bcond =
                dyn_cast_or_null<Expr>(b->getTerminatorCondition(/*StripParens=*/true));
            if (!bcond) return false;
            for (const CFGElement& elem : *b) {
                auto cs = elem.getAs<CFGStmt>();
                if (!cs) return false;
                const Stmt* s = cs->getStmt();
                if (!s) continue;
                if (const auto* bo = dyn_cast<BinaryOperator>(s);
                    bo && (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr)) {
                    if (!is_pure_logical_expr(is_pure_logical_expr, bo->getLHS()) ||
                        !is_pure_logical_expr(is_pure_logical_expr, bo->getRHS())) {
                        return false;
                    }
                    continue;
                }
                if (const auto* uo = dyn_cast<UnaryOperator>(s); uo && uo->getOpcode() == UO_LNot) {
                    if (!is_pure_logical_expr(is_pure_logical_expr, uo->getSubExpr())) return false;
                    continue;
                }
                if (const auto* e = dyn_cast<Expr>(s);
                    e && (agg_init_exprs.count(e) != 0 || arm_to_conds.count(e) != 0 ||
                          recv_triggers.count(e) != 0 || arg_alias_exprs.count(e) != 0)) {
                    return false;
                }
                if (isa<ParenExpr>(s) || isa<DeclRefExpr>(s)) continue;
                if (const auto* imp = dyn_cast<ImplicitCastExpr>(s)) {
                    switch (imp->getCastKind()) {
                        case CK_NoOp:
                        case CK_LValueToRValue:
                        case CK_PointerToBoolean:
                        case CK_MemberPointerToBoolean:
                        case CK_IntegralToBoolean:
                        case CK_FloatingToBoolean:
                        case CK_ArrayToPointerDecay:
                        case CK_FunctionToPointerDecay:
                        case CK_DerivedToBase:
                        case CK_UncheckedDerivedToBase:
                        case CK_NullToPointer:
                        case CK_NullToMemberPointer:
                        case CK_BitCast:
                        case CK_IntegralCast:
                            continue;
                        default:
                            return false;
                    }
                }
                return false;
            }
            return true;
        };

        auto propagate_edge = [&](const auto& self, const CFGBlock* succ,
                                  const FlowState& edge_state, const KnownBoolMap& known,
                                  unsigned depth) -> void {
            if (!succ) return;
            if (depth < 8 && is_pure_logical_block(succ)) {
                const unsigned sid = succ->getBlockID();
                if (merge_state_into(in_states[sid], edge_state, !visited[sid])) {
                    visited[sid] = true;
                }
                const CFGTerminator bterm = succ->getTerminator();
                const Expr* bcond =
                    dyn_cast_or_null<Expr>(succ->getTerminatorCondition(/*StripParens=*/true));
                const auto* bsc = dyn_cast_or_null<BinaryOperator>(bterm.getStmt());
                const bool b_is_sc =
                    bsc && (bsc->getOpcode() == BO_LAnd || bsc->getOpcode() == BO_LOr);
                unsigned bei = 0;
                for (const CFGBlock::AdjacentBlock& badj : succ->succs()) {
                    const unsigned cur_be = bei++;
                    const CFGBlock* bsucc = badj.getReachableBlock();
                    if (!bsucc) continue;
                    FlowState next_state = edge_state;
                    bool bfeas = true;
                    const bool bval = (cur_be == 0);
                    refine_active_condition(refine_active_condition, bcond, bval, known, next_state,
                                            bfeas);
                    if (!bfeas) continue;
                    KnownBoolMap next_known = known;
                    if (b_is_sc) {
                        if (bsc->getOpcode() == BO_LAnd && !bval) next_known[bsc] = false;
                        if (bsc->getOpcode() == BO_LOr && bval) next_known[bsc] = true;
                    }
                    self(self, bsucc, next_state, next_known, depth + 1);
                }
                return;
            }
            const unsigned sid = succ->getBlockID();
            const bool first = !visited[sid];
            if (merge_state_into(in_states[sid], edge_state, first)) {
                visited[sid] = true;
                worklist.push_back(succ);
            }
        };

        auto proto_is_nothrow = [](const FunctionProtoType* fpt) -> bool {
            if (!fpt) return false;
            const ExceptionSpecificationType est = fpt->getExceptionSpecType();
            return est == EST_BasicNoexcept || est == EST_NoexceptTrue ||
                   est == EST_DynamicNone || est == EST_NoThrow;
        };
        auto call_may_unwind = [&](const CallExpr* call) -> bool {
            if (!call || call->getBuiltinCallee() != 0) return false;
            if (const FunctionDecl* callee = call->getDirectCallee()) {
                if (callee->hasAttr<NoThrowAttr>()) return false;
                if (const auto* fpt = callee->getType()->getAs<FunctionProtoType>()) {
                    return !proto_is_nothrow(fpt);
                }
                return true;
            }
            if (const auto* fpt = StmtFlow::extract_callee_proto(call)) {
                return !proto_is_nothrow(fpt);
            }
            return true;
        };
        auto delete_may_unwind = [&](const CXXDeleteExpr* de) -> bool {
            if (!de) return false;
            if (const FunctionDecl* op_del = de->getOperatorDelete()) {
                if (!op_del->hasAttr<NoThrowAttr>()) {
                    if (const auto* fpt = op_del->getType()->getAs<FunctionProtoType>();
                        !proto_is_nothrow(fpt)) {
                        return true;
                    }
                }
            }
            const QualType dt = context.getBaseElementType(de->getDestroyedType());
            if (const CXXRecordDecl* rd = dt->getAsCXXRecordDecl()) {
                if (!rd->hasDefinition() || rd->isPolymorphic()) return true;
                const CXXDestructorDecl* dtor = rd->getDestructor();
                if (!dtor) return true;
                if (const auto* fpt = dtor->getType()->getAs<FunctionProtoType>();
                    !proto_is_nothrow(fpt)) {
                    return true;
                }
            }
            return false;
        };
        struct ExprUnwindFinder : public RecursiveASTVisitor<ExprUnwindFinder> {
            const decltype(call_may_unwind)& call_uw;
            const decltype(proto_is_nothrow)& proto_nt;
            const decltype(delete_may_unwind)& del_uw;
            llvm::SmallPtrSet<const Expr*, 16> seen_defaults;
            unsigned depth = 0;
            bool found = false;

            ExprUnwindFinder(const decltype(call_may_unwind)& c,
                             const decltype(proto_is_nothrow)& p,
                             const decltype(delete_may_unwind)& d)
                : call_uw(c), proto_nt(p), del_uw(d) {}

            bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
            bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
            bool TraverseRequiresExpr(RequiresExpr*) { return true; }
            bool TraverseLambdaExpr(LambdaExpr* le) {
                if (!le) return true;
                for (Expr* cinit : le->capture_inits()) {
                    if (cinit && !TraverseStmt(cinit)) return false;
                }
                return true;
            }
            bool VisitCXXThrowExpr(CXXThrowExpr*) {
                found = true;
                return false;
            }
            bool VisitCXXNewExpr(CXXNewExpr*) {
                found = true;
                return false;
            }
            bool VisitCXXDynamicCastExpr(CXXDynamicCastExpr*) {
                found = true;
                return false;
            }
            bool VisitCXXTypeidExpr(CXXTypeidExpr*) {
                found = true;
                return false;
            }
            bool VisitCallExpr(CallExpr* call) {
                if (call_uw(call)) {
                    found = true;
                    return false;
                }
                return true;
            }
            bool VisitCXXConstructExpr(CXXConstructExpr* ctor) {
                const CXXConstructorDecl* cd = ctor->getConstructor();
                if (!cd || !proto_nt(cd->getType()->getAs<FunctionProtoType>())) {
                    found = true;
                    return false;
                }
                return true;
            }
            bool VisitCXXDeleteExpr(CXXDeleteExpr* de) {
                if (del_uw(de)) {
                    found = true;
                    return false;
                }
                return true;
            }
            bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* da) {
                if (!da || !da->getExpr() || depth >= 8) return true;
                if (!seen_defaults.insert(da).second) return true;
                ++depth;
                const bool cont = TraverseStmt(da->getExpr());
                --depth;
                return cont && !found;
            }
            bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* die) {
                if (!die || !die->getExpr() || depth >= 8) return true;
                if (!seen_defaults.insert(die).second) return true;
                ++depth;
                const bool cont = TraverseStmt(die->getExpr());
                --depth;
                return cont && !found;
            }
        };
        auto expr_may_unwind = [&](const Expr* e) -> bool {
            if (!e) return false;
            ExprUnwindFinder finder(call_may_unwind, proto_is_nothrow, delete_may_unwind);
            finder.TraverseStmt(const_cast<Expr*>(e));
            return finder.found;
        };
        auto args_default_may_unwind = [&](const Expr* const* args, unsigned n) -> bool {
            for (unsigned i = 0; i < n; ++i) {
                if (const auto* da = dyn_cast_or_null<CXXDefaultArgExpr>(args[i])) {
                    if (expr_may_unwind(da)) return true;
                }
            }
            return false;
        };
        auto agg_defaults_may_unwind = [&](const Expr* const* inits, unsigned n) -> bool {
            for (unsigned i = 0; i < n; ++i) {
                if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(inits[i])) {
                    if (expr_may_unwind(die)) return true;
                }
            }
            return false;
        };
        auto stmt_may_unwind = [&](const Stmt* s) -> bool {
            if (!s) return false;
            if (isa<CXXThrowExpr>(s) || isa<CXXNewExpr>(s) || isa<CXXDynamicCastExpr>(s) ||
                isa<CXXTypeidExpr>(s)) {
                return true;
            }
            if (const auto* call = dyn_cast<CallExpr>(s)) {
                return call_may_unwind(call) ||
                       args_default_may_unwind(call->getArgs(), call->getNumArgs());
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
                const CXXConstructorDecl* cd = ctor->getConstructor();
                if (!cd) return true;
                const auto* fpt = cd->getType()->getAs<FunctionProtoType>();
                return !proto_is_nothrow(fpt) ||
                       args_default_may_unwind(ctor->getArgs(), ctor->getNumArgs());
            }
            if (const auto* de = dyn_cast<CXXDeleteExpr>(s)) {
                return delete_may_unwind(de);
            }
            if (const auto* da = dyn_cast<CXXDefaultArgExpr>(s)) {
                return expr_may_unwind(da);
            }
            if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s)) {
                return expr_may_unwind(die);
            }
            if (const auto* ile = dyn_cast<InitListExpr>(s)) {
                const InitListExpr* sem = ile->getSemanticForm() ? ile->getSemanticForm() : ile;
                return sem && agg_defaults_may_unwind(sem->getInits(), sem->getNumInits());
            }
#if LLVM_VERSION_MAJOR >= 16
            if (const auto* pl = dyn_cast<CXXParenListInitExpr>(s)) {
                const auto inits = pl->getInitExprs();
                return agg_defaults_may_unwind(inits.data(), static_cast<unsigned>(inits.size()));
            }
#endif
            return false;
        };
        bool any_dirty_contract_seen = !start_state.dirty_nonnull_contracts.empty() ||
                                       !start_state.obj_nonnull_contracts.empty() ||
                                       !start_state.temp_nonnull_contracts.empty();
        std::set<NonNullContractKey> unhandled_exc_dirty;
        unsigned steps = 0;
        while (!worklist.empty() && steps < 65536) {
            ++steps;
            const CFGBlock* block = worklist.front();
            worklist.pop_front();
            FlowState state = in_states[block->getBlockID()];
            PreMoveStatusMap block_pre_move;
            std::set<NonNullContractKey> block_exc_dirty;
            bool block_may_unwind = false;
            for (const CFGElement& elem : *block) {
                if (auto cs = elem.getAs<CFGStmt>()) {
                    const Stmt* s = cs->getStmt();
                    if (!s || unevaluated_stmts.count(s) != 0) continue;
                    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s);
                        die && agg_this_default_inits.count(die) != 0) {
                        continue;
                    }
                    if (stmt_may_unwind(s)) block_may_unwind = true;
                    StmtFlow flow(*this, fn, state, /*diagnose=*/false, cfg_stmts, s,
                                  block_pre_move, &typeid_exempt_derefs, &block_exc_dirty);
                    flow.TraverseStmt(const_cast<Stmt*>(s));
                    capture_cond_arm_result(s, state, block_pre_move);
                } else {
                    if (auto id = elem.getAs<CFGImplicitDtor>()) {
                        if (const CXXDestructorDecl* dtor = id->getDestructorDecl(context)) {
                            if (const auto* fpt = dtor->getType()->getAs<FunctionProtoType>();
                                !proto_is_nothrow(fpt)) {
                                block_may_unwind = true;
                            }
                        }
                    }
                    apply_implicit_dtor(elem, state);
                }
            }
            if (!state.dirty_nonnull_contracts.empty() || !block_exc_dirty.empty() ||
                !state.obj_nonnull_contracts.empty() || !state.temp_nonnull_contracts.empty()) {
                any_dirty_contract_seen = true;
            }

            const CFGTerminator term = block->getTerminator();
            const Expr* term_cond =
                term.isStmtBranch() && is_branch_terminator_stmt(term.getStmt())
                    ? dyn_cast_or_null<Expr>(block->getTerminatorCondition(/*StripParens=*/true))
                    : nullptr;
            const auto* term_sc = dyn_cast_or_null<BinaryOperator>(term.getStmt());
            const bool is_sc_term =
                term_sc && (term_sc->getOpcode() == BO_LAnd || term_sc->getOpcode() == BO_LOr);
            const bool is_cond_branch = term_cond != nullptr && block->succ_size() == 2;
            bool has_unwind_succ = false;
            unsigned edge_idx = 0;
            for (const CFGBlock::AdjacentBlock& adj : block->succs()) {
                const unsigned cur_edge = edge_idx++;
                const CFGBlock* succ = adj.getReachableBlock();
                if (!succ) continue;

                FlowState edge_state = state;
                if (!term.getStmt() && block->succ_size() >= 2 && cur_edge > 0) {
                    if (!block_may_unwind && block_exc_dirty.empty()) continue;
                    has_unwind_succ = true;
                    edge_state.dirty_nonnull_contracts.insert(block_exc_dirty.begin(),
                                                              block_exc_dirty.end());
                }
                bool feasible = true;
                KnownBoolMap edge_known;
                if (is_cond_branch) {
                    const bool branch_val = (cur_edge == 0);
                    refine_active_condition(refine_active_condition, term_cond, branch_val,
                                            edge_known, edge_state, feasible);
                    prepare_cond_terminator_edge(term, branch_val, edge_state, block_pre_move);
                    if (is_sc_term) {
                        if (term_sc->getOpcode() == BO_LAnd && !branch_val)
                            edge_known[term_sc] = false;
                        if (term_sc->getOpcode() == BO_LOr && branch_val)
                            edge_known[term_sc] = true;
                    }
                }
                if (!feasible) continue;

                propagate_edge(propagate_edge, succ, edge_state, edge_known, /*depth=*/0);
            }
            if (!block_exc_dirty.empty() && !has_unwind_succ) {
                unhandled_exc_dirty.insert(block_exc_dirty.begin(), block_exc_dirty.end());
            }
        }

        // 4. Diagnostic pass over every reachable CFG block at fixed point.
        if (emit_diags) for (const CFGBlock* block : *cfg) {
            if (!block || !visited[block->getBlockID()]) continue;
            FlowState state = in_states[block->getBlockID()];
            PreMoveStatusMap block_pre_move;
            for (const CFGElement& elem : *block) {
                if (auto cs = elem.getAs<CFGStmt>()) {
                    const Stmt* s = cs->getStmt();
                    if (!s || unevaluated_stmts.count(s) != 0) continue;
                    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s);
                        die && agg_this_default_inits.count(die) != 0) {
                        continue;
                    }
                    StmtFlow flow(*this, fn, state, /*diagnose=*/true, cfg_stmts, s,
                                  block_pre_move, &typeid_exempt_derefs);
                    flow.TraverseStmt(const_cast<Stmt*>(s));
                    capture_cond_arm_result(s, state, block_pre_move);
                } else {
                    apply_implicit_dtor(elem, state);
                }
            }
        }

        // 5. Verify SAFECPP_NONNULL fields (including array elements) on normal exits and
        // surviving persistent contracts on both normal and exceptional exits (exempting `*this`
        // inside constructors and destructors when unwinding).
        const bool check_ctor_fields =
            is_fn_body && fn && active_checked_ctor && checked_ctor_fields &&
            !checked_ctor_fields->empty();
        const bool check_dirty_exit = is_fn_body && fn && any_dirty_contract_seen;
        const bool check_exc_dirty = exc_dirty_out != nullptr && any_dirty_contract_seen;
        if (joined_exit_out || check_ctor_fields || check_dirty_exit || check_exc_dirty) {
            const bool exempt_this_on_exc =
                fn && (isa<CXXConstructorDecl>(fn) || isa<CXXDestructorDecl>(fn));
            const CFGBlock& exit_block = cfg->getExit();
            std::set<PointerKey> unestablished;
            std::set<NonNullContractKey> exit_dirty;
            auto record_exc_dirty_set = [&](const std::set<NonNullContractKey>& dirty) {
                if (!check_dirty_exit && !check_exc_dirty) return;
                for (const NonNullContractKey& dk : dirty) {
                    if (exempt_this_on_exc && !dk.key.root) continue;
                    if (check_dirty_exit) exit_dirty.insert(dk);
                    if (check_exc_dirty) exc_dirty_out->insert(dk);
                }
            };
            auto record_exc_dirty = [&](const FlowState& st) {
                record_exc_dirty_set(st.dirty_nonnull_contracts);
            };
            auto redirty_live_dtors = [&](const FlowState& st) {
                // Clang's CFG can bypass automatic/temporary destructor blocks on direct
                // `throw`/unwind edges without a local catch; re-dirty contracts held by live
                // non-trivially destructible local objects and temporaries.
                for (const auto& kv : st.obj_nonnull_contracts) {
                    const VarDecl* vd = kv.first.root;
                    if (!vd || !vd->hasLocalStorage()) continue;
                    const QualType elem_ty =
                        context.getBaseElementType(vd->getType().getNonReferenceType());
                    if (const CXXRecordDecl* rd = elem_ty->getAsCXXRecordDecl();
                        rd && rd->hasDefinition() && !rd->hasTrivialDestructor()) {
                        record_exc_dirty_set(kv.second);
                    }
                }
                for (const auto& kv : st.temp_nonnull_contracts) {
                    record_exc_dirty_set(kv.second);
                }
            };
            record_exc_dirty_set(unhandled_exc_dirty);
            for (const CFGBlock::AdjacentBlock& padj : exit_block.preds()) {
                const CFGBlock* pred = padj.getReachableBlock();
                if (!pred || !visited[pred->getBlockID()]) continue;
                const bool is_noreturn_block = pred->hasNoReturnElement();
                bool is_throw_block = false;
                bool noreturn_may_unwind = false;
                bool pred_may_unwind = false;
                FlowState exit_state = in_states[pred->getBlockID()];
                PreMoveStatusMap exit_pre_move;
                std::set<NonNullContractKey> pred_exc_dirty;
                for (const CFGElement& elem : *pred) {
                    if (auto cs = elem.getAs<CFGStmt>()) {
                        const Stmt* s = cs->getStmt();
                        if (!s || unevaluated_stmts.count(s) != 0) continue;
                        if (isa<CXXThrowExpr>(s)) {
                            is_throw_block = true;
                            break;
                        }
                        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(s);
                            die && agg_this_default_inits.count(die) != 0) {
                            continue;
                        }
                        if (stmt_may_unwind(s)) pred_may_unwind = true;
                        StmtFlow flow(*this, fn, exit_state, /*diagnose=*/false, cfg_stmts, s,
                                      exit_pre_move, &typeid_exempt_derefs, &pred_exc_dirty);
                        flow.TraverseStmt(const_cast<Stmt*>(s));
                        capture_cond_arm_result(s, exit_state, exit_pre_move);
                        if (is_noreturn_block) {
                            if (const auto* call = dyn_cast<CallExpr>(s)) {
                                const FunctionDecl* callee = call->getDirectCallee();
                                if (callee && callee->isNoReturn() && call_may_unwind(call)) {
                                    noreturn_may_unwind = true;
                                } else if (!callee) {
                                    if (const auto* fpt = StmtFlow::extract_callee_proto(call);
                                        fpt && fpt->getNoReturnAttr() && !fpt->isNothrow()) {
                                        noreturn_may_unwind = true;
                                    }
                                }
                            }
                        }
                    } else {
                        if (auto id = elem.getAs<CFGImplicitDtor>()) {
                            if (const CXXDestructorDecl* dtor = id->getDestructorDecl(context)) {
                                if (const auto* fpt = dtor->getType()->getAs<FunctionProtoType>();
                                    !proto_is_nothrow(fpt)) {
                                    pred_may_unwind = true;
                                }
                            }
                        }
                        apply_implicit_dtor(elem, exit_state);
                    }
                }
                if (is_throw_block || is_noreturn_block) {
                    if (is_throw_block || noreturn_may_unwind) {
                        record_exc_dirty(exit_state);
                        redirty_live_dtors(exit_state);
                    }
                    record_exc_dirty_set(pred_exc_dirty);
                    continue;
                }

                const CFGTerminator pterm = pred->getTerminator();
                const Expr* pcond =
                    pterm.isStmtBranch() && is_branch_terminator_stmt(pterm.getStmt())
                        ? dyn_cast_or_null<Expr>(pred->getTerminatorCondition(/*StripParens=*/true))
                        : nullptr;
                const bool p_is_cond = pcond != nullptr && pred->succ_size() == 2;
                unsigned sei = 0;
                for (const CFGBlock::AdjacentBlock& sadj : pred->succs()) {
                    const unsigned cur_se = sei++;
                    if (sadj.getReachableBlock() != &exit_block) continue;
                    // With AddEHEdges enabled, a throwing call splits its block with no terminator
                    // statement: succ[0] is the normal fallthrough and succ[1..] are unwind edges.
                    if (!pterm.getStmt() && pred->succ_size() >= 2 && cur_se > 0) {
                        if (!pred_may_unwind && pred_exc_dirty.empty()) continue;
                        record_exc_dirty(exit_state);
                        redirty_live_dtors(exit_state);
                        record_exc_dirty_set(pred_exc_dirty);
                        continue;
                    }
                    FlowState edge_exit = exit_state;
                    bool feasible = true;
                    if (p_is_cond) {
                        KnownBoolMap empty_known;
                        refine_active_condition(refine_active_condition, pcond, cur_se == 0,
                                                empty_known, edge_exit, feasible);
                    }
                    if (!feasible) continue;
                    if (joined_exit_out && has_normal_exit_out) {
                        merge_state_into(*joined_exit_out, edge_exit, !*has_normal_exit_out);
                        *has_normal_exit_out = true;
                    }
                    if (check_ctor_fields) {
                        for (const PointerKey& fk : *checked_ctor_fields) {
                            const bool is_omitted =
                                omitted_ctor_fields && fk.fields.size() == 1 &&
                                omitted_ctor_fields->count(fk.fields[0]) != 0;
                            if (is_omitted) {
                                if (edge_exit.proven_nonnull.count(fk) == 0) {
                                    unestablished.insert(fk);
                                }
                            } else if (edge_exit.proven_nonnull.count(fk) == 0 &&
                                       (edge_exit.may_be_null.count(fk) != 0 ||
                                        edge_exit.proven_null.count(fk) != 0)) {
                                unestablished.insert(fk);
                            }
                        }
                    }
                    if (check_dirty_exit) {
                        exit_dirty.insert(edge_exit.dirty_nonnull_contracts.begin(),
                                          edge_exit.dirty_nonnull_contracts.end());
                    }
                }
            }
            if (check_ctor_fields) {
                for (const PointerKey& fk : *checked_ctor_fields) {
                    if (unestablished.count(fk) == 0) continue;
                    const CXXRecordDecl* rec = active_checked_ctor->getParent();
                    const std::string cname =
                        (rec && rec->getIdentifier()) ? rec->getNameAsString() : "constructor";
                    const std::string field_label =
                        (fk.fields.size() == 1 && fk.fields[0]) ? fk.fields[0]->getNameAsString()
                                                                : fk.describe();
                    report(SourceRange(active_checked_ctor->getLocation(), active_checked_ctor->getLocation()),
                           "constructor '" + cname +
                               "' exits without establishing non-null contract for SAFECPP_NONNULL "
                               "field '" +
                               field_label + "'");
                }
            }
            for (const NonNullContractKey& dk : exit_dirty) {
                if (check_ctor_fields && !dk.is_array_elem && unestablished.count(dk.key) != 0) {
                    continue;
                }
                if (active_checked_ctor && !dk.key.root && !dk.key.fields.empty()) {
                    const CXXRecordDecl* rec = active_checked_ctor->getParent();
                    const std::string cname =
                        (rec && rec->getIdentifier()) ? rec->getNameAsString() : "constructor";
                    const std::string field_label =
                        (dk.key.fields.size() == 1 && dk.key.fields[0])
                            ? dk.key.fields[0]->getNameAsString()
                            : dk.key.describe();
                    report(SourceRange(active_checked_ctor->getLocation(), active_checked_ctor->getLocation()),
                           "constructor '" + cname +
                               "' exits without establishing non-null contract for SAFECPP_NONNULL "
                               "field '" +
                               field_label + "'");
                } else {
                    std::string kind;
                    const std::string label = describe_nonnull_contract(dk, kind);
                    std::string fn_name = fn->getNameAsString();
                    if (fn_name.empty()) fn_name = "function";
                    report(SourceRange(fn->getLocation(), fn->getLocation()),
                           "function '" + fn_name +
                               "' exits without upholding non-null contract for SAFECPP_NONNULL " +
                               kind + " '" + label + "'");
                }
            }
        }
        return true;
    }

    void analyze_function(const FunctionDecl* fn) {
        if (!fn || !fn->hasBody() || fn->isDependentContext()) return;
        if (!in_scope(fn->getLocation())) return;

        const CXXRecordDecl* this_rec = nullptr;
        if (const auto* md = dyn_cast<CXXMethodDecl>(fn); md && !md->isStatic()) {
            this_rec = md->getParent();
        }
        llvm::SaveAndRestore<const CXXRecordDecl*> this_rec_guard(current_this_rec, this_rec);

        // 2. Build entry state from parameter contracts and caller-supplied parameter aliasing.
        FlowState entry_state;
        struct AliasParam {
            PointerKey key;
            QualType ty;
            const CXXRecordDecl* rec = nullptr;
            bool is_record = false;
            bool is_const = false;
            bool is_ptr_ref = false;
            bool is_ptr_to_ptr = false;
        };
        auto record_types_alias_compatible = [](const CXXRecordDecl* a, const CXXRecordDecl* b) {
            if (!a || !b) return false;
            a = a->getCanonicalDecl();
            b = b->getCanonicalDecl();
            if (a == b) return true;
            if (!a->hasDefinition() || !b->hasDefinition()) return false;
            return a->isDerivedFrom(b) || b->isDerivedFrom(a);
        };
        auto collect_subobject_paths =
            [&](const auto& self, const CXXRecordDecl* owner_rec, const CXXRecordDecl* target_rec,
                llvm::SmallVector<const FieldDecl*, 4>& path,
                std::vector<llvm::SmallVector<const FieldDecl*, 4>>& out,
                unsigned depth) -> void {
            if (!owner_rec || !owner_rec->isCompleteDefinition() || !target_rec || depth >= 4)
                return;
            for (const FieldDecl* fd : owner_rec->fields()) {
                if (!fd) continue;
                const auto* frec = fd->getType()->getAsCXXRecordDecl();
                if (!frec) continue;
                path.push_back(fd);
                if (record_types_alias_compatible(frec, target_rec)) {
                    out.push_back(path);
                } else {
                    self(self, frec, target_rec, path, out, depth + 1);
                }
                path.pop_back();
            }
        };

        std::vector<AliasParam> alias_params;
        if (const auto* md = dyn_cast<CXXMethodDecl>(fn);
            md && !md->isStatic() && md->getParent()) {
            PointerKey this_key;
            this_key.root = nullptr;
            if (!isa<CXXConstructorDecl>(md)) {
                entry_state.unknown_obj_ptrs.insert(this_key);
            }
            alias_params.push_back(AliasParam{this_key, QualType{}, md->getParent(),
                                              /*is_record=*/true, /*is_const=*/md->isConst(),
                                              false, false});
        }
        for (unsigned i = 0; i < fn->getNumParams(); ++i) {
            const ParmVarDecl* param = fn->getParamDecl(i);
            const QualType pt = param->getType();
            if (is_trackable_ptr_type(pt)) {
                PointerKey key;
                key.root = param;
                if (is_function_param_nonnull(fn, i) && overrides_permit_nonnull_param(fn, i)) {
                    entry_state.proven_nonnull.insert(key);
                } else if (is_decl_annotated_nullable(param, pt)) {
                    entry_state.may_be_null.insert(key);
                }
            }
            if (pt->isReferenceType()) {
                const QualType non_ref = pt.getNonReferenceType();
                PointerKey key;
                key.root = param;
                if (non_ref->isRecordType()) {
                    entry_state.unknown_obj_ptrs.insert(key);
                    alias_params.push_back(AliasParam{key, non_ref, non_ref->getAsCXXRecordDecl(),
                                                      /*is_record=*/true,
                                                      non_ref.isConstQualified(), false, false});
                } else if (is_smart_ptr_type(non_ref) || is_non_null_wrapper_type(non_ref)) {
                    const QualType pointee = extract_pointee_type(non_ref);
                    if (!pointee.isNull() && pointee->isRecordType()) {
                        entry_state.unknown_obj_ptrs.insert(key);
                        if (is_shared_ptr_type(non_ref)) {
                            if (!pointee.isConstQualified())
                                entry_state.escaped_obj_keys.insert(key);
                            else
                                entry_state.const_escaped_obj_keys.insert(key);
                        }
                        alias_params.push_back(AliasParam{key, pointee,
                                                          pointee->getAsCXXRecordDecl(),
                                                          /*is_record=*/true,
                                                          pointee.isConstQualified(), false,
                                                          false});
                    }
                    if (is_trackable_ptr_type(non_ref)) {
                        alias_params.push_back(AliasParam{key, non_ref, nullptr, false,
                                                          non_ref.isConstQualified(),
                                                          /*is_ptr_ref=*/true, false});
                    }
                } else if (is_trackable_ptr_type(non_ref)) {
                    alias_params.push_back(AliasParam{key, non_ref, nullptr, false,
                                                      non_ref.isConstQualified(),
                                                      /*is_ptr_ref=*/true, false});
                }
            } else if (pt->isPointerType()) {
                const QualType pointee = pt->getPointeeType();
                PointerKey key;
                key.root = param;
                if (pointee->isRecordType()) {
                    entry_state.unknown_obj_ptrs.insert(key);
                    alias_params.push_back(AliasParam{key, pointee, pointee->getAsCXXRecordDecl(),
                                                      /*is_record=*/true,
                                                      pointee.isConstQualified(), false, false});
                } else if (pointee->isPointerType() && !pointee.isConstQualified()) {
                    entry_state.unknown_ptr_slots.insert(param);
                    alias_params.push_back(AliasParam{key, pointee, nullptr, false, false, false,
                                                      /*is_ptr_to_ptr=*/true});
                }
            } else if (is_smart_ptr_type(pt) || is_non_null_wrapper_type(pt)) {
                const QualType pointee = extract_pointee_type(pt);
                if (!pointee.isNull() && pointee->isRecordType()) {
                    PointerKey key;
                    key.root = param;
                    entry_state.unknown_obj_ptrs.insert(key);
                    if (is_shared_ptr_type(pt)) {
                        if (!pointee.isConstQualified())
                            entry_state.escaped_obj_keys.insert(key);
                        else
                            entry_state.const_escaped_obj_keys.insert(key);
                    }
                    alias_params.push_back(AliasParam{key, pointee, pointee->getAsCXXRecordDecl(),
                                                      /*is_record=*/true,
                                                      pointee.isConstQualified(), false, false});
                }
            }
        }
        // Seed pairwise possible-alias relationships among caller-supplied reference/pointer
        // parameters (and `this`) without inserting them into `escaped_obj_keys`, so const calls
        // and unrelated locals remain precise.
        for (size_t i = 0; i < alias_params.size(); ++i) {
            const AliasParam& src = alias_params[i];
            for (size_t j = 0; j < alias_params.size(); ++j) {
                if (i == j) continue;
                const AliasParam& dst = alias_params[j];
                if (src.is_record && dst.is_record) {
                    const CXXRecordDecl* srec = src.rec;
                    const CXXRecordDecl* drec = dst.rec;
                    if (!srec || !drec) continue;
                    if (record_types_alias_compatible(srec, drec)) {
                        entry_state.obj_ptr_aliases[src.key].insert(dst.key);
                    }
                    llvm::SmallVector<const FieldDecl*, 4> path;
                    std::vector<llvm::SmallVector<const FieldDecl*, 4>> subpaths;
                    collect_subobject_paths(collect_subobject_paths, drec, srec, path, subpaths, 0);
                    for (const auto& sp : subpaths) {
                        PointerKey mapped;
                        if (append_fields(dst.key, sp, mapped)) {
                            entry_state.obj_ptr_aliases[src.key].insert(mapped);
                        }
                    }
                } else if (src.is_ptr_ref && dst.is_ptr_ref && !src.is_const && src.key.root &&
                           src.ty.getCanonicalType().getUnqualifiedType() ==
                               dst.ty.getCanonicalType().getUnqualifiedType()) {
                    entry_state.multi_ref_aliases[src.key.root].insert(dst.key);
                } else if (src.is_ptr_to_ptr && dst.is_ptr_ref && src.key.root &&
                           src.ty.getCanonicalType().getUnqualifiedType() ==
                               dst.ty.getCanonicalType().getUnqualifiedType()) {
                    entry_state.ptr_slot_aliases[src.key.root].insert(dst.key);
                }
            }
        }

        // 2b. Analyze constructor member initializers through the CFG in declaration order
        // (including in-class default member initializers) so side effects inside arguments run
        // before parent non-null sink checks and earlier sibling expressions are snapshotted.
        if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fn)) {
            llvm::DenseSet<const Stmt*> empty_cfg;
            for (const CXXCtorInitializer* init : ctor->inits()) {
                if (!init || (!init->isWritten() && !init->isInClassMemberInitializer()) ||
                    !init->getInit())
                    continue;
                const Expr* init_expr = init->getInit();
                SourceRange diag_range = init->getSourceRange();
                if (const auto* def_init = dyn_cast<CXXDefaultInitExpr>(init_expr)) {
                    init_expr = def_init->getExpr();
                    if (!init_expr) continue;
                    diag_range = init_expr->getSourceRange();
                }
                FlowState init_exit_state;
                bool has_normal_exit = false;
                std::set<NonNullContractKey> init_exc_dirty;
                if (!run_cfg_on_stmt(fn, const_cast<Expr*>(init_expr), entry_state,
                                     /*is_fn_body=*/false, /*emit_diags=*/true,
                                     &init_exit_state, &has_normal_exit, nullptr,
                                     nullptr, nullptr, nullptr, &init_exc_dirty)) {
                    return;
                }
                if (!init_exc_dirty.empty()) {
                    std::string fn_name = fn->getNameAsString();
                    if (fn_name.empty()) fn_name = "constructor";
                    for (const NonNullContractKey& dk : init_exc_dirty) {
                        std::string kind;
                        const std::string label = describe_nonnull_contract(dk, kind);
                        report(SourceRange(fn->getLocation(), fn->getLocation()),
                               "function '" + fn_name +
                                   "' exits without upholding non-null contract for "
                                   "SAFECPP_NONNULL " +
                                   kind + " '" + label + "'");
                    }
                }
                if (!has_normal_exit) continue;
                entry_state = std::move(init_exit_state);
                if (const FieldDecl* fd = init->getMember()) {
                    if (is_trackable_ptr_type(fd->getType())) {
                        if (is_decl_annotated_nonnull(fd, fd->getType())) {
                            check_nonnull_expr(init_expr, diag_range, entry_state,
                                               "initialization of SAFECPP_NONNULL field '" +
                                                   fd->getNameAsString() + "'");
                        }
                        PointerKey fk;
                        fk.root = nullptr;
                        fk.fields.push_back(fd);
                        set_key_status(entry_state, fk, classify_expr(init_expr, entry_state));
                    } else if (!fd->getType()->isReferenceType() &&
                               (fd->getType()->isRecordType() || fd->getType()->isArrayType())) {
                        PointerKey fk;
                        fk.root = nullptr;
                        fk.fields.push_back(fd);
                        record_obj_nonnull_contracts(fk, init_expr, entry_state, /*depth=*/0);
                        if (fd->getType()->isRecordType()) {
                            PreMoveStatusMap xfer_pre_move;
                            StmtFlow xfer_flow(*this, fn, entry_state, /*diagnose=*/false,
                                               empty_cfg, init_expr, xfer_pre_move);
                            xfer_flow.transfer_record_init_statuses(fk, init_expr, /*depth=*/0);
                        }
                    } else if (fd->getType()->isPointerType() &&
                               fd->getType()->getPointeeType()->isRecordType()) {
                        std::set<NonNullContractKey> pkeys;
                        collect_expr_nonnull_contracts(init_expr, QualType{}, entry_state, pkeys,
                                                       0);
                        if (!pkeys.empty()) {
                            PointerKey fk;
                            fk.root = nullptr;
                            fk.fields.push_back(fd);
                            entry_state.obj_nonnull_contracts[fk].insert(pkeys.begin(),
                                                                         pkeys.end());
                        }
                    }
                }
            }
        }

        // 2c. Track SAFECPP_NONNULL fields in user-provided constructors:
        // - Omitted fields of non-delegating constructors start as may-be-null (never trusted at
        //   entry before assignment) and must reach proven-non-null on every normal exit.
        // - Initialized fields, delegating constructors, and embedded non-union record subobjects
        //   must not exit in may-be-null / proven-null state without being re-established.
        llvm::DenseSet<const FieldDecl*> omitted_nonnull_ctor_fields;
        std::vector<PointerKey> checked_nonnull_ctor_fields;
        const CXXConstructorDecl* checked_ctor = nullptr;
        if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fn);
            ctor && !ctor->isDefaulted() && !ctor->isDeleted() && ctor->isUserProvided() &&
            ctor->getParent() && ctor->getParent()->isCompleteDefinition() &&
            !ctor->getParent()->isUnion()) {
            checked_ctor = ctor;
            llvm::DenseSet<const FieldDecl*> init_fields;
            llvm::DenseSet<const FieldDecl*> explicit_init_fields;
            llvm::DenseSet<const CXXRecordDecl*> written_base_inits;
            if (!ctor->isDelegatingConstructor()) {
                for (const CXXCtorInitializer* init : ctor->inits()) {
                    if (!init) continue;
                    if ((init->isMemberInitializer() || init->isInClassMemberInitializer()) &&
                        init->getMember()) {
                        init_fields.insert(init->getMember());
                        if (init->isWritten() || init->isInClassMemberInitializer()) {
                            explicit_init_fields.insert(init->getMember());
                        }
                    } else if (init->isBaseInitializer() && init->isWritten() &&
                               init->getBaseClass()) {
                        if (const auto* brd = init->getBaseClass()->getAsCXXRecordDecl()) {
                            written_base_inits.insert(brd->getCanonicalDecl());
                        }
                    }
                }
            }
            std::set<PointerKey> checked_set;
            auto collect_ctor_nonnull_fields =
                [&](const auto& self, const RecordDecl* rd, const CXXRecordDecl* outer_base_rec,
                    const llvm::SmallVectorImpl<const CXXRecordDecl*>& cur_base_path,
                    const PointerKey& prefix, unsigned depth, unsigned base_depth,
                    bool in_base, bool in_array, bool all_unit_array,
                    bool arr_omitted) -> void {
                if (!rd || !rd->isCompleteDefinition() || rd->isUnion() || depth >= 4 ||
                    base_depth >= 8) {
                    return;
                }
                const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd);
                const bool cur_arr_omitted =
                    (depth > 0 || in_base) && arr_omitted &&
                    !(cxx_rd && cxx_rd->hasDefinition() &&
                      cxx_rd->hasUserProvidedDefaultConstructor());
                if (cxx_rd) {
                    for (const CXXBaseSpecifier& base : cxx_rd->bases()) {
                        if (const auto* brd = base.getType()->getAsCXXRecordDecl()) {
                            llvm::SmallVector<const CXXRecordDecl*, 4> next_path(
                                cur_base_path.begin(), cur_base_path.end());
                            next_path.push_back(brd->getCanonicalDecl());
                            const bool base_arr_omitted =
                                (depth == 0 && !in_base)
                                    ? (!ctor->isDelegatingConstructor() &&
                                       written_base_inits.count(brd->getCanonicalDecl()) == 0)
                                    : cur_arr_omitted;
                            self(self, brd, outer_base_rec, next_path, prefix, depth,
                                 base_depth + 1, /*in_base=*/true, in_array, all_unit_array,
                                 base_arr_omitted);
                        }
                    }
                }
                for (const FieldDecl* fd : rd->fields()) {
                    if (!fd) continue;
                    const QualType fty = fd->getType();
                    if (fty->isReferenceType()) continue;
                    PointerKey fk = prefix;
                    const unsigned field_idx = static_cast<unsigned>(fk.fields.size());
                    fk.fields.push_back(fd);
                    if (!cur_base_path.empty() && outer_base_rec &&
                        has_ambiguous_base(outer_base_rec, cur_base_path.back())) {
                        for (const CXXRecordDecl* brd : cur_base_path) {
                            fk.base_steps.push_back({field_idx, brd});
                        }
                    }
                    const QualType elem_ty = unwrap_nonzero_array_type(fty);
                    const bool is_array_field = !elem_ty.isNull() && elem_ty != fty;
                    if (elem_ty.isNull()) continue;
                    const bool next_in_array = in_array || is_array_field;
                    const bool next_unit =
                        is_array_field
                            ? (in_array ? (all_unit_array && is_unit_array_type(fty))
                                        : is_unit_array_type(fty))
                            : all_unit_array;
                    const bool field_omitted =
                        (depth == 0 && !in_base && !ctor->isDelegatingConstructor() &&
                         init_fields.count(fd) == 0);
                    const bool explicit_field_omitted =
                        (depth == 0 && !in_base)
                            ? (!ctor->isDelegatingConstructor() &&
                               explicit_init_fields.count(fd) == 0)
                            : (cur_arr_omitted && !fd->hasInClassInitializer());
                    if (is_trackable_ptr_type(elem_ty) && is_decl_annotated_nonnull(fd, fty)) {
                        if (next_in_array) {
                            if (explicit_field_omitted && !fd->hasInClassInitializer()) {
                                entry_state.dirty_nonnull_contracts.insert(
                                    {fk, /*is_array_elem=*/true, next_unit});
                            }
                        } else {
                            if (checked_set.insert(fk).second) {
                                checked_nonnull_ctor_fields.push_back(fk);
                            }
                            if (field_omitted) {
                                omitted_nonnull_ctor_fields.insert(fd);
                                entry_state.may_be_null.insert(fk);
                                entry_state.proven_nonnull.erase(fk);
                            }
                        }
                    } else if (const auto* sub_rd = elem_ty->getAsRecordDecl()) {
                        llvm::SmallVector<const CXXRecordDecl*, 4> empty_path;
                        self(self, sub_rd, dyn_cast<CXXRecordDecl>(sub_rd), empty_path, fk,
                             depth + 1, /*base_depth=*/0, /*in_base=*/in_base, next_in_array,
                             next_unit, explicit_field_omitted);
                    }
                }
            };
            PointerKey this_prefix;
            this_prefix.root = nullptr;
            llvm::SmallVector<const CXXRecordDecl*, 4> empty_base_path;
            collect_ctor_nonnull_fields(collect_ctor_nonnull_fields, ctor->getParent(),
                                        ctor->getParent(), empty_base_path, this_prefix,
                                        /*depth=*/0, /*base_depth=*/0, /*in_base=*/false,
                                        /*in_array=*/false, /*all_unit_array=*/false,
                                        /*arr_omitted=*/false);
        }

        run_cfg_on_stmt(fn, fn->getBody(), entry_state, /*is_fn_body=*/true,
                        /*emit_diags=*/true, nullptr, nullptr, nullptr,
                        &omitted_nonnull_ctor_fields, &checked_nonnull_ctor_fields,
                        checked_ctor);
    }

public:
    static constexpr llvm::StringLiteral gate_name = "null";
    UafWarnings warnings;

    NullSafetyVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    bool TraverseConceptDecl(ConceptDecl*) { return true; }
    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
    bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
    bool TraverseRequiresExpr(RequiresExpr*) { return true; }
    bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
    bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
    bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
    bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }

    bool TraverseCXXTypeidExpr(CXXTypeidExpr* expr) {
        if (!expr || expr->isTypeOperand() || !expr->isPotentiallyEvaluated()) return true;
        return TraverseStmt(expr->getExprOperand());
    }

    bool TraverseCallExpr(CallExpr* call) {
        if (!call) return true;
        if (call->isUnevaluatedBuiltinCall(context)) return true;
        return RecursiveASTVisitor<NullSafetyVisitor>::TraverseCallExpr(call);
    }

    bool TraverseIfStmt(IfStmt* stmt) {
        if (!stmt) return true;
        if (stmt->isConsteval()) {
            Stmt* runtime_branch =
                stmt->isNonNegatedConsteval() ? stmt->getElse() : stmt->getThen();
            return !runtime_branch || TraverseStmt(runtime_branch);
        }
        if (stmt->isConstexpr()) {
            if (auto selected = stmt->getNondiscardedCase(context)) {
                if (stmt->getInit() && !TraverseStmt(stmt->getInit())) return false;
                if (stmt->getConditionVariableDeclStmt() &&
                    !TraverseStmt(stmt->getConditionVariableDeclStmt()))
                    return false;
                return !*selected || TraverseStmt(*selected);
            }
        }
        return RecursiveASTVisitor<NullSafetyVisitor>::TraverseIfStmt(stmt);
    }

    bool VisitFieldDecl(FieldDecl* fd) {
        if (!fd || !fd->hasInClassInitializer() ||
            fd->getDeclContext()->isDependentContext() || fd->getType()->isDependentType())
            return true;
        Expr* init = fd->getInClassInitializer();
        if (!init || init->isValueDependent() || init->isTypeDependent()) return true;
        if (!in_scope(fd->getLocation())) return true;
        if (!is_trackable_ptr_type(fd->getType()) ||
            !is_decl_annotated_nonnull(fd, fd->getType()))
            return true;
        if (expr_uses_enclosing_this(init, dyn_cast<RecordDecl>(fd->getDeclContext()))) {
            return true;
        }
        FlowState empty_state;
        FlowState init_exit_state;
        bool has_normal_exit = false;
        bool cfg_built = false;
        run_cfg_on_stmt(/*fn=*/nullptr, init, empty_state, /*is_fn_body=*/false,
                        /*emit_diags=*/true, &init_exit_state, &has_normal_exit, &cfg_built,
                        nullptr, nullptr, nullptr);
        if (!cfg_built) {
            llvm::DenseSet<const Stmt*> empty_cfg;
            PreMoveStatusMap pre_move;
            StmtFlow flow(*this, nullptr, empty_state, /*diagnose=*/true, empty_cfg, init,
                          pre_move);
            flow.TraverseStmt(init);
            init_exit_state = empty_state;
            has_normal_exit = true;
        }
        if (has_normal_exit) {
            check_nonnull_expr(init, init->getSourceRange(), init_exit_state,
                               "initialization of SAFECPP_NONNULL field '" + fd->getNameAsString() +
                                   "'");
        }
        return true;
    }

    static bool is_zero_init_ctor_expr(const Expr* expr) {
        const Expr* e = strip_trivial_wrappers(expr);
        while (e) {
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
                if (ctor->requiresZeroInitialization() && ctor->getNumArgs() == 0) return true;
                if (ctor->isElidable() && ctor->getNumArgs() == 1) {
                    e = strip_trivial_wrappers(ctor->getArg(0));
                    continue;
                }
            }
            break;
        }
        return false;
    }

    // Unwraps array dimensions, returning QualType{} for zero-length ConstantArrayTypes (no
    // elements are zero-initialized).
    QualType unwrap_nonzero_array_type(QualType qt) const {
        while (const ArrayType* at = context.getAsArrayType(qt)) {
            if (const auto* cat = dyn_cast<ConstantArrayType>(at);
                cat && cat->getSize().isZero()) {
                return QualType{};
            }
            qt = at->getElementType();
        }
        return qt;
    }

    void check_implicit_zero_init_record_fields(SourceLocation loc,
                                                const std::string& owner_label,
                                                const RecordDecl* rd,
                                                unsigned depth) {
        if (!rd || !rd->isCompleteDefinition() || depth >= 4) return;
        if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
            if (!cxx_rd->hasDefinition() || cxx_rd->hasUserProvidedDefaultConstructor()) return;
            if (!rd->isUnion()) {
                for (const CXXBaseSpecifier& base : cxx_rd->bases()) {
                    if (const auto* base_rd = base.getType()->getAsRecordDecl()) {
                        check_implicit_zero_init_record_fields(loc, owner_label, base_rd,
                                                               depth + 1);
                    }
                }
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            if (!fd || fd->hasInClassInitializer()) continue;
            const QualType fty = fd->getType();
            const QualType elem_ty = unwrap_nonzero_array_type(fty);
            if (!elem_ty.isNull()) {
                if (is_trackable_ptr_type(elem_ty) && is_decl_annotated_nonnull(fd, fty)) {
                    report(SourceRange(loc, loc),
                           "definite null pointer implicit zero-initialization of SAFECPP_NONNULL "
                           "field '" +
                               fd->getNameAsString() + "' in " + owner_label);
                } else if (const auto* sub_rd = elem_ty->getAsRecordDecl()) {
                    check_implicit_zero_init_record_fields(loc, owner_label, sub_rd, depth + 1);
                }
            }
            if (rd->isUnion()) break;
        }
    }

    void check_implicit_zero_init_record(const VarDecl* v) {
        if (!v || !v->hasGlobalStorage() ||
            v->isThisDeclarationADefinition() == VarDecl::DeclarationOnly)
            return;
        const QualType elem_ty = unwrap_nonzero_array_type(v->getType());
        if (elem_ty.isNull() || !elem_ty->isRecordType()) return;
        if (v->hasInit()) {
            const Expr* init = v->getInit()->IgnoreParenImpCasts();
            const auto* ctor = dyn_cast_or_null<CXXConstructExpr>(init);
            if (!ctor || ctor->getNumArgs() != 0) return;
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (!cd || !cd->isDefaulted() || cd->isUserProvided()) return;
        }
        check_implicit_zero_init_record_fields(v->getLocation(),
                                               "variable '" + v->getNameAsString() + "'",
                                               elem_ty->getAsRecordDecl(), 0);
    }

    bool VisitVarDecl(VarDecl* v) {
        if (!v || v->isLocalVarDeclOrParm() || v->getDeclContext()->isDependentContext() ||
            v->getType()->isDependentType())
            return true;
        if (!in_scope(v->getLocation())) return true;
        const QualType elem_ty = unwrap_nonzero_array_type(v->getType());
        if (!v->hasInit()) {
            if (v->hasGlobalStorage() &&
                v->isThisDeclarationADefinition() != VarDecl::DeclarationOnly &&
                !elem_ty.isNull()) {
                if (is_trackable_ptr_type(elem_ty) &&
                    is_decl_annotated_nonnull(v, v->getType())) {
                    report(SourceRange(v->getLocation(), v->getLocation()),
                           "definite null pointer implicit zero-initialization of SAFECPP_NONNULL "
                           "variable '" +
                               v->getNameAsString() + "'");
                } else if (elem_ty->isRecordType()) {
                    check_implicit_zero_init_record(v);
                }
            }
            return true;
        }
        if (v->getInit()->isValueDependent() || v->getInit()->isTypeDependent()) return true;
        if (v->hasGlobalStorage() &&
            v->isThisDeclarationADefinition() != VarDecl::DeclarationOnly &&
            !elem_ty.isNull() && elem_ty->isRecordType() && !is_zero_init_ctor_expr(v->getInit())) {
            check_implicit_zero_init_record(v);
        }
        FlowState empty_state;
        FlowState init_exit_state;
        bool has_normal_exit = false;
        bool cfg_built = false;
        std::set<NonNullContractKey> init_exc_dirty;
        run_cfg_on_stmt(/*fn=*/nullptr, v->getInit(), empty_state, /*is_fn_body=*/false,
                        /*emit_diags=*/true, &init_exit_state, &has_normal_exit, &cfg_built,
                        nullptr, nullptr, nullptr, &init_exc_dirty);
        if (!cfg_built) {
            llvm::DenseSet<const Stmt*> empty_cfg;
            PreMoveStatusMap pre_move;
            StmtFlow flow(*this, nullptr, empty_state, /*diagnose=*/true, empty_cfg, v->getInit(),
                          pre_move);
            flow.TraverseStmt(v->getInit());
            init_exit_state = empty_state;
            has_normal_exit = true;
        }
        if (has_normal_exit) {
            if (is_decl_annotated_nonnull(v, v->getType())) {
                check_nonnull_expr(v->getInit(), v->getInit()->getSourceRange(), init_exit_state,
                                   "initialization of SAFECPP_NONNULL variable '" +
                                       v->getNameAsString() + "'");
            }
            if (v->hasGlobalStorage() && v->getType()->isPointerType()) {
                check_nonnull_addr_leak(v->getInit(), v->getType(), v->getInit()->getSourceRange(),
                                        init_exit_state);
            }
            init_exc_dirty.insert(init_exit_state.dirty_nonnull_contracts.begin(),
                                  init_exit_state.dirty_nonnull_contracts.end());
        }
        for (const NonNullContractKey& dk : init_exc_dirty) {
            std::string kind;
            const std::string label = describe_nonnull_contract(dk, kind);
            report(SourceRange(v->getLocation(), v->getLocation()),
                   "initializer for '" + v->getNameAsString() +
                       "' exits without upholding non-null contract for SAFECPP_NONNULL " + kind +
                       " '" + label + "'");
        }
        return true;
    }

    bool VisitFunctionDecl(FunctionDecl* fn) {
        if (fn->isThisDeclarationADefinition()) analyze_function(fn);
        return true;
    }
};
