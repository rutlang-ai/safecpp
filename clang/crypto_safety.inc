// Crypto timing side-channel and DSE-safe secret erasure gate (CWE-208 / CWE-14 / CWE-226):
// - Intraprocedural path-sensitive CFG dataflow over `SAFECPP_SENSITIVE` declarations,
//   `safecpp::sensitive_value<Tag>`, `safecpp::secret_buffer<N>`, and values/aliases
//   derived from them (assignments, pointers, references, array subscripts, member access,
//   arithmetic/bitwise expressions, byte copies, `try_forward` out-params, and lambdas).
// - Rule A (CWE-208): Reject non-constant-time comparison functions (`memcmp`, `bcmp`,
//   `strcmp`, `strncmp`, `strcasecmp`, `strncasecmp`, `std::equal`,
//   `std::lexicographical_compare`, etc.) and direct comparisons (`==`, `!=`, `<`, `<=`,
//   `>`, `>=`, `<=>`) on sensitive data, except pointer-vs-null checks, results of
//   `constant_time_equal` / `constant_time_is_zero` / `SAFECPP_CONSTANT_TIME` bool calls,
//   and scalar comparisons inside `SAFECPP_CONSTANT_TIME` functions.
// - Rule B (CWE-14 / CWE-226): Reject DSE-vulnerable erasure calls (`memset`, `bzero`,
//   `std::fill`, `std::fill_n`) and non-volatile zeroing loops (`buf[i] = 0`, `*p = 0`)
//   on sensitive buffers; allow `volatile` writes and `SAFECPP_SECURE_ZERO` /
//   `explicit_zero` / `explicit_bzero` / `OPENSSL_cleanse` / `sodium_memzero` /
//   `memset_explicit` helpers.
// - Rule C (CWE-208): Reject secret-dependent branch conditions (`if`, `while`, `for`,
//   `do`, `switch`, `?:`, short-circuit `&&`/`||`) excluding pointer null checks and
//   `.size()`/`.empty()` metadata, and reject secret-dependent array subscripts /
//   pointer-offset dereferences (`table[secret_byte]`, `*(table + secret_byte)`).
// - Rule D (CWE-14 / CWE-226): Warn when a local raw buffer/struct annotated
//   `SAFECPP_SENSITIVE` (excluding non-owning `sensitive_value` and RAII types with
//   wiping destructors such as `secret_buffer`) is written and reaches any normal
//   function exit path without full secure erasure.
class CryptoSafetyVisitor : public RecursiveASTVisitor<CryptoSafetyVisitor> {
    ASTContext& context;
    std::string checkout;

    using FieldPath = std::pair<const VarDecl*, std::vector<const FieldDecl*>>;

    struct WriteTarget {
        FieldPath field;
        const VarDecl* var = nullptr;
        bool is_field = false;
        bool is_weak = false;
        bool via_indirection = false;

        bool operator<(const WriteTarget& other) const {
            if (is_field != other.is_field) return is_field < other.is_field;
            if (is_weak != other.is_weak) return is_weak < other.is_weak;
            if (via_indirection != other.via_indirection)
                return via_indirection < other.via_indirection;
            if (var != other.var) return var < other.var;
            return field < other.field;
        }
    };

    struct CryptoState {
        std::set<const VarDecl*> vars;
        std::set<FieldPath> fields;
        std::map<FieldPath, std::set<WriteTarget>> ptr_targets;
        std::set<FieldPath> ptr_unknown;
        std::map<FieldPath, std::set<WriteTarget>> ref_field_targets;
        std::set<FieldPath> ref_field_unknown;
        std::map<const VarDecl*, std::set<WriteTarget>> ref_targets;
        std::set<const VarDecl*> ref_unknown;
        // Pointer variables and member fields that may carry a secret-dependent offset
        // (e.g. `sbox + secret`, `holder.p = sbox + secret`).
        std::set<const VarDecl*> tainted_offset_vars;
        std::set<FieldPath> tainted_offset_fields;
        // Rule D: local raw sensitive buffers/structs that may be written and not securely wiped.
        std::set<const VarDecl*> dirty_locals;
        // Mutable pointer/ref targets captured by local objects with non-trivial, non-wiping dtors.
        std::map<const VarDecl*, std::set<WriteTarget>> dtor_captured_targets;

        bool merge_taint_from(const CryptoState& other) {
            bool changed = false;
            const size_t vars_before = vars.size();
            vars.insert(other.vars.begin(), other.vars.end());
            if (vars.size() != vars_before) changed = true;

            const size_t fields_before = fields.size();
            fields.insert(other.fields.begin(), other.fields.end());
            if (fields.size() != fields_before) changed = true;

            const size_t u_before = ptr_unknown.size();
            for (const auto& [key, targets] : ptr_targets) {
                if (targets.empty()) continue;
                auto oit = other.ptr_targets.find(key);
                if (oit == other.ptr_targets.end() || oit->second.empty())
                    ptr_unknown.insert(key);
            }
            for (const auto& [key, targets] : other.ptr_targets) {
                if (targets.empty()) continue;
                auto dit = ptr_targets.find(key);
                if (dit == ptr_targets.end() || dit->second.empty())
                    ptr_unknown.insert(key);
                auto& dst = ptr_targets[key];
                const size_t before = dst.size();
                dst.insert(targets.begin(), targets.end());
                if (dst.size() != before) changed = true;
            }
            ptr_unknown.insert(other.ptr_unknown.begin(), other.ptr_unknown.end());
            if (ptr_unknown.size() != u_before) changed = true;

            const size_t rfu_before = ref_field_unknown.size();
            for (const auto& [key, targets] : ref_field_targets) {
                if (targets.empty()) continue;
                auto oit = other.ref_field_targets.find(key);
                if (oit == other.ref_field_targets.end() || oit->second.empty())
                    ref_field_unknown.insert(key);
            }
            for (const auto& [key, targets] : other.ref_field_targets) {
                if (targets.empty()) continue;
                auto dit = ref_field_targets.find(key);
                if (dit == ref_field_targets.end() || dit->second.empty())
                    ref_field_unknown.insert(key);
                auto& dst = ref_field_targets[key];
                const size_t before = dst.size();
                dst.insert(targets.begin(), targets.end());
                if (dst.size() != before) changed = true;
            }
            ref_field_unknown.insert(other.ref_field_unknown.begin(),
                                     other.ref_field_unknown.end());
            if (ref_field_unknown.size() != rfu_before) changed = true;

            for (const auto& [key, targets] : other.ref_targets) {
                if (targets.empty()) continue;
                auto& dst = ref_targets[key];
                const size_t before = dst.size();
                dst.insert(targets.begin(), targets.end());
                if (dst.size() != before) changed = true;
            }
            const size_t ru_before = ref_unknown.size();
            ref_unknown.insert(other.ref_unknown.begin(), other.ref_unknown.end());
            if (ref_unknown.size() != ru_before) changed = true;

            const size_t to_before = tainted_offset_vars.size();
            tainted_offset_vars.insert(other.tainted_offset_vars.begin(),
                                       other.tainted_offset_vars.end());
            if (tainted_offset_vars.size() != to_before) changed = true;

            const size_t tof_before = tainted_offset_fields.size();
            tainted_offset_fields.insert(other.tainted_offset_fields.begin(),
                                         other.tainted_offset_fields.end());
            if (tainted_offset_fields.size() != tof_before) changed = true;

            for (const auto& [var, targets] : other.dtor_captured_targets) {
                if (targets.empty()) continue;
                auto& dst = dtor_captured_targets[var];
                const size_t before = dst.size();
                dst.insert(targets.begin(), targets.end());
                if (dst.size() != before) changed = true;
            }
            return changed;
        }

        bool merge_dirty_from(const CryptoState& other) {
            const size_t before = dirty_locals.size();
            dirty_locals.insert(other.dirty_locals.begin(), other.dirty_locals.end());
            return dirty_locals.size() != before;
        }

        bool merge_all_from(const CryptoState& other) {
            const bool a = merge_taint_from(other);
            const bool b = merge_dirty_from(other);
            return a || b;
        }

        static bool is_prefix(const std::vector<const FieldDecl*>& prefix,
                              const std::vector<const FieldDecl*>& full) {
            if (prefix.size() > full.size()) return false;
            for (size_t i = 0; i < prefix.size(); ++i)
                if (prefix[i] != full[i]) return false;
            return true;
        }

        bool has_any_field_for(const VarDecl* var) const {
            if (!var) return false;
            auto it = fields.lower_bound({var, {}});
            return it != fields.end() && it->first == var;
        }

        void erase_all_fields_for(const VarDecl* var) {
            if (!var) return;
            auto begin = fields.lower_bound({var, {}});
            auto end = begin;
            while (end != fields.end() && end->first == var) ++end;
            fields.erase(begin, end);
        }

        void erase_all_tainted_offset_fields_for(const VarDecl* var) {
            if (!var) return;
            auto it = tainted_offset_fields.lower_bound({var, {}});
            while (it != tainted_offset_fields.end() && it->first == var)
                it = tainted_offset_fields.erase(it);
        }

        void erase_tainted_offset_fields_subtree(const FieldPath& path) {
            auto it = tainted_offset_fields.lower_bound({path.first, {}});
            while (it != tainted_offset_fields.end() && it->first == path.first) {
                if (is_prefix(path.second, it->second))
                    it = tainted_offset_fields.erase(it);
                else
                    ++it;
            }
        }

        void erase_all_ptr_targets_for(const VarDecl* var) {
            if (!var) return;
            auto it = ptr_targets.lower_bound({var, {}});
            while (it != ptr_targets.end() && it->first.first == var)
                it = ptr_targets.erase(it);
            auto uit = ptr_unknown.lower_bound({var, {}});
            while (uit != ptr_unknown.end() && uit->first == var)
                uit = ptr_unknown.erase(uit);
            auto rit = ref_field_targets.lower_bound({var, {}});
            while (rit != ref_field_targets.end() && rit->first.first == var)
                rit = ref_field_targets.erase(rit);
            auto ruit = ref_field_unknown.lower_bound({var, {}});
            while (ruit != ref_field_unknown.end() && ruit->first == var)
                ruit = ref_field_unknown.erase(ruit);
        }

        void erase_field_subtree(const FieldPath& path) {
            auto it = fields.lower_bound({path.first, {}});
            while (it != fields.end() && it->first == path.first) {
                if (is_prefix(path.second, it->second))
                    it = fields.erase(it);
                else
                    ++it;
            }
        }

        void erase_ptr_targets_subtree(const FieldPath& path) {
            auto it = ptr_targets.lower_bound({path.first, {}});
            while (it != ptr_targets.end() && it->first.first == path.first) {
                if (is_prefix(path.second, it->first.second))
                    it = ptr_targets.erase(it);
                else
                    ++it;
            }
            auto uit = ptr_unknown.lower_bound({path.first, {}});
            while (uit != ptr_unknown.end() && uit->first == path.first) {
                if (is_prefix(path.second, uit->second))
                    uit = ptr_unknown.erase(uit);
                else
                    ++uit;
            }
            auto rit = ref_field_targets.lower_bound({path.first, {}});
            while (rit != ref_field_targets.end() && rit->first.first == path.first) {
                if (is_prefix(path.second, rit->first.second))
                    rit = ref_field_targets.erase(rit);
                else
                    ++rit;
            }
            auto ruit = ref_field_unknown.lower_bound({path.first, {}});
            while (ruit != ref_field_unknown.end() && ruit->first == path.first) {
                if (is_prefix(path.second, ruit->second))
                    ruit = ref_field_unknown.erase(ruit);
                else
                    ++ruit;
            }
        }

        void set_ptr_targets(const FieldPath& key, const std::set<WriteTarget>& targets,
                             bool all_resolved) {
            if (targets.empty())
                ptr_targets.erase(key);
            else
                ptr_targets[key] = targets;
            if (all_resolved)
                ptr_unknown.erase(key);
            else
                ptr_unknown.insert(key);
        }

        void set_ref_field_targets(const FieldPath& key, const std::set<WriteTarget>& targets,
                                   bool all_resolved) {
            if (targets.empty())
                ref_field_targets.erase(key);
            else
                ref_field_targets[key] = targets;
            if (all_resolved)
                ref_field_unknown.erase(key);
            else
                ref_field_unknown.insert(key);
        }

        void erase_ref_targets(const VarDecl* var) {
            if (!var) return;
            ref_targets.erase(var);
            ref_unknown.erase(var);
        }

        void set_ref_targets(const VarDecl* var, const std::set<WriteTarget>& targets,
                             bool all_resolved) {
            if (!var) return;
            if (targets.empty())
                ref_targets.erase(var);
            else
                ref_targets[var] = targets;
            if (all_resolved)
                ref_unknown.erase(var);
            else
                ref_unknown.insert(var);
        }

        bool copy_var_taint_from(const CryptoState& source, const VarDecl* from_var,
                                 const VarDecl* to_var) {
            if (!from_var || !to_var) return false;
            bool changed = false;
            if (source.vars.count(from_var) && vars.insert(to_var).second) changed = true;
            for (auto it = source.fields.lower_bound({from_var, {}});
                 it != source.fields.end() && it->first == from_var; ++it) {
                if (fields.emplace(to_var, it->second).second) changed = true;
            }
            for (auto it = source.ptr_targets.lower_bound({from_var, {}});
                 it != source.ptr_targets.end() && it->first.first == from_var; ++it) {
                auto& dst = ptr_targets[{to_var, it->first.second}];
                const size_t before = dst.size();
                dst.insert(it->second.begin(), it->second.end());
                if (dst.size() != before) changed = true;
            }
            for (auto it = source.ptr_unknown.lower_bound({from_var, {}});
                 it != source.ptr_unknown.end() && it->first == from_var; ++it) {
                if (ptr_unknown.emplace(to_var, it->second).second) changed = true;
            }
            for (auto it = source.ref_field_targets.lower_bound({from_var, {}});
                 it != source.ref_field_targets.end() && it->first.first == from_var; ++it) {
                auto& dst = ref_field_targets[{to_var, it->first.second}];
                const size_t before = dst.size();
                dst.insert(it->second.begin(), it->second.end());
                if (dst.size() != before) changed = true;
            }
            for (auto it = source.ref_field_unknown.lower_bound({from_var, {}});
                 it != source.ref_field_unknown.end() && it->first == from_var; ++it) {
                if (ref_field_unknown.emplace(to_var, it->second).second) changed = true;
            }
            if (auto it = source.ref_targets.find(from_var);
                it != source.ref_targets.end() && !it->second.empty()) {
                auto& dst = ref_targets[to_var];
                const size_t before = dst.size();
                dst.insert(it->second.begin(), it->second.end());
                if (dst.size() != before) changed = true;
            }
            if (source.ref_unknown.count(from_var) && ref_unknown.insert(to_var).second)
                changed = true;
            if (source.tainted_offset_vars.count(from_var) &&
                tainted_offset_vars.insert(to_var).second)
                changed = true;
            for (auto it = source.tainted_offset_fields.lower_bound({from_var, {}});
                 it != source.tainted_offset_fields.end() && it->first == from_var; ++it) {
                if (tainted_offset_fields.emplace(to_var, it->second).second) changed = true;
            }
            return changed;
        }
    };

    std::set<std::pair<unsigned, std::string>> reported;
    std::map<const FunctionDecl*, CryptoState> analyzed_entry_state;
    std::map<const CXXRecordDecl*, CryptoState> lambda_captured_state;
    std::map<const CXXRecordDecl*, std::set<const VarDecl*>> lambda_dirty_caps;
    std::map<const CXXRecordDecl*, std::set<FieldPath>> lambda_mutated_ptr_caps;
    std::map<const CXXRecordDecl*, std::map<FieldPath, std::set<WriteTarget>>>
        lambda_assigned_ptr_targets;
    std::map<const CXXRecordDecl*, std::set<FieldPath>> lambda_tainted_caps;
    std::map<const CXXRecordDecl*, std::set<FieldPath>> lambda_tainted_offset_caps;
    std::map<const FunctionDecl*, std::set<const VarDecl*>> lambda_wiped_caps;
    std::map<const CXXRecordDecl*, const LambdaExpr*> lambda_expr_by_closure;
    struct LambdaReturnTargets {
        std::set<WriteTarget> ptr_targets;
        std::set<WriteTarget> mut_ptr_targets;
        std::set<WriteTarget> ref_targets;
        std::set<WriteTarget> mut_ref_targets;
        std::set<WriteTarget> read_targets;
    };
    std::map<const CXXRecordDecl*, LambdaReturnTargets> lambda_return_targets;
    std::set<const CXXRecordDecl*> lambda_returns_sensitive;
    std::set<const CXXRecordDecl*> lambda_returns_tainted_offset;

    // Per-function state during CFG analysis.
    const FunctionDecl* current_fn = nullptr;
    // CFG can expose statements nested in unevaluated builtin arguments as if
    // they were executable. Cache those nodes once per function so transfers do
    // not need repeated AST-parent walks.
    std::set<const Stmt*> unevaluated_builtin_nodes;
    bool current_fn_is_ct = false;
    bool current_fn_is_secure_zero = false;
    llvm::SmallPtrSet<const Stmt*, 16> loop_zero_assigns;

    bool is_unevaluated_builtin_node(const Stmt* stmt) const {
        if (unevaluated_builtin_nodes.count(stmt)) return true;
        const auto* call = dyn_cast_or_null<CallExpr>(stmt);
        return call && call->isUnevaluatedBuiltinCall(context);
    }
    llvm::SmallPtrSet<const Stmt*, 8> range_for_conds;
    std::set<const VarDecl*> enclosing_dirty_writes;
    std::set<FieldPath> enclosing_ptr_mutations;
    std::map<FieldPath, std::set<WriteTarget>> enclosing_assigned_ptr_targets;
    std::set<FieldPath> enclosing_tainted_writes;
    std::set<FieldPath> enclosing_tainted_offset_writes;

    static bool decl_has_direct_annot(const Decl* decl, llvm::StringRef tag) {
        if (!decl) return false;
        for (const auto* attr : decl->specific_attrs<AnnotateAttr>())
            if (attr->getAnnotation() == tag) return true;
        return false;
    }

    static bool has_annot(const Decl* decl, llvm::StringRef tag) {
        if (!decl) return false;
        if (decl_has_direct_annot(decl, tag)) return true;
        if (const auto* fn = dyn_cast<FunctionDecl>(decl)) {
            for (const auto* redecl : fn->redecls()) {
                if (decl_has_direct_annot(redecl, tag)) return true;
            }
            if (const auto* tmpl = fn->getPrimaryTemplate()) {
                if (const auto* td = tmpl->getTemplatedDecl()) {
                    for (const auto* redecl : td->redecls())
                        if (decl_has_direct_annot(redecl, tag)) return true;
                }
            }
        } else if (const auto* param = dyn_cast<ParmVarDecl>(decl)) {
            if (const auto* fn = dyn_cast_or_null<FunctionDecl>(param->getDeclContext())) {
                const unsigned idx = param->getFunctionScopeIndex();
                for (const auto* redecl : fn->redecls()) {
                    if (idx < redecl->getNumParams() &&
                        decl_has_direct_annot(redecl->getParamDecl(idx), tag))
                        return true;
                }
            }
        } else if (const auto* var = dyn_cast<VarDecl>(decl)) {
            for (const auto* redecl : var->redecls()) {
                if (decl_has_direct_annot(redecl, tag)) return true;
            }
        }
        return false;
    }

    static bool record_has_annot(const CXXRecordDecl* rec, llvm::StringRef tag) {
        if (!rec) return false;
        const auto* def = rec->getDefinition();
        const auto* target = def ? def : rec;
        if (decl_has_direct_annot(target, tag)) return true;
        if (const auto* spec = dyn_cast<ClassTemplateSpecializationDecl>(target)) {
            if (const auto* tmpl = spec->getSpecializedTemplate())
                if (decl_has_direct_annot(tmpl->getTemplatedDecl(), tag)) return true;
        }
        return false;
    }

    static bool is_in_namespace(const Decl* decl, llvm::StringRef ns_name,
                                bool allow_inline_or_ranges = false) {
        if (!decl) return false;
        const DeclContext* dc = decl->getDeclContext()->getRedeclContext();
        while (dc) {
            if (const auto* ns = dyn_cast<NamespaceDecl>(dc)) {
                if (ns->getName() == ns_name) return true;
                if (allow_inline_or_ranges && (ns->isInlineNamespace() || ns->getName() == "ranges")) {
                    dc = ns->getParent()->getRedeclContext();
                    continue;
                }
                return false;
            }
            break;
        }
        return false;
    }

    static bool is_in_std_or_ranges(const FunctionDecl* callee) {
        if (!callee) return false;
        if (callee->isInStdNamespace()) return true;
        return is_in_namespace(callee, "std", /*allow_inline_or_ranges=*/true);
    }

    static bool is_safecpp_record(const CXXRecordDecl* rec, llvm::StringRef name) {
        if (!rec || !rec->getIdentifier() || rec->getName() != name) return false;
        return is_in_namespace(rec, "safecpp");
    }

    static bool is_non_owning_sensitive_wrapper(QualType type) {
        type = type.getNonReferenceType().getCanonicalType();
        if (const auto* rec = type->getAsCXXRecordDecl())
            return is_safecpp_record(rec, "sensitive_value");
        return false;
    }

    static bool is_sensitive_metadata_field(const FieldDecl* field) {
        if (!field || !field->getIdentifier() || field->getName() != "len_") return false;
        const auto* rec = dyn_cast_or_null<CXXRecordDecl>(field->getParent());
        return is_safecpp_record(rec, "sensitive_value") || is_safecpp_record(rec, "secret_buffer");
    }

    bool is_sensitive_type(QualType type) const {
        if (type.isNull()) return false;
        type = type.getNonReferenceType().getCanonicalType();
        while (type->isPointerType() || type->isArrayType()) {
            if (type->isPointerType())
                type = type->getPointeeType().getCanonicalType();
            else
                type = context.getBaseElementType(type).getCanonicalType();
        }
        return record_has_annot(type->getAsCXXRecordDecl(), "safecpp.sensitive");
    }

    bool is_intrinsically_sensitive_decl(const ValueDecl* decl) const {
        if (!decl) return false;
        if (const auto* field = dyn_cast<FieldDecl>(decl);
            field && is_sensitive_metadata_field(field))
            return false;
        return has_annot(decl, "safecpp.sensitive") || is_sensitive_type(decl->getType());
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
        warnings.report(context, loc, ("[crypto] " + reason).c_str(), sm.getExpansionRange(range));
    }

    static bool is_secure_zero_name(const FunctionDecl* callee) {
        if (!callee || !callee->getIdentifier()) return false;
        const llvm::StringRef name = callee->getName();
        if (const auto* method = dyn_cast<CXXMethodDecl>(callee)) {
            return name == "wipe" && is_safecpp_record(method->getParent(), "secret_buffer");
        }
        if (name == "explicit_zero" || name == "secure_zero" || name == "secure_zero_object")
            return is_in_namespace(callee, "safecpp");
        const bool std_or_global = callee->getBuiltinID() != 0 || callee->isExternC() ||
                                   is_in_std_or_ranges(callee) ||
                                   callee->getEnclosingNamespaceContext()->isTranslationUnit();
        if (!std_or_global) return false;
        return name == "explicit_bzero" || name == "OPENSSL_cleanse" ||
               name == "sodium_memzero" || name == "memset_explicit" || name == "memset_s" ||
               name == "SecureZeroMemory" || name == "RtlSecureZeroMemory" ||
               name == "mbedtls_platform_zeroize" || name == "__builtin_memset_explicit";
    }

    static bool is_secure_zero_callee(const FunctionDecl* callee) {
        if (!callee) return false;
        return has_annot(callee, "safecpp.secure_zero") || is_secure_zero_name(callee);
    }

    static bool is_ct_verdict_callee(const FunctionDecl* callee) {
        if (!callee) return false;
        if (has_annot(callee, "safecpp.constant_time") && callee->getReturnType()->isBooleanType())
            return true;
        if (!callee->getIdentifier()) return false;
        const llvm::StringRef name = callee->getName();
        if (is_in_namespace(callee, "safecpp") &&
            (name == "constant_time_equal" || name == "constant_time_is_zero"))
            return true;
        if (!isa<CXXMethodDecl>(callee) &&
            (name == "CRYPTO_memcmp" || name == "sodium_memcmp" || name == "timingsafe_bcmp" ||
             name == "timingsafe_memcmp" || name == "mbedtls_ct_memcmp"))
            return true;
        return false;
    }

    static bool is_non_ct_compare_callee(const FunctionDecl* callee, llvm::StringRef* out_name) {
        if (!callee || !callee->getIdentifier()) return false;
        const llvm::StringRef name = callee->getName();
        if (const auto* method = dyn_cast<CXXMethodDecl>(callee)) {
            if (name == "compare" && is_in_namespace(method->getParent(), "std", true)) {
                if (out_name) *out_name = "std::compare";
                return true;
            }
            return false;
        }
        const bool std_or_global = callee->getBuiltinID() != 0 || callee->isExternC() ||
                                   is_in_std_or_ranges(callee) ||
                                   callee->getEnclosingNamespaceContext()->isTranslationUnit();
        if (!std_or_global) return false;
        if (name == "memcmp" || name == "__builtin_memcmp" || name == "__builtin___memcmp_chk" ||
            name == "wmemcmp" || name == "bcmp" || name == "__builtin_bcmp" || name == "strcmp" ||
            name == "__builtin_strcmp" || name == "strncmp" || name == "__builtin_strncmp" ||
            name == "strcasecmp" || name == "__builtin_strcasecmp" || name == "strncasecmp" ||
            name == "__builtin_strncasecmp" || name == "memicmp") {
            if (out_name) *out_name = name;
            return true;
        }
        if (is_in_std_or_ranges(callee) &&
            (name == "equal" || name == "lexicographical_compare" ||
             name == "lexicographical_compare_three_way")) {
            if (out_name) *out_name = name;
            return true;
        }
        return false;
    }

    static bool is_dse_erasure_callee(const FunctionDecl* callee, llvm::StringRef* out_name) {
        if (!callee || !callee->getIdentifier() || isa<CXXMethodDecl>(callee)) return false;
        const llvm::StringRef name = callee->getName();
        const bool std_or_global = callee->getBuiltinID() != 0 || callee->isExternC() ||
                                   is_in_std_or_ranges(callee) ||
                                   callee->getEnclosingNamespaceContext()->isTranslationUnit();
        if (!std_or_global) return false;
        if (name == "memset" || name == "__builtin_memset" || name == "__builtin___memset_chk" ||
            name == "bzero" || name == "__builtin_bzero") {
            if (out_name) *out_name = name;
            return true;
        }
        if (is_in_std_or_ranges(callee) && (name == "fill" || name == "fill_n")) {
            if (out_name) *out_name = name;
            return true;
        }
        return false;
    }

    static bool is_metadata_method_call(const CXXMemberCallExpr* mcall) {
        if (!mcall) return false;
        const auto* method = mcall->getMethodDecl();
        if (!method || !method->getIdentifier()) return false;
        const auto* parent = method->getParent();
        const llvm::StringRef name = method->getName();
        if (is_safecpp_record(parent, "sensitive_value"))
            return name == "size" || name == "empty" || name == "redact" || name == "try_forward";
        if (is_safecpp_record(parent, "secret_buffer"))
            return name == "size" || name == "empty" || name == "redact" || name == "try_assign";
        return false;
    }

    static bool is_secret_buffer_alias_check(const BinaryOperator* bin, const FunctionDecl* fn) {
        if (!bin || !fn || !fn->getIdentifier() || fn->getName() != "try_assign") return false;
        if (bin->getOpcode() != BO_EQ && bin->getOpcode() != BO_NE) return false;
        if (!bin->getLHS()->getType()->isPointerType() ||
            !bin->getRHS()->getType()->isPointerType())
            return false;
        const auto* method = dyn_cast<CXXMethodDecl>(fn);
        return method && is_safecpp_record(method->getParent(), "secret_buffer");
    }

    bool is_proven_const_at_least(const Expr* expr, int64_t required_bytes) const {
        if (!expr || required_bytes < 0 || expr->isTypeDependent() || expr->isValueDependent())
            return false;
        if (const auto c = expr->getIntegerConstantExpr(context)) {
            return !c->isNegative() && c->getLimitedValue() >= static_cast<uint64_t>(required_bytes);
        }
        return false;
    }

    bool free_fn_unconditionally_wipes_param(const FunctionDecl* fn_def, int64_t target_bytes,
                                             QualType target_type,
                                             llvm::SmallPtrSetImpl<const FunctionDecl*>& seen,
                                             unsigned depth) const {
        if (!fn_def || !fn_def->getBody() || fn_def->isVariadic() || target_bytes < 0 || depth > 3)
            return false;
        const unsigned nparams = fn_def->getNumParams();
        if (nparams != 1 && nparams != 2) return false;
        const ParmVarDecl* target_param = fn_def->getParamDecl(0);
        if (!target_param) return false;
        const QualType p0_ty = target_param->getType();
        if (p0_ty->isReferenceType()) {
            if (p0_ty.getNonReferenceType().isConstQualified()) return false;
        } else if (p0_ty->isPointerType() && !p0_ty->isFunctionPointerType()) {
            if (p0_ty.isVolatileQualified() || p0_ty->getPointeeType().isConstQualified())
                return false;
        } else {
            return false;
        }
        const ParmVarDecl* len_param = nullptr;
        if (nparams == 2) {
            len_param = fn_def->getParamDecl(1);
            if (!len_param || !len_param->getType()->isIntegralOrEnumerationType() ||
                len_param->getType()->isReferenceType() ||
                len_param->getType().isVolatileQualified())
                return false;
        } else {
            QualType elem_ty = p0_ty.getNonReferenceType();
            if (elem_ty->isPointerType()) elem_ty = elem_ty->getPointeeType();
            if (elem_ty.isNull() || elem_ty->isVoidType() || elem_ty->isIncompleteType() ||
                elem_ty->isDependentType())
                return false;
            if (context.getTypeSizeInChars(elem_ty).getQuantity() < target_bytes) return false;
            if (!target_type.isNull()) {
                const auto* trec = target_type.getNonReferenceType()->getAsCXXRecordDecl();
                const auto* prec = elem_ty.getNonReferenceType()->getAsCXXRecordDecl();
                if (trec && prec && trec->getCanonicalDecl() != prec->getCanonicalDecl())
                    return false;
            }
        }

        auto expr_may_reference_var = [&](const Expr* root, const VarDecl* target) -> bool {
            if (!root || !target) return false;
            struct RefFinder : RecursiveASTVisitor<RefFinder> {
                const VarDecl* target;
                bool found = false;
                explicit RefFinder(const VarDecl* t) : target(t) {}
                bool VisitDeclRefExpr(DeclRefExpr* ref) {
                    if (ref->getDecl() == target) {
                        found = true;
                        return false;
                    }
                    return true;
                }
            } finder(target);
            finder.TraverseStmt(const_cast<Expr*>(root));
            return finder.found;
        };

        auto is_len_param_immutable = [&](const Stmt* body, const VarDecl* target) -> bool {
            if (!body || !target) return false;
            struct LenImmutChecker : RecursiveASTVisitor<LenImmutChecker> {
                const VarDecl* target;
                const decltype(expr_may_reference_var)& may_ref;
                bool ok = true;
                LenImmutChecker(const VarDecl* t, const decltype(expr_may_reference_var)& mr)
                    : target(t), may_ref(mr) {}
                bool VisitAsmStmt(AsmStmt*) {
                    ok = false;
                    return false;
                }
                bool VisitLambdaExpr(LambdaExpr* lam) {
                    for (const auto& cap : lam->captures()) {
                        if (cap.capturesVariable() && cap.getCapturedVar() == target &&
                            cap.getCaptureKind() == LCK_ByRef) {
                            ok = false;
                            return false;
                        }
                    }
                    return true;
                }
                bool VisitBinaryOperator(BinaryOperator* bo) {
                    if (bo->isAssignmentOp() && may_ref(bo->getLHS(), target)) {
                        ok = false;
                        return false;
                    }
                    return true;
                }
                bool VisitUnaryOperator(UnaryOperator* uo) {
                    if ((uo->isIncrementDecrementOp() || uo->getOpcode() == UO_AddrOf) &&
                        may_ref(uo->getSubExpr(), target)) {
                        ok = false;
                        return false;
                    }
                    return true;
                }
                bool VisitCastExpr(CastExpr* ce) {
                    if (ce->getType()->isReferenceType() &&
                        !ce->getType().getNonReferenceType().isConstQualified() &&
                        may_ref(ce->getSubExpr(), target)) {
                        ok = false;
                        return false;
                    }
                    return true;
                }
                bool VisitVarDecl(VarDecl* vd) {
                    if (vd->hasInit() && vd->getType()->isReferenceType() &&
                        !vd->getType().getNonReferenceType().isConstQualified() &&
                        may_ref(vd->getInit(), target)) {
                        ok = false;
                        return false;
                    }
                    return true;
                }
                bool check_arg(const QualType pt, const Expr* arg) {
                    if (!arg || !may_ref(arg, target)) return true;
                    if (pt->isPointerType() ||
                        (pt->isReferenceType() && !pt.getNonReferenceType().isConstQualified())) {
                        ok = false;
                        return false;
                    }
                    return true;
                }
                bool VisitCallExpr(CallExpr* call) {
                    const FunctionDecl* callee = call->getDirectCallee();
                    const unsigned arg_offset =
                        isa<CXXOperatorCallExpr>(call) && isa_and_nonnull<CXXMethodDecl>(callee) &&
                                !cast<CXXMethodDecl>(callee)->isStatic()
                            ? 1
                            : 0;
                    for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                        const Expr* arg = call->getArg(i);
                        if (!arg || !may_ref(arg, target)) continue;
                        if (!callee || callee->isVariadic() || i < arg_offset) {
                            ok = false;
                            return false;
                        }
                        const unsigned p_idx = i - arg_offset;
                        if (p_idx >= callee->getNumParams()) {
                            ok = false;
                            return false;
                        }
                        if (!check_arg(callee->getParamDecl(p_idx)->getType(), arg)) return false;
                    }
                    return true;
                }
                bool VisitCXXConstructExpr(CXXConstructExpr* ctor) {
                    const auto* cd = ctor->getConstructor();
                    for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                        const Expr* arg = ctor->getArg(i);
                        if (!arg || !may_ref(arg, target)) continue;
                        if (!cd || cd->isVariadic() || i >= cd->getNumParams()) {
                            ok = false;
                            return false;
                        }
                        if (!check_arg(cd->getParamDecl(i)->getType(), arg)) return false;
                    }
                    return true;
                }
                bool check_record_inits(const QualType rec_ty, llvm::ArrayRef<Expr*> inits) {
                    const auto* rec = rec_ty.isNull() ? nullptr : rec_ty->getAsCXXRecordDecl();
                    const auto* def = rec ? rec->getDefinition() : nullptr;
                    if (!def) {
                        for (const Expr* init : inits) {
                            if (may_ref(init, target)) {
                                ok = false;
                                return false;
                            }
                        }
                        return true;
                    }
                    unsigned idx = 0;
                    for (const auto& base : def->bases()) {
                        if (idx >= inits.size()) break;
                        const Expr* init = inits[idx++];
                        if (may_ref(init, target) &&
                            base.getType()->isRecordType()) {
                            const auto* brec = base.getType()->getAsCXXRecordDecl();
                            if (const auto* bdef = brec ? brec->getDefinition() : nullptr) {
                                for (const auto* bf : bdef->fields()) {
                                    if (bf->getType()->isReferenceType() &&
                                        !bf->getType().getNonReferenceType().isConstQualified()) {
                                        ok = false;
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                    for (const auto* field : def->fields()) {
                        if (field->isUnnamedBitField()) continue;
                        if (idx >= inits.size()) break;
                        const Expr* init = inits[idx++];
                        if (!check_arg(field->getType(), init)) return false;
                    }
                    return true;
                }
                bool VisitInitListExpr(InitListExpr* list) {
                    if (!list->isSemanticForm() || !list->getType()->isRecordType()) return true;
                    return check_record_inits(list->getType(), list->inits());
                }
                bool VisitCXXParenListInitExpr(CXXParenListInitExpr* list) {
                    if (!list->getType()->isRecordType()) return true;
                    return check_record_inits(list->getType(), list->getInitExprs());
                }
            } checker(target, expr_may_reference_var);
            checker.TraverseStmt(const_cast<Stmt*>(body));
            return checker.ok;
        };

        const bool len_param_immutable =
            len_param != nullptr && is_len_param_immutable(fn_def->getBody(), len_param);

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.AddInitializers = false;
        opts.AddEHEdges = true;
        auto graph = CFG::buildCFG(fn_def, fn_def->getBody(), &context, opts);
        if (!graph || graph->getNumBlockIDs() > 4096) return false;

        struct ParamWipeState {
            bool wiped = false;
            bool len_valid = false;
            std::set<const VarDecl*> alias_ptrs;

            void invalidate_all() {
                wiped = false;
                len_valid = false;
                alias_ptrs.clear();
            }

            bool intersect_from(const ParamWipeState& other) {
                bool changed = false;
                if (wiped && !other.wiped) {
                    wiped = false;
                    changed = true;
                }
                if (len_valid && !other.len_valid) {
                    len_valid = false;
                    changed = true;
                }
                for (auto it = alias_ptrs.begin(); it != alias_ptrs.end();) {
                    if (!other.alias_ptrs.count(*it)) {
                        it = alias_ptrs.erase(it);
                        changed = true;
                    } else {
                        ++it;
                    }
                }
                return changed;
            }
        };

        auto peel_non_shifting_casts = [&](const Expr* expr) -> const Expr* {
            while (expr) {
                if (const auto* parens = dyn_cast<ParenExpr>(expr)) {
                    expr = parens->getSubExpr();
                } else if (const auto* ce = dyn_cast<CastExpr>(expr)) {
                    const auto ck = ce->getCastKind();
                    if (ck == CK_NoOp || ck == CK_BitCast || ck == CK_LValueBitCast ||
                        ck == CK_LValueToRValue || ck == CK_ArrayToPointerDecay ||
                        ck == CK_FunctionToPointerDecay) {
                        expr = ce->getSubExpr();
                    } else {
                        break;
                    }
                } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
                    expr = bte->getSubExpr();
                } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(expr)) {
                    expr = mte->getSubExpr();
                } else {
                    break;
                }
            }
            return expr;
        };

        auto is_alias_or_param = [&](const Expr* expr, const ParamWipeState& st) -> bool {
            const Expr* cur = peel_non_shifting_casts(expr);
            while (cur) {
                cur = peel_non_shifting_casts(cur);
                if (!cur) return false;
                if (const Expr* addr = safecpp_addr_of_operand(cur)) {
                    cur = addr;
                    continue;
                }
                if (const auto* sub = dyn_cast<ArraySubscriptExpr>(cur)) {
                    const Expr* base = peel_non_shifting_casts(sub->getBase());
                    if (base && base->getType()->isArrayType() &&
                        is_const_zero_offset(sub->getIdx(), context)) {
                        cur = base;
                        continue;
                    }
                    return false;
                }
                if (const auto* ref = dyn_cast<DeclRefExpr>(cur)) {
                    const auto* var = dyn_cast<VarDecl>(ref->getDecl());
                    if (!var) return false;
                    if (var == target_param && p0_ty->isReferenceType()) return true;
                    return st.alias_ptrs.count(var) != 0;
                }
                return false;
            }
            return false;
        };

        auto erase_alias_or_len = [&](const Expr* expr, ParamWipeState& st, auto&& self) -> void {
            if (!expr) return;
            const Expr* cur = expr->IgnoreParenImpCasts();
            if (const auto* cast = dyn_cast<ExplicitCastExpr>(cur)) {
                self(cast->getSubExpr(), st, self);
                return;
            }
            if (const auto* cond = dyn_cast<AbstractConditionalOperator>(cur)) {
                if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(cond))
                    self(bcond->getCommon(), st, self);
                else
                    self(cond->getTrueExpr(), st, self);
                self(cond->getFalseExpr(), st, self);
                return;
            }
            if (const auto* bin = dyn_cast<BinaryOperator>(cur);
                bin && bin->getOpcode() == BO_Comma) {
                self(bin->getRHS(), st, self);
                return;
            }
            if (const auto* ref = dyn_cast<DeclRefExpr>(cur)) {
                if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                    st.alias_ptrs.erase(var);
                    if (len_param && var == len_param) st.len_valid = false;
                }
            }
        };

        auto is_safe_local_scalar = [&](const Expr* expr) -> bool {
            const auto* ref = dyn_cast_or_null<DeclRefExpr>(unwrap_value_wrappers(expr));
            if (!ref) return false;
            const auto* var = dyn_cast<VarDecl>(ref->getDecl());
            if (!var || var == target_param || var == len_param || !var->hasLocalStorage() ||
                var->getType()->isReferenceType() || var->getType()->isPointerType() ||
                var->getType()->isRecordType() || var->getType()->isArrayType())
                return false;
            return true;
        };

        auto inner_call_wipes_target = [&](const CallExpr* call, const FunctionDecl* callee,
                                           const ParamWipeState& st) -> bool {
            if (!call || !callee) return false;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                return is_alias_or_param(mcall->getImplicitObjectArgument(), st) &&
                       member_wipe_covers_whole_object(callee, mcall, target_param->getType());
            }
            if (call->getNumArgs() < 1 || !is_alias_or_param(call->getArg(0), st)) return false;
            const llvm::StringRef name = callee->getIdentifier() ? callee->getName() : "";
            auto arg_covers = [&](const Expr* len_expr) -> bool {
                return is_proven_const_at_least(len_expr, target_bytes) ||
                       (len_param && st.len_valid && is_var_ref(len_expr, len_param));
            };
            if (is_secure_zero_name(callee)) {
                if (name == "secure_zero_object") {
                    const QualType obj_ty = call->getArg(0)->getType().getNonReferenceType();
                    if (obj_ty.isNull() || obj_ty->isIncompleteType() || obj_ty->isDependentType())
                        return false;
                    if (context.getTypeSizeInChars(obj_ty).getQuantity() < target_bytes)
                        return false;
                    if (!target_type.isNull()) {
                        const auto* trec = target_type.getNonReferenceType()->getAsCXXRecordDecl();
                        const auto* orec = obj_ty->getAsCXXRecordDecl();
                        if (trec && orec && trec->getCanonicalDecl() != orec->getCanonicalDecl())
                            return false;
                    }
                    return true;
                }
                if (name == "memset_explicit" || name == "__builtin_memset_explicit") {
                    return call->getNumArgs() >= 3 && is_zero_constant_expr(call->getArg(1)) &&
                           arg_covers(call->getArg(2));
                }
                if (name == "memset_s") {
                    return call->getNumArgs() >= 4 && arg_covers(call->getArg(1)) &&
                           is_zero_constant_expr(call->getArg(2)) && arg_covers(call->getArg(3));
                }
                return call->getNumArgs() >= 2 &&
                       call->getArg(1)->getType()->isIntegralOrEnumerationType() &&
                       arg_covers(call->getArg(1));
            }
            const FunctionDecl* sub_def = nullptr;
            if (callee->hasBody(sub_def) && sub_def) {
                if (callee->getNumParams() == 2 && call->getNumArgs() == 2 &&
                    call->getArg(1)->getType()->isIntegralOrEnumerationType() &&
                    !arg_covers(call->getArg(1)))
                    return false;
                if (!seen.insert(sub_def).second) return false;
                const bool ok = free_fn_unconditionally_wipes_param(sub_def, target_bytes,
                                                                    target_type, seen, depth + 1);
                seen.erase(sub_def);
                return ok;
            }
            if (call->getNumArgs() == 1 && callee->getNumParams() == 1) {
                QualType arg_ty = call->getArg(0)->getType().getNonReferenceType();
                if (arg_ty->isPointerType()) arg_ty = arg_ty->getPointeeType();
                if (arg_ty.isNull() || arg_ty->isVoidType() || arg_ty->isIncompleteType() ||
                    arg_ty->isDependentType())
                    return false;
                if (context.getTypeSizeInChars(arg_ty).getQuantity() < target_bytes) return false;
                if (!target_type.isNull()) {
                    const auto* trec = target_type.getNonReferenceType()->getAsCXXRecordDecl();
                    const auto* arec = arg_ty->getAsCXXRecordDecl();
                    if (trec && arec && trec->getCanonicalDecl() != arec->getCanonicalDecl())
                        return false;
                }
                return true;
            }
            if (call->getNumArgs() == 2 && callee->getNumParams() == 2 &&
                call->getArg(1)->getType()->isIntegralOrEnumerationType()) {
                return arg_covers(call->getArg(1));
            }
            return false;
        };

        auto apply_stmt = [&](const Stmt* stmt, ParamWipeState& st) {
            if (!stmt) return;
            // CFG can expose calls nested inside an unevaluated typeid operand as
            // separate elements. Do not let those calls contribute to the wipe proof.
            auto in_unevaluated_typeid_operand = [&](const Stmt* node) {
                llvm::SmallVector<const Stmt*, 8> pending{node};
                llvm::SmallPtrSet<const Stmt*, 16> visited;
                while (!pending.empty() && visited.size() < 64) {
                    const Stmt* cur = pending.pop_back_val();
                    if (!visited.insert(cur).second) continue;
                    for (const auto& parent : context.getParents(*cur)) {
                        if (const auto* typeid_expr = parent.get<CXXTypeidExpr>();
                            typeid_expr && !typeid_expr->isTypeOperand() &&
                            !typeid_expr->isPotentiallyEvaluated())
                            return true;
                        if (const auto* parent_stmt = parent.get<Stmt>())
                            pending.push_back(parent_stmt);
                    }
                }
                return false;
            };
            if (isa<Expr>(stmt) && in_unevaluated_typeid_operand(stmt)) return;
            if (const auto* asm_stmt = dyn_cast<AsmStmt>(stmt)) {
                // An output can overwrite the target directly; a memory clobber
                // paired with a pointer input can write through that pointer.
                if (asm_stmt->getNumOutputs() != 0 || asm_may_write_through_input(asm_stmt))
                    st.invalidate_all();
                return;
            }
            if (const auto* ds = dyn_cast<DeclStmt>(stmt)) {
                for (const Decl* d : ds->decls()) {
                    const auto* var = dyn_cast<VarDecl>(d);
                    if (!var || !var->hasLocalStorage() || !var->hasInit()) continue;
                    const QualType ty = var->getType();
                    if (ty->isPointerType() && !ty->isReferenceType() && !ty.isVolatileQualified()) {
                        if (is_alias_or_param(var->getInit(), st))
                            st.alias_ptrs.insert(var);
                        else
                            st.alias_ptrs.erase(var);
                    }
                    if (const Expr* addr =
                            safecpp_addr_of_operand(unwrap_value_wrappers(var->getInit())))
                        erase_alias_or_len(addr, st, erase_alias_or_len);
                    if (ty->isReferenceType() && !ty.getNonReferenceType().isConstQualified())
                        erase_alias_or_len(var->getInit(), st, erase_alias_or_len);
                    if (len_param && expr_may_reference_var(var->getInit(), len_param) &&
                        (ty->isPointerType() ||
                         (ty->isReferenceType() && !ty.getNonReferenceType().isConstQualified())))
                        st.len_valid = false;
                }
                return;
            }
            if (const auto* bin = dyn_cast<BinaryOperator>(stmt); bin && bin->isAssignmentOp()) {
                erase_alias_or_len(bin->getLHS(), st, erase_alias_or_len);
                if (is_safe_local_scalar(bin->getLHS())) return;
                bool preserve_aliases = false;
                if (bin->getOpcode() == BO_Assign) {
                    const Expr* lhs_e = bin->getLHS()->IgnoreParenImpCasts();
                    const QualType lhs_ty = lhs_e->getType();
                    const Expr* base_e = nullptr;
                    if (const auto* sub = dyn_cast<ArraySubscriptExpr>(lhs_e)) {
                        base_e = sub->getBase()->getType()->isPointerType() ? sub->getBase()
                                                                            : sub->getIdx();
                    } else if (const auto* deref = dyn_cast<UnaryOperator>(lhs_e);
                               deref && deref->getOpcode() == UO_Deref) {
                        const Expr* inner = deref->getSubExpr()->IgnoreParenImpCasts();
                        if (const auto* add = dyn_cast<BinaryOperator>(inner);
                            add && add->getOpcode() == BO_Add) {
                            base_e = add->getLHS()->getType()->isPointerType() ? add->getLHS()
                                                                               : add->getRHS();
                        }
                    }
                    if (base_e && !lhs_ty.isNull() && lhs_ty->isScalarType() &&
                        !lhs_ty->isPointerType() && !lhs_ty->isMemberPointerType() &&
                        is_alias_or_param(base_e, st)) {
                        preserve_aliases = true;
                    }
                }
                if (preserve_aliases)
                    st.wiped = false;
                else
                    st.invalidate_all();
                return;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(stmt)) {
                if (uo->isIncrementDecrementOp()) {
                    erase_alias_or_len(uo->getSubExpr(), st, erase_alias_or_len);
                    if (!is_safe_local_scalar(uo->getSubExpr())) st.invalidate_all();
                } else if (uo->getOpcode() == UO_AddrOf) {
                    erase_alias_or_len(uo->getSubExpr(), st, erase_alias_or_len);
                }
                return;
            }
            if (const auto* call = dyn_cast<CallExpr>(stmt)) {
                const FunctionDecl* callee = call->getDirectCallee();
                if (callee && is_secure_zero_callee(callee) &&
                    inner_call_wipes_target(call, callee, st)) {
                    st.wiped = true;
                    return;
                }
                st.invalidate_all();
                return;
            }
            if (isa<CXXConstructExpr, CXXNewExpr, AtomicExpr, CXXRewrittenBinaryOperator>(stmt)) {
                st.invalidate_all();
            }
        };

        ParamWipeState entry_state;
        entry_state.len_valid = len_param_immutable;
        if (p0_ty->isPointerType()) entry_state.alias_ptrs.insert(target_param);
        std::map<const CFGBlock*, ParamWipeState> incoming;
        incoming.emplace(&graph->getEntry(), entry_state);
        std::deque<const CFGBlock*> work{&graph->getEntry()};
        unsigned steps = 0;
        const unsigned max_steps = graph->getNumBlockIDs() * 16 + 64;
        while (!work.empty() && steps++ < max_steps) {
            const auto* block = work.front();
            work.pop_front();
            ParamWipeState out = incoming.at(block);
            const Stmt* term = block->getTerminatorStmt();
            const bool last_is_throw = !block->empty() && block->back().getAs<CFGStmt>() &&
                                       isa<CXXThrowExpr>(block->back().getAs<CFGStmt>()->getStmt());
            const bool is_throw_term = (term && isa<CXXThrowExpr>(term)) || last_is_throw;
            const bool has_eh_edges =
                !block->getTerminator().isValid() && block->succ_size() > 1 && !block->empty();
            ParamWipeState eh_state = out;
            const size_t n = block->size();
            for (size_t i = 0; i < n; ++i) {
                const bool is_tail = has_eh_edges && i + 1 == n;
                if (is_tail) eh_state = out;
                if (auto item = (*block)[i].getAs<CFGStmt>()) {
                    apply_stmt(item->getStmt(), out);
                } else if (auto dtor_item = (*block)[i].getAs<CFGImplicitDtor>()) {
                    const CXXDestructorDecl* d = dtor_item->getDestructorDecl(context);
                    const bool is_subobj_dtor = dtor_item->getKind() == CFGElement::MemberDtor ||
                                                dtor_item->getKind() == CFGElement::BaseDtor;
                    const bool is_safe_secret_buf =
                        is_subobj_dtor && d && is_safecpp_record(d->getParent(), "secret_buffer");
                    if (!is_safe_secret_buf && (!d || !d->isTrivial())) out.invalidate_all();
                }
                if (is_tail) eh_state.intersect_from(out);
            }
            if (!has_eh_edges) eh_state = out;
            size_t succ_idx = 0;
            for (const auto& edge : block->succs()) {
                const auto* next = edge.getReachableBlock();
                const size_t idx = succ_idx++;
                if (!next) continue;
                const bool is_eh_edge = (has_eh_edges && idx > 0) || is_throw_term;
                if (is_eh_edge) {
                    if (next == &graph->getExit()) continue;
                    auto [it, fresh] = incoming.try_emplace(next, eh_state);
                    if (fresh || it->second.intersect_from(eh_state)) work.push_back(next);
                } else {
                    ParamWipeState edge_out = out;
                    if (const auto* for_s = dyn_cast_or_null<ForStmt>(term);
                        for_s && idx == 1) {
                        uint64_t total_bytes = 0;
                        const Expr* base = nullptr;
                        bool is_post_inc = false;
                        bool used_len_param = false;
                        if (match_complete_volatile_zero_loop_shape(
                                for_s, total_bytes, base, is_post_inc,
                                out.len_valid ? len_param : nullptr, &used_len_param) &&
                            !is_post_inc && base && is_alias_or_param(base, out)) {
                            if (used_len_param || total_bytes >= static_cast<uint64_t>(target_bytes))
                                edge_out.wiped = true;
                        }
                    }
                    auto [it, fresh] = incoming.try_emplace(next, edge_out);
                    if (fresh || it->second.intersect_from(edge_out)) work.push_back(next);
                }
            }
        }
        if (steps >= max_steps) return false;
        auto exit_it = incoming.find(&graph->getExit());
        return exit_it != incoming.end() && exit_it->second.wiped;
    }

    // Verifies that a secure-zero call zeroes at least `target_bytes` with a proven
    // zero fill byte and proven compile-time size (for `memset_s`, also `smax`).
    // For user-annotated `SAFECPP_SECURE_ZERO` free functions with a visible body,
    // verifies unconditional full-coverage erasure of parameter 0.
    bool verify_wipe_call_args(const CallExpr* call, const FunctionDecl* callee,
                               int64_t target_bytes, QualType target_type = QualType()) const {
        if (!call || !callee || target_bytes < 0) return false;
        const llvm::StringRef name = callee->getIdentifier() ? callee->getName() : "";
        if (is_secure_zero_name(callee)) {
            if (name == "secure_zero_object") {
                if (call->getNumArgs() < 1) return false;
                const QualType obj_type = call->getArg(0)->getType().getNonReferenceType();
                if (obj_type.isNull() || obj_type->isIncompleteType() ||
                    obj_type->isDependentType())
                    return false;
                if (context.getTypeSizeInChars(obj_type).getQuantity() < target_bytes) return false;
                if (!target_type.isNull()) {
                    const auto* trec = target_type.getNonReferenceType()->getAsCXXRecordDecl();
                    const auto* orec = obj_type->getAsCXXRecordDecl();
                    if (trec && orec && trec->getCanonicalDecl() != orec->getCanonicalDecl())
                        return false;
                }
                return true;
            }
            if (name == "memset_explicit" || name == "__builtin_memset_explicit") {
                return call->getNumArgs() >= 3 && is_zero_constant_expr(call->getArg(1)) &&
                       is_proven_const_at_least(call->getArg(2), target_bytes);
            }
            if (name == "memset_s") {
                return call->getNumArgs() >= 4 &&
                       is_proven_const_at_least(call->getArg(1), target_bytes) &&
                       is_zero_constant_expr(call->getArg(2)) &&
                       is_proven_const_at_least(call->getArg(3), target_bytes);
            }
            return call->getNumArgs() >= 2 &&
                   call->getArg(1)->getType()->isIntegralOrEnumerationType() &&
                   is_proven_const_at_least(call->getArg(1), target_bytes);
        }
        if (!has_annot(callee, "safecpp.secure_zero") || callee->isVariadic()) return false;
        const FunctionDecl* def = nullptr;
        if (callee->hasBody(def) && def) {
            if (callee->getNumParams() == 2) {
                if (call->getNumArgs() < 2 ||
                    !call->getArg(1)->getType()->isIntegralOrEnumerationType() ||
                    !is_proven_const_at_least(call->getArg(1), target_bytes))
                    return false;
            } else if (callee->getNumParams() != 1) {
                return false;
            }
            llvm::SmallPtrSet<const FunctionDecl*, 8> seen;
            seen.insert(def);
            return free_fn_unconditionally_wipes_param(def, target_bytes, target_type, seen, 0);
        }
        if (callee->getNumParams() == 2 && call->getNumArgs() >= 2 &&
            call->getArg(1)->getType()->isIntegralOrEnumerationType()) {
            return is_proven_const_at_least(call->getArg(1), target_bytes);
        }
        if (callee->getNumParams() == 1 && call->getNumArgs() == 1) {
            QualType arg_type = call->getArg(0)->getType().getNonReferenceType();
            if (arg_type->isPointerType()) arg_type = arg_type->getPointeeType();
            if (arg_type.isNull() || arg_type->isVoidType() || arg_type->isIncompleteType() ||
                arg_type->isDependentType())
                return false;
            if (context.getTypeSizeInChars(arg_type).getQuantity() < target_bytes) return false;
            if (!target_type.isNull()) {
                const auto* trec = target_type.getNonReferenceType()->getAsCXXRecordDecl();
                const auto* arec = arg_type->getAsCXXRecordDecl();
                if (trec && arec && trec->getCanonicalDecl() != arec->getCanonicalDecl())
                    return false;
            }
            return true;
        }
        return false;
    }

    static bool is_this_expr_unwrapped(const Expr* expr) {
        expr = unwrap_value_wrappers(expr);
        while (const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(expr))
            expr = unwrap_value_wrappers(cast->getSubExpr());
        return isa_and_nonnull<CXXThisExpr>(expr);
    }

    static const FieldDecl* direct_this_field(const Expr* expr) {
        expr = unwrap_value_wrappers(expr);
        while (const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(expr))
            expr = unwrap_value_wrappers(cast->getSubExpr());
        if (const Expr* sub = safecpp_addr_of_operand(expr)) {
            expr = unwrap_value_wrappers(sub);
            if (const auto* arr_sub = dyn_cast_or_null<ArraySubscriptExpr>(expr)) {
                if (!arr_sub->getIdx()->isTypeDependent() && !arr_sub->getIdx()->isValueDependent()) {
                    expr = unwrap_value_wrappers(arr_sub->getBase());
                    const auto* idx = arr_sub->getIdx();
                    if (const auto* il = dyn_cast<IntegerLiteral>(idx); !il || !il->getValue().isZero())
                        return nullptr;
                } else {
                    return nullptr;
                }
            }
        }
        const auto* mem = dyn_cast_or_null<MemberExpr>(expr);
        if (!mem || !is_this_expr_unwrapped(mem->getBase())) return nullptr;
        const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl());
        return field ? field->getCanonicalDecl() : nullptr;
    }

    static const FieldDecl* direct_this_root_field(const Expr* expr, bool& out_indirect,
                                                     bool& out_whole_this) {
        out_indirect = false;
        out_whole_this = false;
        const Expr* cur = unwrap_value_wrappers(expr);
        const FieldDecl* outermost_this_field = nullptr;
        for (unsigned step = 0; cur && step < 16; ++step) {
            cur = unwrap_value_wrappers(cur);
            if (const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(cur)) {
                cur = cast->getSubExpr();
                continue;
            }
            if (const auto* sub = dyn_cast_or_null<ArraySubscriptExpr>(cur)) {
                const Expr* base = unwrap_value_wrappers(sub->getBase());
                if (base && base->getType()->isArrayType()) {
                    cur = base;
                    continue;
                }
                out_indirect = true;
                return nullptr;
            }
            if (const auto* mem = dyn_cast_or_null<MemberExpr>(cur)) {
                if (mem->isArrow()) {
                    if (is_this_expr_unwrapped(mem->getBase())) {
                        const auto* f = dyn_cast<FieldDecl>(mem->getMemberDecl());
                        return f ? f->getCanonicalDecl() : nullptr;
                    }
                    out_indirect = true;
                    return nullptr;
                }
                const auto* f = dyn_cast<FieldDecl>(mem->getMemberDecl());
                if (is_this_expr_unwrapped(mem->getBase()))
                    return f ? f->getCanonicalDecl() : nullptr;
                outermost_this_field = f ? f->getCanonicalDecl() : outermost_this_field;
                cur = mem->getBase();
                continue;
            }
            if (const auto* uo = dyn_cast_or_null<UnaryOperator>(cur);
                uo && uo->getOpcode() == UO_Deref) {
                if (is_this_expr_unwrapped(uo->getSubExpr())) {
                    out_whole_this = true;
                    return nullptr;
                }
                out_indirect = true;
                return nullptr;
            }
            if (const auto* ref = dyn_cast_or_null<DeclRefExpr>(cur)) {
                if (const auto* var = dyn_cast<VarDecl>(ref->getDecl());
                    var && var->getType()->isReferenceType()) {
                    out_indirect = true;
                }
                return nullptr;
            }
            break;
        }
        return outermost_this_field;
    }

    static bool is_mutating_overloaded_op(OverloadedOperatorKind op) {
        return op == OO_Equal || op == OO_PlusEqual || op == OO_MinusEqual || op == OO_StarEqual ||
               op == OO_SlashEqual || op == OO_PercentEqual || op == OO_CaretEqual ||
               op == OO_AmpEqual || op == OO_PipeEqual || op == OO_LessLessEqual ||
               op == OO_GreaterGreaterEqual || op == OO_PlusPlus || op == OO_MinusMinus;
    }

    bool type_has_mutable_indirection(QualType ty, unsigned depth = 0) const {
        if (depth > 8 || ty.isNull()) return false;
        ty = ty.getNonReferenceType();
        if (ty->isArrayType()) ty = context.getBaseElementType(ty);
        if (ty->isPointerType() && !ty->isFunctionPointerType()) {
            const QualType pointee = ty->getPointeeType().getNonReferenceType();
            if (!pointee.isConstQualified()) return true;
            return (pointee->isRecordType() || pointee->isPointerType() ||
                    pointee->isArrayType()) &&
                   type_has_mutable_indirection(pointee, depth + 1);
        }
        if (!ty->isRecordType()) return false;
        const auto* rec = ty->getAsCXXRecordDecl();
        const auto* def = rec ? rec->getDefinition() : nullptr;
        if (!def) return false;
        for (const auto& base : def->bases()) {
            if (type_has_mutable_indirection(base.getType(), depth + 1)) return true;
        }
        for (const auto* field : def->fields()) {
            if (field->isUnnamedBitField()) continue;
            const QualType raw_fty = field->getType();
            if (raw_fty->isReferenceType()) {
                const QualType ref_non_ref = raw_fty.getNonReferenceType();
                if (!ref_non_ref.isConstQualified()) return true;
                if (type_has_mutable_indirection(ref_non_ref, depth + 1)) return true;
                continue;
            }
            if (type_has_mutable_indirection(raw_fty, depth + 1)) return true;
        }
        return false;
    }

    static bool record_has_mutable_field(const CXXRecordDecl* rec, unsigned depth = 0) {
        if (!rec || depth > 16) return false;
        const auto* def = rec->getDefinition();
        if (!def) return false;
        for (const auto& base : def->bases()) {
            if (record_has_mutable_field(base.getType()->getAsCXXRecordDecl(), depth + 1))
                return true;
        }
        for (const auto* field : def->fields()) {
            if (field->isMutable()) return true;
            QualType fty = field->getType().getNonReferenceType().getCanonicalType();
            while (const auto* arr = dyn_cast<ArrayType>(fty.getTypePtr()))
                fty = arr->getElementType().getCanonicalType();
            if (fty->isRecordType() &&
                record_has_mutable_field(fty->getAsCXXRecordDecl(), depth + 1)) {
                return true;
            }
        }
        return false;
    }

    bool method_unconditionally_wipes_object(const CXXRecordDecl* rec_def,
                                             const FunctionDecl* method_def,
                                             llvm::SmallPtrSetImpl<const FunctionDecl*>& seen,
                                             unsigned depth) const {
        if (!rec_def || !method_def || !method_def->getBody() || depth > 3) return false;
#if LLVM_VERSION_MAJOR >= 22
        const QualType rec_type = context.getCanonicalTagType(rec_def);
#else
        const QualType rec_type = context.getRecordType(rec_def);
#endif
        if (rec_type->isIncompleteType() || rec_type->isDependentType()) return false;
        const int64_t obj_bytes = context.getTypeSizeInChars(rec_type).getQuantity();

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.AddInitializers = false;
        opts.AddEHEdges = true;
        auto graph = CFG::buildCFG(method_def, method_def->getBody(), &context, opts);
        if (!graph || graph->getNumBlockIDs() > 4096) return false;

        struct WipeState {
            bool whole = false;
            std::set<const FieldDecl*> fields;
            std::map<const VarDecl*, const FieldDecl*> ptr_fields;

            void invalidate_all() {
                whole = false;
                fields.clear();
                ptr_fields.clear();
            }

            void invalidate_field(const FieldDecl* field) {
                whole = false;
                if (field) fields.erase(field->getCanonicalDecl());
            }

            bool intersect_from(const WipeState& other) {
                bool changed = false;
                for (auto it = ptr_fields.begin(); it != ptr_fields.end();) {
                    auto oit = other.ptr_fields.find(it->first);
                    if (oit == other.ptr_fields.end() || oit->second != it->second) {
                        it = ptr_fields.erase(it);
                        changed = true;
                    } else {
                        ++it;
                    }
                }
                if (whole && other.whole) return changed;
                if (other.whole) return changed;
                if (whole) {
                    whole = false;
                    fields = other.fields;
                    return true;
                }
                for (auto it = fields.begin(); it != fields.end();) {
                    if (!other.fields.count(*it)) {
                        it = fields.erase(it);
                        changed = true;
                    } else {
                        ++it;
                    }
                }
                return changed;
            }
        };

        auto is_safe_local_plain_var = [&](const Expr* e, bool allow_array) -> bool {
            const auto* ref = dyn_cast_or_null<DeclRefExpr>(e);
            if (!ref) return false;
            const auto* var = dyn_cast<VarDecl>(ref->getDecl());
            if (!var || !var->hasLocalStorage() || var->getType()->isReferenceType()) return false;
            const QualType ty = var->getType();
            if (ty->isPointerType() || ty->isRecordType()) return false;
            if (ty->isArrayType()) {
                if (!allow_array) return false;
                const QualType elem = context.getBaseElementType(ty);
                return !elem->isPointerType() && !elem->isRecordType();
            }
            return true;
        };

        auto invalidate_expr = [&](const Expr* expr, WipeState& st,
                                   bool is_direct_write_lhs = false) {
            if (!expr) return;
            const Expr* inner = unwrap_value_wrappers(expr);
            while (const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(inner))
                inner = unwrap_value_wrappers(cast->getSubExpr());
            if (!inner) {
                st.invalidate_all();
                return;
            }
            if (const Expr* sub = safecpp_addr_of_operand(inner)) inner = sub;
            if (is_this_expr_unwrapped(inner)) {
                st.invalidate_all();
                return;
            }
            bool indirect = false;
            bool whole_this = false;
            if (const FieldDecl* field = direct_this_root_field(inner, indirect, whole_this)) {
                st.invalidate_field(field);
                return;
            }
            if (indirect || whole_this) {
                st.invalidate_all();
                return;
            }
            if (is_direct_write_lhs) {
                if (const auto* ref = dyn_cast<DeclRefExpr>(inner)) {
                    if (const auto* var = dyn_cast<VarDecl>(ref->getDecl());
                        var && !var->getType()->isReferenceType()) {
                        return;
                    }
                }
                st.invalidate_all();
                return;
            }
            if (!is_safe_local_plain_var(inner, /*allow_array=*/true)) st.invalidate_all();
        };

        auto invalidate_ptr_expr = [&](const Expr* expr, WipeState& st) {
            if (!expr) return;
            const Expr* cur = unwrap_value_wrappers(expr);
            while (const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(cur))
                cur = unwrap_value_wrappers(cast->getSubExpr());
            if (!cur) {
                st.invalidate_all();
                return;
            }
            if (const Expr* addr_op = safecpp_addr_of_operand(cur)) {
                invalidate_expr(addr_op, st);
                return;
            }
            if (cur->getType()->isArrayType()) {
                invalidate_expr(cur, st);
                return;
            }
            st.invalidate_all();
        };

        const bool has_mutable_field = record_has_mutable_field(rec_def);

        auto invalidate_param_arg = [&](QualType pt, const Expr* arg, WipeState& st) {
            if (!arg) return;
            const bool is_mut_ptr = pt->isPointerType() &&
                                    !pt->getPointeeType().isConstQualified() &&
                                    !pt->isFunctionPointerType();
            const bool is_mut_ref = pt->isReferenceType() &&
                                    !pt.getNonReferenceType().isConstQualified();
            if (is_mut_ptr || is_const_ref_to_mut_ptr(pt)) {
                invalidate_ptr_expr(arg, st);
            } else if (is_mut_ref) {
                invalidate_expr(arg, st);
                if (pt.getNonReferenceType()->isPointerType()) invalidate_ptr_expr(arg, st);
            } else if (has_mutable_field && (pt->isPointerType() || pt->isReferenceType())) {
                invalidate_expr(arg, st);
            } else if (type_has_mutable_indirection(pt)) {
                st.invalidate_all();
            }
        };

        auto invalidate_mutating_args = [&](const CallExpr* call, const FunctionDecl* callee,
                                            unsigned arg_offset, WipeState& st) {
            const unsigned num_params = callee ? callee->getNumParams() : 0;
            for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                const unsigned p_idx = i - arg_offset;
                const Expr* arg = call->getArg(i);
                if (!arg) continue;
                if (callee && p_idx < num_params) {
                    invalidate_param_arg(callee->getParamDecl(p_idx)->getType(), arg, st);
                } else if (!callee || callee->isVariadic()) {
                    const QualType at = arg->getType().getNonReferenceType();
                    if (at->isPointerType() && !at->getPointeeType().isConstQualified() &&
                        !at->isFunctionPointerType())
                        invalidate_ptr_expr(arg, st);
                    else if (type_has_mutable_indirection(at))
                        st.invalidate_all();
                }
            }
        };

        auto invalidate_nested_constructs = [&](const Stmt* s, WipeState& st, unsigned depth,
                                                auto&& self) -> void {
            if (!s) return;
            if (depth > 24) {
                st.invalidate_all();
                return;
            }
            if (isa<LambdaExpr, UnaryExprOrTypeTraitExpr, CXXNoexceptExpr, RequiresExpr>(s)) return;
            if (const auto* typeid_expr = dyn_cast<CXXTypeidExpr>(s);
                typeid_expr && !typeid_expr->isTypeOperand() &&
                !typeid_expr->isPotentiallyEvaluated())
                return;
            if (const auto* choose = dyn_cast<ChooseExpr>(s)) {
                if (!choose->isConditionDependent())
                    self(choose->getChosenSubExpr(), st, depth + 1, self);
                return;
            }
            if (const auto* generic = dyn_cast<GenericSelectionExpr>(s)) {
                if (!generic->isResultDependent())
                    self(generic->getResultExpr(), st, depth + 1, self);
                return;
            }
            if (const auto* ds = dyn_cast<DeclStmt>(s)) {
                for (const Decl* d : ds->decls()) {
                    if (const auto* vd = dyn_cast<VarDecl>(d); vd && vd->hasInit())
                        self(vd->getInit(), st, depth + 1, self);
                }
                return;
            }
            for (const Stmt* child : s->children())
                if (child) self(child, st, depth + 1, self);
            if (const auto* asm_stmt = dyn_cast<AsmStmt>(s)) {
                for (unsigned i = 0; i < asm_stmt->getNumOutputs(); ++i)
                    invalidate_expr(asm_stmt->getOutputExpr(i), st,
                                    /*is_direct_write_lhs=*/true);
                if (asm_may_write_through_input(asm_stmt))
                    for (unsigned i = 0; i < asm_stmt->getNumInputs(); ++i)
                        if (const Expr* input = asm_stmt->getInputExpr(i);
                            input && input->getType()->isPointerType())
                            st.invalidate_all();
                return;
            }
            if (isa<AtomicExpr, CXXRewrittenBinaryOperator>(s)) {
                st.invalidate_all();
                return;
            }
            if (const auto* ne = dyn_cast<CXXNewExpr>(s);
                is_reserved_global_placement_new(ne)) {
                st.invalidate_all();
                return;
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
                const auto* cd = ctor->getConstructor();
                if (!cd) {
                    st.invalidate_all();
                    return;
                }
                if (cd->isCopyOrMoveConstructor() && cd->isTrivial()) return;
                const unsigned num_params = cd->getNumParams();
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    if (i >= num_params) {
                        st.invalidate_all();
                        return;
                    }
                    invalidate_param_arg(cd->getParamDecl(i)->getType(), ctor->getArg(i), st);
                }
            }
        };

        auto erase_ptr_alias = [&](const Expr* expr, WipeState& st) {
            if (const auto* ref = dyn_cast_or_null<DeclRefExpr>(unwrap_value_wrappers(expr))) {
                if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) st.ptr_fields.erase(var);
            }
        };

        auto apply_wipe_stmt = [&](const Stmt* stmt, WipeState& st) {
            if (!stmt) return;
            if (const auto* ds = dyn_cast<DeclStmt>(stmt)) {
                invalidate_nested_constructs(ds, st, 0, invalidate_nested_constructs);
                for (const Decl* d : ds->decls()) {
                    const auto* var = dyn_cast<VarDecl>(d);
                    if (!var || !var->hasLocalStorage() || !var->hasInit()) continue;
                    const QualType ty = var->getType();
                    if (ty->isPointerType() && !ty->isReferenceType() && !ty.isVolatileQualified()) {
                        if (const FieldDecl* field = direct_this_field(var->getInit()))
                            st.ptr_fields[var] = field->getCanonicalDecl();
                        else
                            st.ptr_fields.erase(var);
                    }
                    if (const Expr* addr = safecpp_addr_of_operand(unwrap_value_wrappers(var->getInit())))
                        erase_ptr_alias(addr, st);
                    if (ty->isReferenceType() && !ty.getNonReferenceType().isConstQualified())
                        erase_ptr_alias(var->getInit(), st);
                }
                return;
            }
            if (const auto* bin = dyn_cast<BinaryOperator>(stmt)) {
                invalidate_nested_constructs(bin->getRHS(), st, 0, invalidate_nested_constructs);
                invalidate_nested_constructs(bin->getLHS(), st, 0, invalidate_nested_constructs);
                if (bin->isAssignmentOp()) {
                    erase_ptr_alias(bin->getLHS(), st);
                    bool preserve_ptr_aliases = false;
                    if (bin->getOpcode() == BO_Assign && !st.ptr_fields.empty()) {
                        const Expr* lhs_e = bin->getLHS()->IgnoreParenImpCasts();
                        const QualType lhs_ty = lhs_e->getType();
                        const Expr* base_e = nullptr;
                        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(lhs_e)) {
                            base_e = sub->getBase()->getType()->isPointerType() ? sub->getBase()
                                                                                : sub->getIdx();
                        } else if (const auto* deref = dyn_cast<UnaryOperator>(lhs_e);
                                   deref && deref->getOpcode() == UO_Deref) {
                            const Expr* inner = deref->getSubExpr()->IgnoreParenImpCasts();
                            if (const auto* add = dyn_cast<BinaryOperator>(inner);
                                add && add->getOpcode() == BO_Add) {
                                base_e = add->getLHS()->getType()->isPointerType()
                                             ? add->getLHS()
                                             : add->getRHS();
                            }
                        }
                        if (base_e && !lhs_ty.isNull() && lhs_ty->isScalarType() &&
                            !lhs_ty->isPointerType() && !lhs_ty->isMemberPointerType()) {
                            if (const auto* bref =
                                    dyn_cast<DeclRefExpr>(unwrap_value_wrappers(base_e))) {
                                if (const auto* bv = dyn_cast<VarDecl>(bref->getDecl());
                                    bv && st.ptr_fields.count(bv) != 0)
                                    preserve_ptr_aliases = true;
                            }
                        }
                    }
                    if (preserve_ptr_aliases) {
                        st.whole = false;
                        st.fields.clear();
                    } else {
                        invalidate_expr(bin->getLHS(), st, /*is_direct_write_lhs=*/true);
                    }
                }
                return;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(stmt)) {
                invalidate_nested_constructs(uo->getSubExpr(), st, 0, invalidate_nested_constructs);
                if (uo->isIncrementDecrementOp()) {
                    erase_ptr_alias(uo->getSubExpr(), st);
                    invalidate_expr(uo->getSubExpr(), st, /*is_direct_write_lhs=*/true);
                } else if (uo->getOpcode() == UO_AddrOf) {
                    erase_ptr_alias(uo->getSubExpr(), st);
                }
                return;
            }
            if (const auto* new_expr = dyn_cast<CXXNewExpr>(stmt)) {
                if (is_reserved_global_placement_new(new_expr) &&
                    new_expr->getNumPlacementArgs() > 0)
                    invalidate_ptr_expr(new_expr->getPlacementArg(0), st);
                invalidate_nested_constructs(new_expr->getConstructExpr(), st, 0,
                                             invalidate_nested_constructs);
                return;
            }
            const auto* call = dyn_cast<CallExpr>(stmt);
            if (!call) {
                invalidate_nested_constructs(stmt, st, 0, invalidate_nested_constructs);
                return;
            }
            for (const Expr* arg : call->arguments())
                invalidate_nested_constructs(arg, st, 0, invalidate_nested_constructs);
            const auto* callee = call->getDirectCallee();

            if (callee && is_secure_zero_name(callee)) {
                // Pure wipe calls do not mutate unrelated local alias pointers.
            } else {
                st.ptr_fields.clear();
            }

            if (const auto* op_call = dyn_cast<CXXOperatorCallExpr>(call)) {
                if (op_call->getOperator() == OO_Call && op_call->getNumArgs() >= 1) {
                    const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
                    if (!method) {
                        st.invalidate_all();
                        return;
                    }
                    const CXXRecordDecl* parent = method->getParent();
                    if (parent && parent->isLambda()) {
                        if (!parent->field_empty()) {
                            st.invalidate_all();
                            return;
                        }
                        invalidate_mutating_args(call, callee, 1, st);
                        return;
                    }
                    if (type_has_mutable_indirection(op_call->getArg(0)->getType()))
                        st.invalidate_all();
                    else
                        invalidate_expr(op_call->getArg(0), st);
                    invalidate_mutating_args(call, callee, 1, st);
                    return;
                }
                if (is_mutating_overloaded_op(op_call->getOperator()) &&
                    op_call->getNumArgs() >= 1) {
                    if (type_has_mutable_indirection(op_call->getArg(0)->getType()))
                        st.invalidate_all();
                    else
                        invalidate_expr(op_call->getArg(0), st);
                    invalidate_mutating_args(call, callee, 1, st);
                    return;
                }
                if (const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
                    method && !method->isStatic() && op_call->getNumArgs() >= 1) {
                    if (type_has_mutable_indirection(op_call->getArg(0)->getType())) {
                        st.invalidate_all();
                        invalidate_mutating_args(call, callee, 1, st);
                        return;
                    }
                    if (!method->isConst() || record_has_mutable_field(method->getParent())) {
                        invalidate_expr(op_call->getArg(0), st);
                        invalidate_mutating_args(call, callee, 1, st);
                        return;
                    }
                }
            }

            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                const Expr* obj = mcall->getImplicitObjectArgument();
                const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
                if (method && method->getOverloadedOperator() == OO_Call) {
                    const CXXRecordDecl* parent = method->getParent();
                    if (parent && parent->isLambda()) {
                        if (!parent->field_empty()) {
                            st.invalidate_all();
                            return;
                        }
                        invalidate_mutating_args(call, callee, 0, st);
                        return;
                    }
                    if (type_has_mutable_indirection(obj->getType()))
                        st.invalidate_all();
                    else
                        invalidate_expr(obj, st);
                    invalidate_mutating_args(call, callee, 0, st);
                    return;
                }
                if (is_this_expr_unwrapped(obj)) {
                    if (callee && has_annot(callee, "safecpp.secure_zero") &&
                        member_wipe_covers_whole_object(callee, mcall, rec_type)) {
                        st.whole = true;
                        return;
                    }
                    const FunctionDecl* helper_def = nullptr;
                    if (callee && callee->hasBody(helper_def) && helper_def &&
                        seen.insert(helper_def).second) {
                        const bool ok = method_unconditionally_wipes_object(
                            rec_def, helper_def, seen, depth + 1);
                        seen.erase(helper_def);
                        if (ok) {
                            st.whole = true;
                            return;
                        }
                    }
                    st.invalidate_all();
                    invalidate_mutating_args(call, callee, 0, st);
                    return;
                }
                if (callee && has_annot(callee, "safecpp.secure_zero")) {
                    if (const FieldDecl* field = direct_this_field(obj);
                        field &&
                        member_wipe_covers_whole_object(callee, mcall, field->getType())) {
                        if (type_has_mutable_indirection(obj->getType())) {
                            st.invalidate_all();
                            return;
                        }
                        st.fields.insert(field);
                        return;
                    }
                }
                if (type_has_mutable_indirection(obj->getType()))
                    st.invalidate_all();
                else
                    invalidate_expr(obj, st);
                invalidate_mutating_args(call, callee, 0, st);
                return;
            }

            if (callee && is_secure_zero_callee(callee) && call->getNumArgs() >= 1) {
                if (!is_secure_zero_name(callee)) invalidate_mutating_args(call, callee, 0, st);
                const Expr* dst = call->getArg(0);
                if (is_this_expr_unwrapped(dst)) {
                    if (verify_wipe_call_args(call, callee, obj_bytes, rec_type)) st.whole = true;
                    return;
                }
                if (const auto* uo = dyn_cast<UnaryOperator>(unwrap_value_wrappers(dst));
                    uo && uo->getOpcode() == UO_Deref && is_this_expr_unwrapped(uo->getSubExpr())) {
                    if (verify_wipe_call_args(call, callee, obj_bytes, rec_type)) st.whole = true;
                    return;
                }
                if (const FieldDecl* field = direct_this_field(dst)) {
                    const QualType ft = field->getType();
                    if (!ft.isNull() && !ft->isIncompleteType() && !ft->isDependentType()) {
                        const int64_t fbytes = context.getTypeSizeInChars(ft).getQuantity();
                        if (verify_wipe_call_args(call, callee, fbytes, ft))
                            st.fields.insert(field);
                    }
                }
                return;
            }

            ByteWriteOp byte_op;
            if (match_byte_write_op(call, byte_op) && byte_op.dst) {
                invalidate_ptr_expr(byte_op.dst, st);
                return;
            }

            if (!callee) {
                st.invalidate_all();
                return;
            }
            invalidate_mutating_args(call, callee, 0, st);
        };

        std::map<const CFGBlock*, WipeState> incoming;
        incoming.emplace(&graph->getEntry(), WipeState{});
        std::deque<const CFGBlock*> work{&graph->getEntry()};
        unsigned steps = 0;
        const unsigned max_steps = graph->getNumBlockIDs() * 16 + 64;
        while (!work.empty() && steps++ < max_steps) {
            const auto* block = work.front();
            work.pop_front();
            WipeState out = incoming.at(block);
            const Stmt* term = block->getTerminatorStmt();
            const bool last_is_throw = !block->empty() && block->back().getAs<CFGStmt>() &&
                                       isa<CXXThrowExpr>(block->back().getAs<CFGStmt>()->getStmt());
            const bool is_throw_term = (term && isa<CXXThrowExpr>(term)) || last_is_throw;
            const bool has_eh_edges =
                !block->getTerminator().isValid() && block->succ_size() > 1 && !block->empty();
            WipeState eh_state = out;
            const size_t n = block->size();
            for (size_t i = 0; i < n; ++i) {
                const bool is_tail = has_eh_edges && i + 1 == n;
                if (is_tail) eh_state = out;
                if (auto item = (*block)[i].getAs<CFGStmt>())
                    apply_wipe_stmt(item->getStmt(), out);
                else if (auto dtor_item = (*block)[i].getAs<CFGImplicitDtor>()) {
                    const CXXDestructorDecl* d = dtor_item->getDestructorDecl(context);
                    const bool is_subobj_dtor = dtor_item->getKind() == CFGElement::MemberDtor ||
                                                dtor_item->getKind() == CFGElement::BaseDtor;
                    const bool is_safe_secret_buf =
                        is_subobj_dtor && d && is_safecpp_record(d->getParent(), "secret_buffer");
                    if (!is_safe_secret_buf && (!d || !d->isTrivial())) out.invalidate_all();
                }
                // Intersect pre- and post-call states on throwing tail calls so neither an
                // unwiped pre-call state nor a post-call invalidation is lost on catch edges.
                if (is_tail) eh_state.intersect_from(out);
            }
            if (!has_eh_edges) eh_state = out;
            size_t succ_idx = 0;
            for (const auto& edge : block->succs()) {
                const auto* next = edge.getReachableBlock();
                const size_t idx = succ_idx++;
                if (!next) continue;
                const bool is_eh_edge = (has_eh_edges && idx > 0) || is_throw_term;
                if (is_eh_edge) {
                    // Uncaught unwind from a destructor terminates; caught edges continue normally.
                    if (next == &graph->getExit()) continue;
                    auto [it, fresh] = incoming.try_emplace(next, eh_state);
                    if (fresh || it->second.intersect_from(eh_state)) work.push_back(next);
                } else {
                    WipeState edge_out = out;
                    if (const auto* for_s = dyn_cast_or_null<ForStmt>(term);
                        for_s && idx == 1) {
                        uint64_t total_bytes = 0;
                        const Expr* base = nullptr;
                        bool is_post_inc = false;
                        if (match_complete_volatile_zero_loop_shape(for_s, total_bytes, base,
                                                                    is_post_inc) &&
                            !is_post_inc && base) {
                            const FieldDecl* target_field = direct_this_field(base);
                            if (!target_field) {
                                if (const auto* ref =
                                        dyn_cast<DeclRefExpr>(unwrap_value_wrappers(base))) {
                                    if (const auto* bv = dyn_cast<VarDecl>(ref->getDecl())) {
                                        if (auto pit = out.ptr_fields.find(bv);
                                            pit != out.ptr_fields.end())
                                            target_field = pit->second;
                                    }
                                }
                            }
                            if (target_field) {
                                const QualType ft = target_field->getType();
                                if (!ft.isNull() && !ft->isIncompleteType() &&
                                    !ft->isDependentType()) {
                                    const int64_t fbytes =
                                        context.getTypeSizeInChars(ft).getQuantity();
                                    if (fbytes > 0 &&
                                        total_bytes >= static_cast<uint64_t>(fbytes)) {
                                        edge_out.fields.insert(target_field->getCanonicalDecl());
                                    }
                                }
                            }
                        }
                    }
                    auto [it, fresh] = incoming.try_emplace(next, edge_out);
                    if (fresh || it->second.intersect_from(edge_out)) work.push_back(next);
                }
            }
        }
        if (steps >= max_steps) return false;
        auto exit_it = incoming.find(&graph->getExit());
        if (exit_it == incoming.end()) return false;
        if (exit_it->second.whole) return true;
        if (rec_def->getNumBases() > 0) return false;
        bool has_field = false;
        for (const auto* field : rec_def->fields()) {
            if (field->isUnnamedBitField()) continue;
            has_field = true;
            if (!exit_it->second.fields.count(field->getCanonicalDecl())) return false;
        }
        return has_field;
    }

    bool record_has_wiping_dtor(const CXXRecordDecl* rec, unsigned depth = 0) const {
        if (!rec || depth > 16) return false;
        const auto* def = rec->getDefinition();
        if (!def) return is_safecpp_record(rec, "secret_buffer");
        if (is_safecpp_record(def, "secret_buffer")) return true;
        const CXXDestructorDecl* dtor = def->getDestructor();
        if (dtor && dtor->isDeleted()) return false;
        if (def->hasUserDeclaredDestructor() && dtor) {
            const FunctionDecl* dtor_def = nullptr;
            if (dtor->hasBody(dtor_def) && dtor_def) {
                llvm::SmallPtrSet<const FunctionDecl*, 8> seen;
                seen.insert(dtor_def);
                if (method_unconditionally_wipes_object(def, dtor_def, seen, 0)) return true;
            } else if (!dtor->isDefaulted() && has_annot(dtor, "safecpp.secure_zero")) {
                return true;
            }
        }
        if (def->isUnion()) return false;
        bool has_subobject = false;
        for (const auto& base : def->bases()) {
            has_subobject = true;
            const QualType bty = base.getType();
            if (bty.isNull() || bty->isDependentType() || bty->isIncompleteType()) return false;
            if (!record_has_wiping_dtor(bty->getAsCXXRecordDecl(), depth + 1)) return false;
        }
        for (const auto* field : def->fields()) {
            if (field->isUnnamedBitField()) continue;
            has_subobject = true;
            const QualType fty = field->getType();
            if (fty.isNull() || fty->isReferenceType() || fty->isPointerType() ||
                fty->isDependentType() || fty->isIncompleteType())
                return false;
            const QualType elem_ty = context.getBaseElementType(fty);
            if (!elem_ty->isRecordType()) return false;
            if (!record_has_wiping_dtor(elem_ty->getAsCXXRecordDecl(), depth + 1)) return false;
        }
        return has_subobject;
    }

    bool is_rule_d_tracked_local(const VarDecl* var) const {
        if (!var || !current_fn || var->getDeclContext() != current_fn ||
            !var->hasLocalStorage() || isa<ParmVarDecl>(var) || var->isStaticLocal())
            return false;
        const QualType type = var->getType();
        if (type.isNull() || type->isReferenceType() || type->isPointerType() ||
            type->isDependentType() || type->isIncompleteType())
            return false;
        if (!type->isArrayType() && !type->isRecordType()) return false;
        if (!is_intrinsically_sensitive_decl(var)) return false;
        const QualType elem_type = context.getBaseElementType(type);
        if (is_non_owning_sensitive_wrapper(elem_type)) return false;
        if (record_has_wiping_dtor(elem_type->getAsCXXRecordDecl())) return false;
        return true;
    }

    static bool is_null_ptr_expr(const Expr* expr) {
        expr = unwrap_value_wrappers(expr);
        if (!expr) return false;
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr))
            return is_null_ptr_expr(cast->getSubExpr());
        if (isa<CXXNullPtrLiteralExpr, GNUNullExpr>(expr)) return true;
        if (const auto* il = dyn_cast<IntegerLiteral>(expr)) return il->getValue() == 0;
        return false;
    }

    static bool is_ptr_null_comparison(const BinaryOperator* bin) {
        if (!bin) return false;
        const auto op = bin->getOpcode();
        if (op != BO_EQ && op != BO_NE) return false;
        const Expr* lhs = bin->getLHS();
        const Expr* rhs = bin->getRHS();
        return (lhs->getType()->isPointerType() && is_null_ptr_expr(rhs)) ||
               (rhs->getType()->isPointerType() && is_null_ptr_expr(lhs));
    }

    bool is_zero_constant_expr(const Expr* expr) const {
        if (!expr || expr->isTypeDependent() || expr->isValueDependent()) return false;
        expr = unwrap_value_wrappers(expr);
        while (const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(expr)) {
            if (!cast->getType()->isIntegralOrEnumerationType()) return false;
            expr = unwrap_value_wrappers(cast->getSubExpr());
        }
        if (!expr) return false;
        if (const auto val = expr->getIntegerConstantExpr(context)) return val->isZero();
        if (const auto* cl = dyn_cast<CharacterLiteral>(expr)) return cl->getValue() == 0;
        if (const auto* bl = dyn_cast<CXXBoolLiteralExpr>(expr)) return !bl->getValue();
        return false;
    }

    bool record_default_ctor_is_zero_init(const CXXRecordDecl* rec, unsigned depth) const {
        if (!rec || depth > 12) return false;
        const auto* def = rec->getDefinition();
        if (!def) return false;
        for (const auto* ctor : def->ctors()) {
            if (!ctor->isDefaultConstructor()) continue;
            if (ctor->isDeleted()) return false;
            if (!ctor->isTrivial() && !ctor->isDefaulted()) return false;
            for (const auto* param : ctor->parameters()) {
                if (param->hasDefaultArg() &&
                    !is_zero_or_empty_init(param->getDefaultArg(), depth + 1))
                    return false;
            }
            break;
        }
        for (const auto& base : def->bases()) {
            const QualType bty = base.getType();
            if (bty.isNull() || bty->isDependentType() || bty->isIncompleteType()) return false;
            if (!record_default_ctor_is_zero_init(bty->getAsCXXRecordDecl(), depth + 1))
                return false;
        }
        for (const auto* field : def->fields()) {
            if (field->isUnnamedBitField()) continue;
            if (field->hasInClassInitializer()) {
                if (!is_zero_or_empty_init(field->getInClassInitializer(), depth + 1))
                    return false;
            } else {
                const QualType fty = field->getType();
                if (fty.isNull() || fty->isDependentType() || fty->isIncompleteType() ||
                    fty->isReferenceType())
                    return false;
                const QualType elem_ty = context.getBaseElementType(fty);
                if (elem_ty->isRecordType() &&
                    !record_default_ctor_is_zero_init(elem_ty->getAsCXXRecordDecl(), depth + 1))
                    return false;
            }
        }
        return true;
    }

    bool is_zero_or_empty_init(const Expr* expr, unsigned depth = 0) const {
        if (!expr || depth > 12) return false;
        expr = unwrap_value_wrappers(expr);
        if (!expr) return false;
        if (const auto* def_init = dyn_cast<CXXDefaultInitExpr>(expr))
            return is_zero_or_empty_init(def_init->getExpr(), depth + 1);
        if (const auto* def_arg = dyn_cast<CXXDefaultArgExpr>(expr))
            return is_zero_or_empty_init(def_arg->getExpr(), depth + 1);
        if (isa<ImplicitValueInitExpr, CXXNullPtrLiteralExpr, GNUNullExpr>(expr)) return true;
        if (is_zero_constant_expr(expr)) return true;
        if (const auto* list = dyn_cast<InitListExpr>(expr)) {
            const InitListExpr* sem = list->isSemanticForm() ? list : list->getSemanticForm();
            const InitListExpr* target = sem ? sem : list;
            for (const Expr* init : target->inits()) {
                if (!is_zero_or_empty_init(init, depth + 1)) return false;
            }
            if (const Expr* filler = target->getArrayFiller()) {
                if (!is_zero_or_empty_init(filler, depth + 1)) return false;
            }
            if (const auto* rec = target->getType()->getAsCXXRecordDecl();
                rec && rec->getDefinition()) {
                const auto* def = rec->getDefinition();
                unsigned idx = 0;
                for (const auto& base : def->bases()) {
                    if (idx < target->getNumInits()) {
                        ++idx;
                        continue;
                    }
                    const QualType bty = base.getType();
                    if (bty.isNull() || bty->isDependentType() || bty->isIncompleteType() ||
                        !record_default_ctor_is_zero_init(bty->getAsCXXRecordDecl(), depth + 1))
                        return false;
                }
                if (!def->isUnion()) {
                    for (const auto* field : def->fields()) {
                        if (field->isUnnamedBitField()) continue;
                        if (idx < target->getNumInits()) {
                            ++idx;
                            continue;
                        }
                        if (field->hasInClassInitializer()) {
                            if (!is_zero_or_empty_init(field->getInClassInitializer(), depth + 1))
                                return false;
                        } else {
                            const QualType fty = field->getType();
                            if (fty.isNull() || fty->isDependentType() || fty->isIncompleteType() ||
                                fty->isReferenceType())
                                return false;
                            const QualType elem_ty = context.getBaseElementType(fty);
                            if (elem_ty->isRecordType() &&
                                !record_default_ctor_is_zero_init(elem_ty->getAsCXXRecordDecl(),
                                                                   depth + 1))
                                return false;
                        }
                    }
                }
            }
            return true;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const auto* cd = ctor->getConstructor();
            if (!cd || !cd->isDefaultConstructor()) return false;
            if (!cd->isTrivial() && !cd->isDefaulted()) return false;
            for (const Expr* arg : ctor->arguments()) {
                if (!is_zero_or_empty_init(arg, depth + 1)) return false;
            }
            return record_default_ctor_is_zero_init(cd->getParent(), depth + 1);
        }
        return false;
    }

    static const Expr* unwrap_value_wrappers(const Expr* expr) {
        while (expr) {
            expr = expr->IgnoreParenImpCasts();
            if (const auto* cleanups = dyn_cast<ExprWithCleanups>(expr))
                expr = cleanups->getSubExpr();
            else if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(expr))
                expr = bind->getSubExpr();
            else if (const auto* mat = dyn_cast<MaterializeTemporaryExpr>(expr))
                expr = mat->getSubExpr();
            else if (const auto* init_list = dyn_cast<CXXStdInitializerListExpr>(expr))
                expr = init_list->getSubExpr();
            else if (const auto* constant = dyn_cast<ConstantExpr>(expr))
                expr = constant->getSubExpr();
            else if (const auto* subst = dyn_cast<SubstNonTypeTemplateParmExpr>(expr))
                expr = subst->getReplacement();
            else if (const auto* choose = dyn_cast<ChooseExpr>(expr);
                     choose && !choose->isConditionDependent())
                expr = choose->getChosenSubExpr();
            else if (const auto* generic = dyn_cast<GenericSelectionExpr>(expr);
                     generic && !generic->isResultDependent())
                expr = generic->getResultExpr();
            else if (const auto* rw = dyn_cast<CXXRewrittenBinaryOperator>(expr))
                expr = rw->getSemanticForm();
            else
                break;
        }
        return expr;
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

    static bool is_non_temp_lvalue_init(const Expr* init) {
        if (!init) return false;
        init = init->IgnoreParenImpCasts();
        if (!init || !init->isLValue()) return false;
        const Expr* base = init;
        for (unsigned step = 0; base && step < 16; ++step) {
            base = base->IgnoreParenImpCasts();
            if (isa<ExprWithCleanups, MaterializeTemporaryExpr, CXXBindTemporaryExpr>(base))
                return false;
            if (const auto* mem = dyn_cast<MemberExpr>(base)) {
                if (mem->isArrow()) break;
                base = mem->getBase();
            } else if (const auto* sub = dyn_cast<ArraySubscriptExpr>(base)) {
                base = sub->getBase();
            } else {
                break;
            }
        }
        return true;
    }

    static const Expr* local_ref_target_expr(const VarDecl* var, unsigned depth = 0) {
        if (!var || depth > 16 || !var->getType()->isReferenceType() || !var->hasLocalStorage() ||
            !var->hasInit())
            return nullptr;
        const Expr* init = var->getInit()->IgnoreParenImpCasts();
        if (!is_non_temp_lvalue_init(init)) return nullptr;
        // Follow direct variable/dot-member references (not pointer-indirected lvalues).
        const Expr* cur = init;
        for (unsigned step = 0; cur && step < 16; ++step) {
            cur = cur->IgnoreParenImpCasts();
            if (const auto* mem = dyn_cast<MemberExpr>(cur)) {
                if (mem->isArrow() && !isa<CXXThisExpr>(mem->getBase()->IgnoreParenImpCasts()))
                    return nullptr;
                cur = mem->getBase();
                continue;
            }
            if (const auto* ref = dyn_cast<DeclRefExpr>(cur)) {
                if (const auto* v = dyn_cast<VarDecl>(ref->getDecl()); v) return init;
            }
            if (isa<CXXThisExpr>(cur)) return init;
            return nullptr;
        }
        return nullptr;
    }

    static bool member_path(const Expr* expr, FieldPath& out, unsigned depth = 0,
                            bool* out_crossed_array = nullptr) {
        if (out_crossed_array) *out_crossed_array = false;
        if (!expr || depth > 16) return false;
        std::vector<const FieldDecl*> reversed;
        const Expr* cur = expr->IgnoreParenImpCasts();
        for (unsigned step = 0; cur && step < 16; ++step) {
            if (const auto* mem = dyn_cast<MemberExpr>(cur)) {
                if (reversed.size() >= 16) return false;
                const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl());
                if (!field) return false;
                const Expr* base = mem->getBase()->IgnoreParenImpCasts();
                if (mem->isArrow() && !isa<CXXThisExpr>(base)) {
                    if (out_crossed_array && base->getType()->isArrayType()) {
                        *out_crossed_array = true;
                        reversed.push_back(field->getCanonicalDecl());
                        cur = base;
                        continue;
                    }
                    return false;
                }
                reversed.push_back(field->getCanonicalDecl());
                cur = base;
                continue;
            }
            if (out_crossed_array) {
                if (const auto* sub = dyn_cast<ArraySubscriptExpr>(cur)) {
                    const Expr* base = sub->getBase()->IgnoreParenImpCasts();
                    if (base->getType()->isArrayType()) {
                        *out_crossed_array = true;
                        cur = base;
                        continue;
                    }
                    return false;
                }
                if (const auto* uop = dyn_cast<UnaryOperator>(cur);
                    uop && uop->getOpcode() == UO_Deref) {
                    const Expr* base = uop->getSubExpr()->IgnoreParenImpCasts();
                    if (base->getType()->isArrayType()) {
                        *out_crossed_array = true;
                        cur = base;
                        continue;
                    }
                    return false;
                }
            }
            if (const auto* ref = dyn_cast<DeclRefExpr>(cur)) {
                if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                    if (const Expr* target = local_ref_target_expr(var, depth + 1)) {
                        cur = target->IgnoreParenImpCasts();
                        continue;
                    }
                }
            }
            break;
        }
        if (reversed.empty() && !(out_crossed_array && *out_crossed_array)) return false;
        if (isa<CXXThisExpr>(cur)) {
            if (reversed.empty()) return false;
            out.first = nullptr;
            out.second.assign(reversed.rbegin(), reversed.rend());
            return true;
        }
        const auto* var = direct_var(cur);
        if (!var) return false;
        out.first = var;
        out.second.assign(reversed.rbegin(), reversed.rend());
        return true;
    }

    bool resolve_ref_field_targets(const FieldPath& path, const CryptoState& state,
                                   std::set<WriteTarget>& out, bool& out_uncertain,
                                   unsigned depth = 0) const {
        if (depth > 8 || path.second.empty()) return false;
        for (size_t k = 1; k <= path.second.size(); ++k) {
            if (!path.second[k - 1]->getType()->isReferenceType()) continue;
            FieldPath prefix{path.first, {path.second.begin(), path.second.begin() + k}};
            auto rit = state.ref_field_targets.find(prefix);
            if (rit == state.ref_field_targets.end() || rit->second.empty()) continue;
            const bool ref_unc =
                state.ref_field_unknown.count(prefix) != 0 || rit->second.size() > 1;
            if (ref_unc) out_uncertain = true;
            if (k == path.second.size()) {
                out.insert(rit->second.begin(), rit->second.end());
                return true;
            }
            for (const WriteTarget& base : rit->second) {
                if (base.is_weak || base.via_indirection) out_uncertain = true;
                FieldPath combined = base.is_field ? base.field : FieldPath{base.var, {}};
                if (!combined.first && combined.second.empty()) {
                    out_uncertain = true;
                    continue;
                }
                combined.second.insert(combined.second.end(), path.second.begin() + k,
                                       path.second.end());
                if (!resolve_ref_field_targets(combined, state, out, out_uncertain, depth + 1)) {
                    WriteTarget wt;
                    wt.field = std::move(combined);
                    wt.var = nullptr;
                    wt.is_field = true;
                    wt.is_weak = base.is_weak;
                    wt.via_indirection = base.via_indirection;
                    out.insert(std::move(wt));
                }
            }
            return !out.empty();
        }
        return false;
    }

    bool resolve_indirect_member_paths(const MemberExpr* mem, const CryptoState& state,
                                       std::vector<FieldPath>& out_paths, bool& out_uncertain,
                                       unsigned depth = 0) const {
        if (!mem || depth > 8) return false;
        std::vector<const FieldDecl*> reversed_fields;
        const Expr* cur = mem;
        while (cur && reversed_fields.size() < 16) {
            if (const auto* m = dyn_cast<MemberExpr>(cur)) {
                const auto* f = dyn_cast<FieldDecl>(m->getMemberDecl());
                if (!f) break;
                const Expr* base = unwrap_value_wrappers(m->getBase());
                if (m->isArrow()) {
                    if (base && !isa<CXXThisExpr>(base->IgnoreParenImpCasts()) &&
                        base->getType()->isArrayType()) {
                        reversed_fields.push_back(f->getCanonicalDecl());
                        cur = base;
                        continue;
                    }
                    break;
                }
                reversed_fields.push_back(f->getCanonicalDecl());
                cur = base;
                continue;
            }
            if (const auto* sub = dyn_cast<ArraySubscriptExpr>(cur)) {
                const Expr* base = unwrap_value_wrappers(sub->getBase());
                if (base && base->getType()->isArrayType()) {
                    out_uncertain = true;
                    cur = base;
                    continue;
                }
                break;
            }
            break;
        }
        const Expr* ptr_base = nullptr;
        if (const auto* arrow = dyn_cast_or_null<MemberExpr>(cur);
            arrow && arrow->isArrow() &&
            !isa<CXXThisExpr>(arrow->getBase()->IgnoreParenImpCasts())) {
            if (const auto* f = dyn_cast<FieldDecl>(arrow->getMemberDecl())) {
                reversed_fields.push_back(f->getCanonicalDecl());
                ptr_base = arrow->getBase();
            }
        } else if (const auto* uop = dyn_cast_or_null<UnaryOperator>(cur);
                   uop && uop->getOpcode() == UO_Deref) {
            ptr_base = uop->getSubExpr();
        } else if (const auto* sub = dyn_cast_or_null<ArraySubscriptExpr>(cur)) {
            out_uncertain = true;
            ptr_base = sub->getBase();
        }
        if (!ptr_base || reversed_fields.empty()) return false;
        std::vector<const FieldDecl*> tail(reversed_fields.rbegin(), reversed_fields.rend());
        std::set<WriteTarget> ptr_targets;
        const bool base_ok =
            collect_pointer_expr_targets(ptr_base, state, ptr_targets, depth + 1);
        if (!base_ok || ptr_targets.size() != 1) out_uncertain = true;
        for (const WriteTarget& t : ptr_targets) {
            if (t.is_weak || t.via_indirection) out_uncertain = true;
            FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
            if (!fp.first && fp.second.empty()) {
                out_uncertain = true;
                continue;
            }
            fp.second.insert(fp.second.end(), tail.begin(), tail.end());
            out_paths.push_back(std::move(fp));
        }
        return !out_paths.empty();
    }

    const FieldDecl* resolve_data_member_ptr_field(const Expr* expr, unsigned depth = 0) const {
        if (!expr || depth > 12) return nullptr;
        expr = unwrap_value_wrappers(expr);
        while (const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(expr)) {
            const auto ck = cast->getCastKind();
            if (ck != CK_NoOp && ck != CK_DerivedToBaseMemberPointer &&
                ck != CK_BaseToDerivedMemberPointer)
                break;
            expr = unwrap_value_wrappers(cast->getSubExpr());
        }
        if (!expr) return nullptr;
        if (const auto* uop = dyn_cast<UnaryOperator>(expr); uop && uop->getOpcode() == UO_AddrOf) {
            const Expr* sub = uop->getSubExpr()->IgnoreParenImpCasts();
            if (const auto* ref = dyn_cast<DeclRefExpr>(sub)) {
                if (const auto* field = dyn_cast<FieldDecl>(ref->getDecl()))
                    return field->getCanonicalDecl();
            }
            return nullptr;
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                if (var->getType()->isReferenceType()) {
                    if (const Expr* target = local_ref_target_expr(var, depth + 1))
                        return resolve_data_member_ptr_field(target, depth + 1);
                    return nullptr;
                }
                if ((var->getType().isConstQualified() || var->isConstexpr()) && var->hasInit())
                    return resolve_data_member_ptr_field(var->getInit(), depth + 1);
            }
        }
        return nullptr;
    }

    void collect_compatible_ptr_fields(QualType rec_ty, QualType member_ptr_ty,
                                       llvm::SmallVectorImpl<const FieldDecl*>& out,
                                       unsigned depth = 0) const {
        if (depth > 8 || rec_ty.isNull() || member_ptr_ty.isNull()) return;
        const auto* rec = rec_ty->getAsCXXRecordDecl();
        const auto* def = rec ? rec->getDefinition() : nullptr;
        if (!def) return;
        const bool member_const_pointee = member_ptr_ty->isPointerType() &&
                                          member_ptr_ty->getPointeeType().isConstQualified();
        for (const auto& base : def->bases())
            collect_compatible_ptr_fields(base.getType(), member_ptr_ty, out, depth + 1);
        for (const auto* f : def->fields()) {
            if (f->isUnnamedBitField() || f->getType()->isReferenceType()) continue;
            const QualType fty = f->getType().getNonReferenceType();
            if (fty->isPointerType() && !fty->isFunctionPointerType() &&
                (member_const_pointee || !fty->getPointeeType().isConstQualified())) {
                out.push_back(f->getCanonicalDecl());
            }
        }
    }

    bool collect_write_targets(const Expr* expr, const CryptoState& state,
                               llvm::SmallVectorImpl<WriteTarget>& out, unsigned depth = 0,
                               bool* all_resolved = nullptr) const {
        if (!expr || depth > 16) {
            if (all_resolved) *all_resolved = false;
            return false;
        }
        expr = expr->IgnoreParenImpCasts();
        if (const auto* default_arg = dyn_cast<CXXDefaultArgExpr>(expr))
            return collect_write_targets(default_arg->getExpr(), state, out, depth + 1,
                                         all_resolved);
        if (const auto* default_init = dyn_cast<CXXDefaultInitExpr>(expr))
            return collect_write_targets(default_init->getExpr(), state, out, depth + 1,
                                         all_resolved);
        if (const auto* generic = dyn_cast<GenericSelectionExpr>(expr)) {
            if (generic->isResultDependent()) {
                if (all_resolved) *all_resolved = false;
                return false;
            }
            return collect_write_targets(generic->getResultExpr(), state, out, depth + 1,
                                         all_resolved);
        }
        if (const auto* choose = dyn_cast<ChooseExpr>(expr)) {
            if (choose->isConditionDependent()) {
                if (all_resolved) *all_resolved = false;
                return false;
            }
            return collect_write_targets(choose->getChosenSubExpr(), state, out, depth + 1,
                                         all_resolved);
        }
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr)) {
            const CastKind ck = cast->getCastKind();
            if (ck == CK_NoOp) {
                return collect_write_targets(cast->getSubExpr(), state, out, depth + 1,
                                             all_resolved);
            }
            if (ck == CK_LValueBitCast) {
                const size_t before = out.size();
                const bool ok = collect_write_targets(cast->getSubExpr(), state, out, depth + 1,
                                                      all_resolved);
                if (all_resolved) *all_resolved = false;
                for (size_t i = before; i < out.size(); ++i) {
                    out[i].is_weak = true;
                    out[i].via_indirection = true;
                }
                return ok;
            }
        }
        if (const auto* call = dyn_cast<CallExpr>(expr); call && call->getNumArgs() == 1) {
            if (const auto* callee = call->getDirectCallee();
                callee && callee->getIdentifier() && is_in_std_or_ranges(callee) &&
                (callee->getName() == "move" || callee->getName() == "forward")) {
                return collect_write_targets(call->getArg(0), state, out, depth + 1, all_resolved);
            }
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            const size_t before = out.size();
            collect_write_targets(bcond->getCommon(), state, out, depth + 1, all_resolved);
            collect_write_targets(bcond->getFalseExpr(), state, out, depth + 1, all_resolved);
            for (size_t i = before; i < out.size(); ++i) out[i].is_weak = true;
            return out.size() > before;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            const size_t before = out.size();
            collect_write_targets(cond->getTrueExpr(), state, out, depth + 1, all_resolved);
            collect_write_targets(cond->getFalseExpr(), state, out, depth + 1, all_resolved);
            for (size_t i = before; i < out.size(); ++i) out[i].is_weak = true;
            return out.size() > before;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr);
            bin && bin->getOpcode() == BO_Comma) {
            return collect_write_targets(bin->getRHS(), state, out, depth + 1, all_resolved);
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr);
            bin && bin->isAssignmentOp() && bin->isGLValue()) {
            // Built-in assignment expressions are lvalues in C++. If used as the
            // destination of a further assignment, their storage is the storage
            // named by the inner assignment's left operand.
            return collect_write_targets(bin->getLHS(), state, out, depth + 1, all_resolved);
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(expr);
            uop && uop->isIncrementDecrementOp() && uop->isGLValue()) {
            // Built-in prefix increment/decrement expressions are lvalues naming
            // the operand's storage, so an assignment to the expression writes it.
            return collect_write_targets(uop->getSubExpr(), state, out, depth + 1,
                                         all_resolved);
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(expr);
            uop && (uop->getOpcode() == UO_Real || uop->getOpcode() == UO_Imag)) {
            const size_t before = out.size();
            collect_write_targets(uop->getSubExpr(), state, out, depth + 1, all_resolved);
            // A GNU complex component write changes only part of the object.
            for (size_t i = before; i < out.size(); ++i) out[i].is_weak = true;
            return out.size() > before;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr);
            bin && (bin->getOpcode() == BO_PtrMemD || bin->getOpcode() == BO_PtrMemI) &&
            !bin->getType()->isSpecificBuiltinType(BuiltinType::BoundMember)) {
            const FieldDecl* field = resolve_data_member_ptr_field(bin->getRHS(), depth + 1);
            const size_t before = out.size();
            if (bin->getOpcode() == BO_PtrMemD) {
                if (const auto* uop = dyn_cast<UnaryOperator>(bin->getLHS()->IgnoreParenImpCasts());
                    uop && uop->getOpcode() == UO_Deref &&
                    isa<CXXThisExpr>(uop->getSubExpr()->IgnoreParenImpCasts())) {
                    out.push_back({{nullptr, {}}, nullptr, true, false, false});
                } else {
                    bool base_all = true;
                    collect_write_targets(bin->getLHS(), state, out, depth + 1, &base_all);
                    if (!base_all && all_resolved) *all_resolved = false;
                }
            } else {
                if (isa<CXXThisExpr>(bin->getLHS()->IgnoreParenImpCasts())) {
                    out.push_back({{nullptr, {}}, nullptr, true, false, false});
                } else {
                    std::set<WriteTarget> ptr_targets;
                    const bool ptr_ok =
                        collect_pointer_expr_targets(bin->getLHS(), state, ptr_targets, depth + 1);
                    if (!ptr_ok && all_resolved) *all_resolved = false;
                    for (WriteTarget t : ptr_targets) {
                        t.is_weak = true;
                        t.via_indirection = true;
                        out.push_back(std::move(t));
                    }
                }
            }
            if (field) {
                for (size_t i = before; i < out.size(); ++i) {
                    if (out[i].is_field) {
                        out[i].field.second.push_back(field);
                    } else if (out[i].var) {
                        out[i].field = {out[i].var, {field}};
                        out[i].var = nullptr;
                        out[i].is_field = true;
                    }
                }
            } else {
                if (all_resolved) *all_resolved = false;
                for (size_t i = before; i < out.size(); ++i) {
                    out[i].is_weak = true;
                    out[i].via_indirection = true;
                }
            }
            return out.size() > before;
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* bd = dyn_cast<BindingDecl>(ref->getDecl())) {
                if (const Expr* binding = bd->getBinding())
                    return collect_write_targets(binding, state, out, depth + 1, all_resolved);
                if (all_resolved) *all_resolved = false;
                return false;
            }
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                const auto* canonical = canonical_local_var(var);
                if (canonical && canonical != var && !state.ref_targets.count(canonical) &&
                    !state.ref_unknown.count(canonical)) {
                    out.push_back({{}, canonical, false, false, false});
                    return true;
                }
                if (const Expr* target = local_ref_target_expr(var, depth + 1))
                    return collect_write_targets(target, state, out, depth + 1, all_resolved);
                if (var->getType()->isReferenceType() && var->hasLocalStorage()) {
                    const size_t before = out.size();
                    if (auto it = state.ref_targets.find(var); it != state.ref_targets.end()) {
                        for (WriteTarget t : it->second) {
                            t.is_weak = true;
                            out.push_back(std::move(t));
                        }
                    }
                    if (state.ref_unknown.count(var) != 0 || out.size() == before) {
                        if (all_resolved) *all_resolved = false;
                        out.push_back({{}, var, false, true, true});
                    }
                    return out.size() > before;
                }
                out.push_back({{}, canonical ? canonical : var, false, false, false});
                return true;
            }
        }
        if (const auto* element = dyn_cast<ExtVectorElementExpr>(expr)) {
            const size_t before = out.size();
            collect_write_targets(element->getBase(), state, out, depth + 1, all_resolved);
            // A component or swizzle write may update only part of the vector.
            for (size_t i = before; i < out.size(); ++i) out[i].is_weak = true;
            return out.size() > before;
        }
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr)) {
            if (const Expr* base = sub->getBase()->IgnoreParenImpCasts();
                base->getType()->isArrayType()) {
                if (all_resolved) *all_resolved = false;
                const size_t fb = out.size();
                collect_write_targets(base, state, out, depth + 1);
                for (size_t i = fb; i < out.size(); ++i) {
                    out[i].is_weak = true;
                    out[i].via_indirection = true;
                }
                return out.size() > fb;
            }
            const size_t before = out.size();
            std::set<WriteTarget> ptr_targets;
            const bool ptr_ok =
                collect_pointer_expr_targets(sub->getBase(), state, ptr_targets, depth + 1);
            for (WriteTarget t : ptr_targets) {
                t.is_weak = true;
                t.via_indirection = true;
                out.push_back(std::move(t));
            }
            if (ptr_ok && out.size() > before) return true;
            if (all_resolved) *all_resolved = false;
            const size_t fb = out.size();
            collect_write_targets(sub->getBase(), state, out, depth + 1);
            for (size_t i = fb; i < out.size(); ++i) {
                out[i].is_weak = true;
                out[i].via_indirection = true;
            }
            return out.size() > before;
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(expr); uop && uop->getOpcode() == UO_Deref) {
            const size_t before = out.size();
            std::set<WriteTarget> ptr_targets;
            const bool ptr_ok =
                collect_pointer_expr_targets(uop->getSubExpr(), state, ptr_targets, depth + 1);
            for (WriteTarget t : ptr_targets) {
                t.is_weak = true;
                out.push_back(std::move(t));
            }
            if (ptr_ok && out.size() > before) return true;
            if (all_resolved) *all_resolved = false;
            return out.size() > before;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
            FieldPath path;
            bool crossed_array = false;
            if (member_path(mem, path, depth + 1, &crossed_array)) {
                std::set<WriteTarget> resolved;
                bool uncertain = crossed_array;
                if (resolve_ref_field_targets(path, state, resolved, uncertain)) {
                    if (uncertain && all_resolved) *all_resolved = false;
                    for (WriteTarget t : resolved) {
                        if (uncertain) {
                            t.is_weak = true;
                            t.via_indirection = true;
                        }
                        out.push_back(std::move(t));
                    }
                    return true;
                }
                out.push_back({std::move(path), nullptr, true, crossed_array, crossed_array});
                return true;
            }
            std::vector<FieldPath> base_paths;
            bool uncertain = true;
            if (depth <= 8 &&
                resolve_indirect_member_paths(mem, state, base_paths, uncertain, depth + 1)) {
                const size_t before = out.size();
                for (const FieldPath& fp : base_paths) {
                    std::set<WriteTarget> resolved;
                    bool ref_unc = uncertain;
                    if (resolve_ref_field_targets(fp, state, resolved, ref_unc)) {
                        for (WriteTarget t : resolved) {
                            t.is_weak = true;
                            t.via_indirection = true;
                            out.push_back(std::move(t));
                        }
                    } else {
                        out.push_back({fp, nullptr, true, true, true});
                    }
                }
                if (all_resolved) *all_resolved = false;
                return out.size() > before;
            }
            if (mem->isArrow() && !isa<CXXThisExpr>(mem->getBase()->IgnoreParenImpCasts())) {
                const size_t before = out.size();
                std::set<WriteTarget> ptr_targets;
                const bool ptr_ok =
                    collect_pointer_expr_targets(mem->getBase(), state, ptr_targets, depth + 1);
                for (WriteTarget t : ptr_targets) {
                    t.is_weak = true;
                    t.via_indirection = true;
                    out.push_back(std::move(t));
                }
                if (ptr_ok && out.size() > before) return true;
                if (all_resolved) *all_resolved = false;
                return out.size() > before;
            }
            const size_t before = out.size();
            collect_write_targets(mem->getBase(), state, out, depth + 1, all_resolved);
            for (size_t i = before; i < out.size(); ++i) {
                out[i].is_weak = true;
                out[i].via_indirection = true;
            }
            return out.size() > before;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr); call && call->isGLValue() && depth <= 8) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (!callee || (!has_annot(callee, "safecpp.redacted") &&
                            !is_secure_zero_name(callee) && !is_ct_verdict_callee(callee))) {
                CallArgTargets arg_targets;
                if (const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
                    method && method->getParent() && method->getParent()->isLambda()) {
                    if (auto lit = lambda_return_targets.find(method->getParent());
                        lit != lambda_return_targets.end()) {
                        arg_targets.all_ref.insert(lit->second.ref_targets.begin(),
                                                   lit->second.ref_targets.end());
                        arg_targets.mut_ref.insert(lit->second.mut_ref_targets.begin(),
                                                   lit->second.mut_ref_targets.end());
                    }
                }
                const llvm::ArrayRef<const Expr*> args(call->getArgs(), call->getNumArgs());
                collect_call_arg_ptr_targets(args, callee, state, arg_targets, depth + 1);
                if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                    const Expr* obj = mcall->getImplicitObjectArgument();
                    if (obj) {
                        std::set<WriteTarget> recv_mut;
                        collect_receiver_mutable_targets(obj, state, recv_mut, depth + 1);
                        arg_targets.mut_ref.insert(recv_mut.begin(), recv_mut.end());
                        arg_targets.all_ref.insert(recv_mut.begin(), recv_mut.end());
                        llvm::SmallVector<WriteTarget, 4> obj_wt;
                        collect_write_targets(obj, state, obj_wt, depth + 1);
                        arg_targets.all_ref.insert(obj_wt.begin(), obj_wt.end());
                        const QualType obj_ty = obj->getType().getNonReferenceType();
                        if (!obj_ty.isConstQualified() &&
                            !(obj_ty->isPointerType() &&
                              obj_ty->getPointeeType().isConstQualified())) {
                            arg_targets.mut_ref.insert(obj_wt.begin(), obj_wt.end());
                        }
                    }
                }
                const bool is_const_ref = call->getType().isConstQualified();
                const auto& ref_set = is_const_ref ? arg_targets.all_ref : arg_targets.mut_ref;
                const auto& ptr_set = is_const_ref ? arg_targets.all_ptr : arg_targets.mut_ptr;
                const size_t before = out.size();
                for (WriteTarget t : ref_set) {
                    t.is_weak = true;
                    t.via_indirection = true;
                    out.push_back(std::move(t));
                }
                for (WriteTarget t : ptr_set) {
                    t.is_weak = true;
                    t.via_indirection = true;
                    out.push_back(std::move(t));
                }
                if (all_resolved) *all_resolved = false;
                return out.size() > before;
            }
        }
        if (all_resolved) *all_resolved = false;
        return false;
    }

    static bool is_const_zero_offset(const Expr* expr, ASTContext& ctx) {
        if (!expr || expr->isTypeDependent() || expr->isValueDependent()) return false;
        if (const auto val = expr->getIntegerConstantExpr(ctx)) return val->isZero();
        return false;
    }

    bool collect_pointer_expr_targets(const Expr* expr, const CryptoState& state,
                                      std::set<WriteTarget>& out, unsigned depth = 0) const {
        if (!expr || depth > 16) return false;
        expr = unwrap_value_wrappers(expr);
        if (!expr) return false;
        if (const auto* default_arg = dyn_cast<CXXDefaultArgExpr>(expr))
            return collect_pointer_expr_targets(default_arg->getExpr(), state, out, depth + 1);
        if (const auto* default_init = dyn_cast<CXXDefaultInitExpr>(expr))
            return collect_pointer_expr_targets(default_init->getExpr(), state, out, depth + 1);
        if (const auto* stmt_expr = dyn_cast<StmtExpr>(expr)) {
            const auto* body = dyn_cast<CompoundStmt>(stmt_expr->getSubStmt());
            const auto* value = body && !body->body_empty()
                                    ? dyn_cast<Expr>(body->body_back())
                                    : nullptr;
            return collect_pointer_expr_targets(value, state, out, depth + 1);
        }
        if (const auto* choose = dyn_cast<ChooseExpr>(expr)) {
            if (choose->isConditionDependent()) return false;
            return collect_pointer_expr_targets(choose->getChosenSubExpr(), state, out, depth + 1);
        }
        if (const auto* list = dyn_cast<InitListExpr>(expr);
            list && expr->getType()->isPointerType()) {
            const InitListExpr* sem = list->isSemanticForm() ? list : list->getSemanticForm();
            const InitListExpr* target = sem ? sem : list;
            if (target->getNumInits() != 1) return false;
            return collect_pointer_expr_targets(target->getInit(0), state, out, depth + 1);
        }
        if (const auto* literal = dyn_cast<CompoundLiteralExpr>(expr)) {
            const Expr* init = literal->getInitializer();
            if (const auto* list = dyn_cast_or_null<InitListExpr>(init)) {
                if (list->getNumInits() != 1) return false;
                init = list->getInit(0);
            }
            return collect_pointer_expr_targets(init, state, out, depth + 1);
        }
        if (is_null_ptr_expr(expr)) return true;
        if (const auto* ae = dyn_cast<AtomicExpr>(expr);
            ae && expr->getType()->isPointerType()) {
            const StringRef op = ae->getOpAsString();
            const bool is_val_load = op.ends_with("_load_n") || op == "__c11_atomic_load" ||
                                     op == "__opencl_atomic_load" ||
                                     op == "__hip_atomic_load";
            const bool is_val_exchange = op.ends_with("_exchange_n");
            if (!is_val_load && !is_val_exchange) return false;

            std::set<WriteTarget> source_slots;
            const bool slots_known =
                collect_pointer_expr_targets(ae->getPtr(), state, source_slots, depth + 1);
            bool all_known = slots_known && !source_slots.empty();
            for (const WriteTarget& slot : source_slots) {
                const FieldPath key = slot.is_field ? slot.field : FieldPath{slot.var, {}};
                if (!key.first && key.second.empty()) {
                    all_known = false;
                    continue;
                }
                if (auto it = state.ptr_targets.find(key);
                    it != state.ptr_targets.end() && !it->second.empty()) {
                    for (WriteTarget wt : it->second) {
                        wt.is_weak = true;
                        wt.via_indirection = true;
                        out.insert(std::move(wt));
                    }
                    if (state.ptr_unknown.count(key) != 0 || slot.is_weak || slot.via_indirection)
                        all_known = false;
                } else {
                    all_known = false;
                }
            }
            return all_known && !out.empty();
        }
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr))
            return collect_pointer_expr_targets(cast->getSubExpr(), state, out, depth + 1);
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            bool condition_value = false;
            if (constant_boolean_condition(bcond->getCond(), condition_value))
                return collect_pointer_expr_targets(
                    condition_value ? bcond->getCommon() : bcond->getFalseExpr(), state, out,
                    depth + 1);
            std::set<WriteTarget> common_out;
            std::set<WriteTarget> false_out;
            const bool common = collect_pointer_expr_targets(
                bcond->getCommon(), state, common_out, depth + 1);
            const bool other = collect_pointer_expr_targets(
                bcond->getFalseExpr(), state, false_out, depth + 1);
            for (WriteTarget wt : common_out) {
                wt.is_weak = true;
                out.insert(std::move(wt));
            }
            for (WriteTarget wt : false_out) {
                wt.is_weak = true;
                out.insert(std::move(wt));
            }
            return common && other;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            bool condition_value = false;
            if (constant_boolean_condition(cond->getCond(), condition_value))
                return collect_pointer_expr_targets(
                    condition_value ? cond->getTrueExpr() : cond->getFalseExpr(), state, out,
                    depth + 1);
            std::set<WriteTarget> t_out;
            std::set<WriteTarget> f_out;
            const bool t =
                collect_pointer_expr_targets(cond->getTrueExpr(), state, t_out, depth + 1);
            const bool f =
                collect_pointer_expr_targets(cond->getFalseExpr(), state, f_out, depth + 1);
            for (WriteTarget wt : t_out) {
                wt.is_weak = true;
                out.insert(std::move(wt));
            }
            for (WriteTarget wt : f_out) {
                wt.is_weak = true;
                out.insert(std::move(wt));
            }
            return t && f;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma || bin->getOpcode() == BO_Assign)
                return collect_pointer_expr_targets(bin->getRHS(), state, out, depth + 1);
            if ((bin->getOpcode() == BO_PtrMemD || bin->getOpcode() == BO_PtrMemI) &&
                bin->getType()->isPointerType()) {
                llvm::SmallVector<WriteTarget, 4> targets;
                bool all_resolved = true;
                if (!collect_write_targets(bin, state, targets, depth + 1, &all_resolved) ||
                    targets.empty())
                    return false;
                const bool field_known =
                    resolve_data_member_ptr_field(bin->getRHS(), depth + 1) != nullptr;
                bool all_ok = all_resolved && field_known && targets.size() == 1;
                for (const WriteTarget& t : targets) {
                    const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                    const bool is_this_root = t.is_field && !fp.first && fp.second.empty();
                    if (!fp.first && fp.second.empty() && !is_this_root) {
                        all_ok = false;
                        continue;
                    }
                    if (field_known) {
                        if (is_this_root || t.is_weak || t.via_indirection) all_ok = false;
                        if (is_this_root) continue;
                        if (auto it = state.ptr_targets.find(fp);
                            it != state.ptr_targets.end() && !it->second.empty()) {
                            for (WriteTarget wt : it->second) {
                                if (!all_ok) {
                                    wt.is_weak = true;
                                    wt.via_indirection = true;
                                }
                                out.insert(std::move(wt));
                            }
                            if (state.ptr_unknown.count(fp) != 0) all_ok = false;
                        } else {
                            all_ok = false;
                        }
                    } else {
                        all_ok = false;
                        for (auto it = state.ptr_targets.lower_bound({fp.first, {}});
                             it != state.ptr_targets.end() && it->first.first == fp.first; ++it) {
                            if (!CryptoState::is_prefix(fp.second, it->first.second)) continue;
                            for (WriteTarget wt : it->second) {
                                wt.is_weak = true;
                                wt.via_indirection = true;
                                out.insert(std::move(wt));
                            }
                        }
                    }
                }
                return all_ok && !out.empty();
            }
            if (bin->getOpcode() == BO_AddAssign || bin->getOpcode() == BO_SubAssign) {
                const Expr* lhs = bin->getLHS();
                if (!lhs->getType()->isPointerType()) return false;
                const bool zero_off = is_const_zero_offset(bin->getRHS(), context);
                std::set<WriteTarget> base_out;
                const bool ok = collect_pointer_expr_targets(lhs, state, base_out, depth + 1);
                for (WriteTarget wt : base_out) {
                    if (!zero_off) {
                        wt.is_weak = true;
                        wt.via_indirection = true;
                    }
                    out.insert(std::move(wt));
                }
                return zero_off && ok && !base_out.empty();
            }
            if (bin->getOpcode() == BO_Add || bin->getOpcode() == BO_Sub) {
                const Expr* ptr = bin->getLHS()->getType()->isPointerType()
                                      ? bin->getLHS()
                                      : (bin->getRHS()->getType()->isPointerType() ? bin->getRHS()
                                                                                   : nullptr);
                const Expr* off = (ptr == bin->getLHS()) ? bin->getRHS() : bin->getLHS();
                if (!ptr) return false;
                const bool zero_off = is_const_zero_offset(off, context);
                std::set<WriteTarget> base_out;
                const bool ok = collect_pointer_expr_targets(ptr, state, base_out, depth + 1);
                for (WriteTarget wt : base_out) {
                    if (!zero_off) {
                        wt.is_weak = true;
                        wt.via_indirection = true;
                    }
                    out.insert(std::move(wt));
                }
                return ok && !base_out.empty();
            }
            return false;
        }
        if (const Expr* addr_sub = safecpp_addr_of_operand(expr)) {
            const Expr* inner = addr_sub->IgnoreParenImpCasts();
            if (const auto* sub = dyn_cast<ArraySubscriptExpr>(inner)) {
                const bool zero_idx = is_const_zero_offset(sub->getIdx(), context);
                std::set<WriteTarget> base_out;
                const bool ok =
                    collect_pointer_expr_targets(sub->getBase(), state, base_out, depth + 1);
                for (WriteTarget wt : base_out) {
                    if (!zero_idx) {
                        wt.is_weak = true;
                        wt.via_indirection = true;
                    }
                    out.insert(std::move(wt));
                }
                return ok && !base_out.empty();
            }
            llvm::SmallVector<WriteTarget, 4> direct;
            if (!collect_write_targets(addr_sub, state, direct, depth + 1)) return false;
            for (WriteTarget& wt : direct) out.insert(std::move(wt));
            return !out.empty();
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* bd = dyn_cast<BindingDecl>(ref->getDecl())) {
                if (const Expr* binding = bd->getBinding())
                    return collect_pointer_expr_targets(binding, state, out, depth + 1);
                return false;
            }
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                if (const Expr* ref_target = local_ref_target_expr(var, depth + 1))
                    return collect_pointer_expr_targets(ref_target, state, out, depth + 1);
                if (var->getType()->isReferenceType() && var->hasLocalStorage()) {
                    if (auto rit = state.ref_targets.find(var); rit != state.ref_targets.end()) {
                        const bool ref_uncertain = state.ref_unknown.count(var) != 0;
                        bool all_ok = !ref_uncertain && !rit->second.empty();
                        const bool multi = rit->second.size() > 1;
                        for (const WriteTarget& k : rit->second) {
                            const FieldPath fp = k.is_field ? k.field : FieldPath{k.var, {}};
                            if (!fp.first && fp.second.empty()) {
                                all_ok = false;
                                continue;
                            }
                            if (auto pit = state.ptr_targets.find(fp);
                                pit != state.ptr_targets.end() && !pit->second.empty()) {
                                for (WriteTarget wt : pit->second) {
                                    if (multi || ref_uncertain || k.is_weak || k.via_indirection) {
                                        wt.is_weak = true;
                                        wt.via_indirection = true;
                                    }
                                    out.insert(std::move(wt));
                                }
                                if (state.ptr_unknown.count(fp) != 0) all_ok = false;
                            } else {
                                all_ok = false;
                            }
                        }
                        return all_ok && !out.empty();
                    }
                    if (state.ref_unknown.count(var) != 0) return false;
                }
                const auto* canonical = canonical_local_var(var);
                if (canonical) {
                    if (canonical->getType()->isArrayType()) {
                        out.insert({{}, canonical, false, false, false});
                        return true;
                    }
                    const FieldPath key{canonical, {}};
                    if (auto it = state.ptr_targets.find(key);
                        it != state.ptr_targets.end() && !it->second.empty()) {
                        out.insert(it->second.begin(), it->second.end());
                        return state.ptr_unknown.count(key) == 0;
                    }
                }
            }
            return false;
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(expr)) {
            if (uop->isIncrementDecrementOp() && uop->getType()->isPointerType()) {
                std::set<WriteTarget> base_out;
                collect_pointer_expr_targets(uop->getSubExpr(), state, base_out, depth + 1);
                for (WriteTarget wt : base_out) {
                    wt.is_weak = true;
                    wt.via_indirection = true;
                    out.insert(std::move(wt));
                }
                return false;
            }
            if (uop->getOpcode() == UO_Deref && depth <= 8) {
                std::set<WriteTarget> ptr_keys;
                const bool base_ok =
                    collect_pointer_expr_targets(uop->getSubExpr(), state, ptr_keys, depth + 1);
                bool all_ok = base_ok && !ptr_keys.empty();
                const bool multi = ptr_keys.size() > 1;
                for (const WriteTarget& k : ptr_keys) {
                    const FieldPath fp = k.is_field ? k.field : FieldPath{k.var, {}};
                    if (!fp.first && fp.second.empty()) {
                        all_ok = false;
                        continue;
                    }
                    if (auto it = state.ptr_targets.find(fp);
                        it != state.ptr_targets.end() && !it->second.empty()) {
                        for (WriteTarget wt : it->second) {
                            if (multi || k.is_weak || k.via_indirection) {
                                wt.is_weak = true;
                                wt.via_indirection = true;
                            }
                            out.insert(std::move(wt));
                        }
                        if (state.ptr_unknown.count(fp) != 0) all_ok = false;
                    } else {
                        all_ok = false;
                    }
                }
                return all_ok && !out.empty();
            }
        }
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr);
            sub && sub->getType()->isArrayType() &&
            context.getBaseElementType(sub->getType())->isPointerType() && depth <= 8) {
            return collect_pointer_expr_targets(sub->getBase(), state, out, depth + 1);
        }
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr);
            sub && sub->getType()->isPointerType() && depth <= 8) {
            const bool zero_idx = is_const_zero_offset(sub->getIdx(), context);
            std::set<WriteTarget> ptr_keys;
            const bool base_ok =
                collect_pointer_expr_targets(sub->getBase(), state, ptr_keys, depth + 1);
            bool all_ok = base_ok && !ptr_keys.empty();
            const bool multi = ptr_keys.size() > 1;
            for (const WriteTarget& k : ptr_keys) {
                const FieldPath fp = k.is_field ? k.field : FieldPath{k.var, {}};
                if (!fp.first && fp.second.empty()) {
                    all_ok = false;
                    continue;
                }
                if (auto it = state.ptr_targets.find(fp);
                    it != state.ptr_targets.end() && !it->second.empty()) {
                    for (WriteTarget wt : it->second) {
                        if (!zero_idx || multi || k.is_weak || k.via_indirection) {
                            wt.is_weak = true;
                            wt.via_indirection = true;
                        }
                        out.insert(std::move(wt));
                    }
                    if (state.ptr_unknown.count(fp) != 0) all_ok = false;
                } else {
                    all_ok = false;
                }
            }
            return all_ok && !out.empty();
        }
        if (const auto* ne = dyn_cast<CXXNewExpr>(expr);
            ne && is_reserved_global_placement_new(ne) && ne->getNumPlacementArgs() > 0) {
            // The result of standard placement new points at the placement
            // destination. Keep that alias for later reads and writes through
            // the returned pointer, in addition to modeling initialization.
            return collect_pointer_expr_targets(ne->getPlacementArg(0), state, out, depth + 1);
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
            FieldPath path;
            bool crossed_array = false;
            if (member_path(mem, path, depth + 1, &crossed_array)) {
                std::set<WriteTarget> resolved;
                bool ref_uncertain = crossed_array;
                if (resolve_ref_field_targets(path, state, resolved, ref_uncertain)) {
                    const QualType leaf_ty = mem->getType().getNonReferenceType();
                    const bool is_ptr_arr =
                        leaf_ty->isArrayType() &&
                        context.getBaseElementType(leaf_ty)->isPointerType();
                    if (is_ptr_arr || leaf_ty->isArrayType()) {
                        for (WriteTarget wt : resolved) {
                            if (ref_uncertain) {
                                wt.is_weak = true;
                                wt.via_indirection = true;
                            }
                            out.insert(std::move(wt));
                        }
                        return !ref_uncertain;
                    }
                    if (leaf_ty->isPointerType()) {
                        bool all_ok = !ref_uncertain;
                        for (const WriteTarget& k : resolved) {
                            const FieldPath fp = k.is_field ? k.field : FieldPath{k.var, {}};
                            if (!fp.first && fp.second.empty()) {
                                all_ok = false;
                                continue;
                            }
                            if (auto pit = state.ptr_targets.find(fp);
                                pit != state.ptr_targets.end() && !pit->second.empty()) {
                                for (WriteTarget wt : pit->second) {
                                    if (ref_uncertain || k.is_weak || k.via_indirection) {
                                        wt.is_weak = true;
                                        wt.via_indirection = true;
                                    }
                                    out.insert(std::move(wt));
                                }
                                if (state.ptr_unknown.count(fp) != 0) all_ok = false;
                            } else {
                                all_ok = false;
                            }
                        }
                        return all_ok && !out.empty();
                    }
                }
                if (mem->getType()->isArrayType() &&
                    context.getBaseElementType(mem->getType())->isPointerType()) {
                    out.insert({std::move(path), nullptr, true, crossed_array, crossed_array});
                    return !crossed_array;
                }
                if (auto it = state.ptr_targets.find(path);
                    it != state.ptr_targets.end() && !it->second.empty()) {
                    for (WriteTarget wt : it->second) {
                        if (crossed_array) {
                            wt.is_weak = true;
                            wt.via_indirection = true;
                        }
                        out.insert(std::move(wt));
                    }
                    return !crossed_array && state.ptr_unknown.count(path) == 0;
                }
                if (mem->getType()->isArrayType()) {
                    out.insert({std::move(path), nullptr, true, crossed_array, crossed_array});
                    return !crossed_array;
                }
            } else if (depth <= 8) {
                std::vector<FieldPath> base_paths;
                bool uncertain = false;
                if (resolve_indirect_member_paths(mem, state, base_paths, uncertain, depth + 1)) {
                    bool all_ok = !uncertain;
                    const QualType leaf_ty = mem->getType().getNonReferenceType();
                    const bool is_ptr_arr =
                        leaf_ty->isArrayType() &&
                        context.getBaseElementType(leaf_ty)->isPointerType();
                    for (const FieldPath& fp : base_paths) {
                        std::set<WriteTarget> resolved;
                        bool ref_unc = uncertain;
                        if (resolve_ref_field_targets(fp, state, resolved, ref_unc)) {
                            if (ref_unc) all_ok = false;
                            if (is_ptr_arr || leaf_ty->isArrayType()) {
                                for (WriteTarget wt : resolved) {
                                    if (ref_unc) {
                                        wt.is_weak = true;
                                        wt.via_indirection = true;
                                    }
                                    out.insert(std::move(wt));
                                }
                                continue;
                            }
                            if (leaf_ty->isPointerType()) {
                                for (const WriteTarget& k : resolved) {
                                    const FieldPath pfp = k.is_field ? k.field : FieldPath{k.var, {}};
                                    if (!pfp.first && pfp.second.empty()) {
                                        all_ok = false;
                                        continue;
                                    }
                                    if (auto pit = state.ptr_targets.find(pfp);
                                        pit != state.ptr_targets.end() && !pit->second.empty()) {
                                        for (WriteTarget wt : pit->second) {
                                            if (ref_unc || k.is_weak || k.via_indirection) {
                                                wt.is_weak = true;
                                                wt.via_indirection = true;
                                            }
                                            out.insert(std::move(wt));
                                        }
                                        if (state.ptr_unknown.count(pfp) != 0) all_ok = false;
                                    } else {
                                        all_ok = false;
                                    }
                                }
                                continue;
                            }
                        }
                        if (auto it = state.ptr_targets.find(fp);
                            it != state.ptr_targets.end() && !it->second.empty()) {
                            for (WriteTarget wt : it->second) {
                                if (uncertain) {
                                    wt.is_weak = true;
                                    wt.via_indirection = true;
                                }
                                out.insert(std::move(wt));
                            }
                            if (state.ptr_unknown.count(fp) != 0) all_ok = false;
                        } else {
                            all_ok = false;
                        }
                    }
                    return all_ok && !out.empty();
                }
            }
            return false;
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(expr)) {
            const auto* method = mcall->getMethodDecl();
            if (method && method->getIdentifier() && method->getName() == "data")
                return collect_pointer_expr_targets(mcall->getImplicitObjectArgument(), state, out,
                                                    depth + 1);
        }
        if (const auto* call = dyn_cast<CallExpr>(expr); call && depth <= 8) {
            const QualType ret_ty = call->getType().getNonReferenceType();
            if (ret_ty->isPointerType() && !ret_ty->isFunctionPointerType()) {
                const FunctionDecl* callee = call->getDirectCallee();
                if (!callee || (!has_annot(callee, "safecpp.redacted") &&
                                !is_secure_zero_name(callee) && !is_ct_verdict_callee(callee))) {
                    CallArgTargets arg_targets;
                    if (const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
                        method && method->getParent() && method->getParent()->isLambda()) {
                        if (auto lit = lambda_return_targets.find(method->getParent());
                            lit != lambda_return_targets.end()) {
                            arg_targets.all_ptr.insert(lit->second.ptr_targets.begin(),
                                                       lit->second.ptr_targets.end());
                            arg_targets.mut_ptr.insert(lit->second.mut_ptr_targets.begin(),
                                                       lit->second.mut_ptr_targets.end());
                        }
                    }
                    const llvm::ArrayRef<const Expr*> args(call->getArgs(), call->getNumArgs());
                    collect_call_arg_ptr_targets(args, callee, state, arg_targets, depth + 1);
                    if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                        const Expr* obj = mcall->getImplicitObjectArgument();
                        if (obj) {
                            std::set<WriteTarget> recv_mut;
                            collect_receiver_mutable_targets(obj, state, recv_mut, depth + 1);
                            arg_targets.mut_ptr.insert(recv_mut.begin(), recv_mut.end());
                            arg_targets.all_ptr.insert(recv_mut.begin(), recv_mut.end());
                            llvm::SmallVector<WriteTarget, 4> obj_wt;
                            collect_write_targets(obj, state, obj_wt, depth + 1);
                            arg_targets.all_ptr.insert(obj_wt.begin(), obj_wt.end());
                            const QualType obj_ty = obj->getType().getNonReferenceType();
                            if (!obj_ty.isConstQualified() &&
                                !(obj_ty->isPointerType() &&
                                  obj_ty->getPointeeType().isConstQualified())) {
                                arg_targets.mut_ptr.insert(obj_wt.begin(), obj_wt.end());
                            }
                        }
                    }
                    const bool ret_is_const_pointee = ret_ty->getPointeeType().isConstQualified();
                    const auto& chosen =
                        ret_is_const_pointee ? arg_targets.all_ptr : arg_targets.mut_ptr;
                    for (WriteTarget wt : chosen) {
                        wt.is_weak = true;
                        wt.via_indirection = true;
                        out.insert(std::move(wt));
                    }
                    return false;
                }
            }
        }
        return false;
    }

    // Truncates a field path at the outermost union member so overlapping union
    // alternatives share one canonical taint key while preserving sibling fields
    // outside the union (e.g. `s.u.a.value` -> `s.u`, leaving `s.pub_tag` distinct).
    static FieldPath truncate_at_union_boundary(FieldPath fp) {
        for (size_t i = 0; i < fp.second.size(); ++i) {
            const FieldDecl* f = fp.second[i];
            if (!f) continue;
            const auto* parent = dyn_cast_or_null<RecordDecl>(f->getParent());
            if (parent && parent->isUnion()) {
                fp.second.resize(i);
                break;
            }
        }
        return fp;
    }

    static bool field_path_enters_union(const FieldPath& fp) {
        for (const FieldDecl* f : fp.second) {
            if (!f) continue;
            const auto* parent = dyn_cast_or_null<RecordDecl>(f->getParent());
            if (parent && parent->isUnion()) return true;
        }
        return false;
    }

    static bool is_field_tainted(const FieldPath& path, const CryptoState& state) {
        const FieldPath norm = truncate_at_union_boundary(path);
        if (norm.first && norm.second.empty() && state.vars.count(norm.first) != 0) return true;
        for (auto it = state.fields.lower_bound({norm.first, {}});
             it != state.fields.end() && it->first == norm.first; ++it) {
            if (CryptoState::is_prefix(it->second, norm.second) ||
                CryptoState::is_prefix(norm.second, it->second))
                return true;
        }
        return false;
    }

    bool enclosing_this_is_sensitive_record() const {
        const DeclContext* dc = current_fn;
        for (unsigned step = 0; dc && step < 16; ++step) {
            if (const auto* m = dyn_cast<CXXMethodDecl>(dc)) {
                if (m->getParent() && m->getParent()->isLambda()) {
                    dc = m->getParent()->getDeclContext();
                    continue;
                }
                return !m->isStatic() && record_has_annot(m->getParent(), "safecpp.sensitive");
            }
            dc = dc->getParent();
        }
        return false;
    }

    bool is_sensitive_this_field_path(const FieldPath& path) const {
        if (path.first != nullptr || path.second.empty()) return false;
        if (is_sensitive_metadata_field(path.second.back())) return false;
        if (const auto* owner = dyn_cast_or_null<CXXRecordDecl>(path.second.front()->getParent());
            record_has_annot(owner, "safecpp.sensitive"))
            return true;
        return enclosing_this_is_sensitive_record();
    }

    bool target_is_tainted(const WriteTarget& t, const CryptoState& state) const {
        if (t.is_field) {
            if (!t.field.second.empty() && is_sensitive_metadata_field(t.field.second.back()))
                return false;
            if (is_field_tainted(t.field, state)) return true;
            if (t.field.first && state.vars.count(t.field.first) != 0) return true;
            if (is_intrinsically_sensitive_decl(t.field.first)) return true;
            if (is_sensitive_this_field_path(t.field)) return true;
            for (const auto* f : t.field.second)
                if (is_intrinsically_sensitive_decl(f)) return true;
            return false;
        }
        if (t.var) {
            return state.vars.count(t.var) != 0 || state.has_any_field_for(t.var) ||
                   is_intrinsically_sensitive_decl(t.var);
        }
        return false;
    }

    bool base_has_tainted_ptr_target(const VarDecl* base, const CryptoState& state) const {
        for (auto it = state.ptr_targets.lower_bound({base, {}});
             it != state.ptr_targets.end() && it->first.first == base; ++it) {
            for (const WriteTarget& t : it->second)
                if (target_is_tainted(t, state)) return true;
        }
        for (auto it = state.ref_field_targets.lower_bound({base, {}});
             it != state.ref_field_targets.end() && it->first.first == base; ++it) {
            for (const WriteTarget& t : it->second)
                if (target_is_tainted(t, state)) return true;
        }
        return false;
    }

    bool var_is_sensitive_capture(const VarDecl* var, const CryptoState& state,
                                  unsigned depth) const {
        if (!var || depth > 24) return false;
        if (is_intrinsically_sensitive_decl(var)) return true;
        if (state.vars.count(var) || state.has_any_field_for(var) ||
            base_has_tainted_ptr_target(var, state))
            return true;
        const auto* canonical = canonical_local_var(var);
        if (canonical && canonical != var &&
            (state.vars.count(canonical) || state.has_any_field_for(canonical) ||
             base_has_tainted_ptr_target(canonical, state)))
            return true;
        if (const Expr* ref_target = local_ref_target_expr(var, depth + 1)) {
            if (expr_is_sensitive(ref_target, state, depth + 1)) return true;
        } else if (auto it = state.ref_targets.find(var); it != state.ref_targets.end()) {
            for (const WriteTarget& t : it->second)
                if (target_is_tainted(t, state)) return true;
        }
        return false;
    }

    bool root_has_tainted_pointee(const FieldPath& root, const CryptoState& state,
                                  unsigned depth = 0) const {
        if (depth > 6) return false;
        for (auto it = state.ptr_targets.lower_bound({root.first, {}});
             it != state.ptr_targets.end() && it->first.first == root.first; ++it) {
            if (!CryptoState::is_prefix(root.second, it->first.second)) continue;
            for (const WriteTarget& t : it->second) {
                if (target_is_tainted(t, state)) return true;
                const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                if ((fp.first || !fp.second.empty()) &&
                    root_has_tainted_pointee(fp, state, depth + 1))
                    return true;
            }
        }
        for (auto it = state.ref_field_targets.lower_bound({root.first, {}});
             it != state.ref_field_targets.end() && it->first.first == root.first; ++it) {
            if (!CryptoState::is_prefix(root.second, it->first.second)) continue;
            for (const WriteTarget& t : it->second) {
                if (target_is_tainted(t, state)) return true;
                const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                if ((fp.first || !fp.second.empty()) &&
                    root_has_tainted_pointee(fp, state, depth + 1))
                    return true;
            }
        }
        return false;
    }

    bool expr_has_tainted_pointee_subtree(const Expr* expr, const CryptoState& state,
                                          unsigned depth = 0) const {
        if (!expr || depth > 12) return false;
        expr = unwrap_value_wrappers(expr);
        while (expr) {
            if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr);
                cast && cast->getCastKind() == CK_NoOp) {
                expr = unwrap_value_wrappers(cast->getSubExpr());
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(expr)) {
                expr = unwrap_value_wrappers(mte->getSubExpr());
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
                expr = unwrap_value_wrappers(bte->getSubExpr());
            } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(expr)) {
                expr = unwrap_value_wrappers(fce->getSubExpr());
            } else {
                break;
            }
        }
        if (!expr) return false;
        if (expr->getType()->isPointerType()) {
            std::set<WriteTarget> ptr_targets;
            collect_pointer_expr_targets(expr, state, ptr_targets, depth + 1);
            for (const WriteTarget& t : ptr_targets) {
                if (target_is_tainted(t, state)) return true;
                const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                if ((fp.first || !fp.second.empty()) && root_has_tainted_pointee(fp, state, 0))
                    return true;
            }
            return false;
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(expr)) {
            if (uop->getOpcode() == UO_Deref || uop->isIncrementDecrementOp())
                return expr_has_tainted_pointee_subtree(uop->getSubExpr(), state, depth + 1);
        }
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr))
            return expr_has_tainted_pointee_subtree(sub->getBase(), state, depth + 1);
        if (const auto* list = dyn_cast<InitListExpr>(expr)) {
            const InitListExpr* sem = list->isSemanticForm() ? list : list->getSemanticForm();
            const InitListExpr* target = sem ? sem : list;
            for (const Expr* elem : target->inits())
                if (elem && expr_has_tainted_pointee_subtree(elem, state, depth + 1)) return true;
            return false;
        }
        if (const auto* paren = dyn_cast<CXXParenListInitExpr>(expr)) {
            for (const Expr* elem : paren->getInitExprs())
                if (elem && expr_has_tainted_pointee_subtree(elem, state, depth + 1)) return true;
            return false;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
            FieldPath path;
            bool crossed_array = false;
            if (member_path(mem, path, depth + 1, &crossed_array)) {
                std::set<WriteTarget> resolved;
                bool ref_unc = crossed_array;
                if (resolve_ref_field_targets(path, state, resolved, ref_unc)) {
                    for (const WriteTarget& t : resolved) {
                        if (target_is_tainted(t, state)) return true;
                        const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                        if ((fp.first || !fp.second.empty()) &&
                            root_has_tainted_pointee(fp, state, 0))
                            return true;
                    }
                }
                return root_has_tainted_pointee(path, state, 0);
            }
            if (depth <= 8) {
                std::vector<FieldPath> base_paths;
                bool ref_unc = false;
                if (resolve_indirect_member_paths(mem, state, base_paths, ref_unc, depth + 1)) {
                    for (const FieldPath& fp : base_paths) {
                        std::set<WriteTarget> resolved;
                        bool local_unc = ref_unc;
                        if (resolve_ref_field_targets(fp, state, resolved, local_unc)) {
                            for (const WriteTarget& t : resolved) {
                                if (target_is_tainted(t, state)) return true;
                                const FieldPath rfp = t.is_field ? t.field : FieldPath{t.var, {}};
                                if ((rfp.first || !rfp.second.empty()) &&
                                    root_has_tainted_pointee(rfp, state, 0))
                                    return true;
                            }
                        }
                        if (root_has_tainted_pointee(fp, state, 0)) return true;
                    }
                }
            }
            return false;
        }
        if (isa<CXXThisExpr>(expr)) return root_has_tainted_pointee({nullptr, {}}, state, 0);
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                if (var->getType()->isReferenceType()) {
                    if (const Expr* ref_target = local_ref_target_expr(var, depth + 1)) {
                        if (expr_has_tainted_pointee_subtree(ref_target, state, depth + 1))
                            return true;
                    } else if (auto it = state.ref_targets.find(var);
                               it != state.ref_targets.end()) {
                        for (const WriteTarget& t : it->second) {
                            if (target_is_tainted(t, state)) return true;
                            const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                            if ((fp.first || !fp.second.empty()) &&
                                root_has_tainted_pointee(fp, state, 0))
                                return true;
                        }
                    }
                }
                if (root_has_tainted_pointee({var, {}}, state, 0)) return true;
                if (const auto* canonical = canonical_local_var(var); canonical && canonical != var)
                    if (root_has_tainted_pointee({canonical, {}}, state, 0)) return true;
            }
        }
        return false;
    }

    bool expr_is_sensitive(const Expr* expr, const CryptoState& state, unsigned depth = 0) const {
        if (!expr || depth > 24) return false;
        // Preserve pointer-to-bool implicit conversion so `if (secret_ptr)` is allowed.
        const Expr* raw = expr->IgnoreParens();
        if (const auto* ic = dyn_cast<ImplicitCastExpr>(raw)) {
            if (ic->getCastKind() == CK_PointerToBoolean ||
                ic->getCastKind() == CK_MemberPointerToBoolean)
                return false;
        }
        expr = unwrap_value_wrappers(expr);
        if (!expr) return false;
        if (const auto* def_arg = dyn_cast<CXXDefaultArgExpr>(expr))
            return expr_is_sensitive(def_arg->getExpr(), state, depth + 1);
        if (const auto* def_init = dyn_cast<CXXDefaultInitExpr>(expr))
            return expr_is_sensitive(def_init->getExpr(), state, depth + 1);
        if (const auto* opaque = dyn_cast<OpaqueValueExpr>(expr))
            return expr_is_sensitive(opaque->getSourceExpr(), state, depth + 1);
        if (const auto* generic = dyn_cast<GenericSelectionExpr>(expr)) {
            if (!generic->isResultDependent())
                return expr_is_sensitive(generic->getResultExpr(), state, depth + 1);
            return false;
        }
        if (const auto* loop = dyn_cast<ArrayInitLoopExpr>(expr))
            return expr_is_sensitive(loop->getCommonExpr(), state, depth + 1) ||
                   expr_is_sensitive(loop->getSubExpr(), state, depth + 1);
        if (const auto* stmt_expr = dyn_cast<StmtExpr>(expr)) {
            const auto* body = dyn_cast<CompoundStmt>(stmt_expr->getSubStmt());
            if (body && !body->body_empty())
                if (const auto* result = dyn_cast<Expr>(body->body_back()))
                    return expr_is_sensitive(result, state, depth + 1);
            return false;
        }

        if (const auto* shuffle = dyn_cast<ShuffleVectorExpr>(expr)) {
            return expr_is_sensitive(shuffle->getExpr(0), state, depth + 1) ||
                   expr_is_sensitive(shuffle->getExpr(1), state, depth + 1);
        }
        if (const auto* element = dyn_cast<ExtVectorElementExpr>(expr))
            return expr_is_sensitive(element->getBase(), state, depth + 1);
        if (const auto* convert = dyn_cast<ConvertVectorExpr>(expr))
            return expr_is_sensitive(convert->getSrcExpr(), state, depth + 1);

        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            // These builtins inspect their arguments only for compile-time
            // properties. Their runtime result is not sensitive to the
            // argument's value, including when queried from declaration
            // transfer rather than CFG statement transfer.
            if (call->isUnevaluatedBuiltinCall(context)) return false;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call);
                mcall && is_metadata_method_call(mcall))
                return false;
            if (const auto* callee = call->getDirectCallee()) {
                if (has_annot(callee, "safecpp.redacted")) return false;
                if (is_ct_verdict_callee(callee)) return false;
                if (has_annot(callee, "safecpp.sensitive")) return true;
                if (const auto* method = dyn_cast<CXXMethodDecl>(callee);
                    method && method->getParent() && method->getParent()->isLambda()) {
                    if (lambda_returns_sensitive.count(method->getParent())) return true;
                    if (auto lit = lambda_return_targets.find(method->getParent());
                        lit != lambda_return_targets.end()) {
                        for (const WriteTarget& t : lit->second.read_targets)
                            if (target_is_tainted(t, state)) return true;
                    }
                }
            }
            if (is_sensitive_type(call->getType())) return true;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                const Expr* obj = mcall->getImplicitObjectArgument();
                if (expr_is_sensitive(obj, state, depth + 1) ||
                    expr_has_tainted_pointee_subtree(obj, state, depth + 1))
                    return true;
            }
            for (const Expr* arg : call->arguments()) {
                if (expr_is_sensitive(arg, state, depth + 1) ||
                    expr_has_tainted_pointee_subtree(arg, state, depth + 1))
                    return true;
            }
            return false;
        }

        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma)
                return expr_is_sensitive(bin->getRHS(), state, depth + 1);
            if (bin->getOpcode() == BO_LAnd || bin->getOpcode() == BO_LOr) {
                bool lhs_value = false;
                const bool lhs_is_constant = !bin->getLHS()->isValueDependent() &&
                    bin->getLHS()->EvaluateAsBooleanCondition(lhs_value, context);
                const bool rhs_is_evaluated = !lhs_is_constant ||
                    (bin->getOpcode() == BO_LAnd ? lhs_value : !lhs_value);
                return expr_is_sensitive(bin->getLHS(), state, depth + 1) ||
                       (rhs_is_evaluated && expr_is_sensitive(bin->getRHS(), state, depth + 1));
            }
            if ((bin->getOpcode() == BO_PtrMemD || bin->getOpcode() == BO_PtrMemI) &&
                !bin->getType()->isSpecificBuiltinType(BuiltinType::BoundMember)) {
                const bool field_known =
                    resolve_data_member_ptr_field(bin->getRHS(), depth + 1) != nullptr;
                llvm::SmallVector<WriteTarget, 4> targets;
                const bool has_targets = collect_write_targets(bin, state, targets, depth + 1);
                if (has_targets) {
                    for (const WriteTarget& t : targets) {
                        if (target_is_tainted(t, state)) return true;
                        if (!field_known && t.is_field && !t.field.first &&
                            t.field.second.empty()) {
                            auto it = state.fields.lower_bound({nullptr, {}});
                            if ((it != state.fields.end() && it->first == nullptr) ||
                                enclosing_this_is_sensitive_record())
                                return true;
                        }
                    }
                    if (field_known) return false;
                }
                return expr_is_sensitive(bin->getLHS(), state, depth + 1) ||
                       expr_is_sensitive(bin->getRHS(), state, depth + 1);
            }
            if (is_ptr_null_comparison(bin)) return false;
            return expr_is_sensitive(bin->getLHS(), state, depth + 1) ||
                   expr_is_sensitive(bin->getRHS(), state, depth + 1);
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(expr)) {
            if (uop->getOpcode() == UO_LNot &&
                uop->getSubExpr()->IgnoreParenImpCasts()->getType()->isPointerType())
                return false;
            if (uop->getOpcode() == UO_Deref) {
                std::set<WriteTarget> ptr_targets;
                collect_pointer_expr_targets(uop->getSubExpr(), state, ptr_targets, depth + 1);
                for (const WriteTarget& t : ptr_targets)
                    if (target_is_tainted(t, state)) return true;
            }
            return expr_is_sensitive(uop->getSubExpr(), state, depth + 1);
        }

        if (is_sensitive_type(expr->getType())) return true;
        if (expr->getType()->isPointerType()) {
            std::set<WriteTarget> ptr_targets;
            collect_pointer_expr_targets(expr, state, ptr_targets, depth + 1);
            for (const WriteTarget& t : ptr_targets)
                if (target_is_tainted(t, state)) return true;
        }

        if (const auto* ae = dyn_cast<AtomicExpr>(expr)) {
            const StringRef op = ae->getOpAsString();
            const bool is_void_op = op == "__atomic_store" || op == "__scoped_atomic_store" ||
                                    op.ends_with("_store_n") || op == "__c11_atomic_store" ||
                                    op == "__opencl_atomic_store" || op == "__hip_atomic_store" ||
                                    op == "__c11_atomic_init" || op == "__opencl_atomic_init" ||
                                    op == "__atomic_load" || op == "__scoped_atomic_load" ||
                                    op == "__atomic_exchange" ||
                                    op == "__scoped_atomic_exchange" || op == "__atomic_clear";
            if (is_void_op) return false;
            std::set<WriteTarget> ptr_targets;
            collect_pointer_expr_targets(ae->getPtr(), state, ptr_targets, depth + 1);
            for (const WriteTarget& t : ptr_targets)
                if (target_is_tainted(t, state)) return true;
            if (ptr_targets.empty() && expr_is_sensitive(ae->getPtr(), state, depth + 1))
                return true;
            if (ae->isCmpXChg() && ae->hasVal1Operand()) {
                std::set<WriteTarget> exp_targets;
                collect_pointer_expr_targets(ae->getVal1(), state, exp_targets, depth + 1);
                for (const WriteTarget& t : exp_targets)
                    if (target_is_tainted(t, state)) return true;
                if (exp_targets.empty() && expr_is_sensitive(ae->getVal1(), state, depth + 1))
                    return true;
            }
            if (op.ends_with("_fetch") && ae->hasVal1Operand() &&
                expr_is_sensitive(ae->getVal1(), state, depth + 1))
                return true;
            return false;
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (has_annot(ref->getDecl(), "safecpp.sensitive")) return true;
            if (const auto* bd = dyn_cast<BindingDecl>(ref->getDecl())) {
                if (const Expr* binding = bd->getBinding())
                    if (expr_is_sensitive(binding, state, depth + 1)) return true;
                if (const auto* holding = bd->getHoldingVar()) {
                    const auto* canonical = canonical_local_var(holding);
                    if (state.vars.count(holding) || state.has_any_field_for(holding) ||
                        (canonical &&
                         (state.vars.count(canonical) || state.has_any_field_for(canonical))))
                        return true;
                }
                if (const auto* decomp = dyn_cast_or_null<VarDecl>(bd->getDecomposedDecl())) {
                    if (is_intrinsically_sensitive_decl(decomp) || state.vars.count(decomp) ||
                        state.has_any_field_for(decomp))
                        return true;
                }
                return false;
            }
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                if (const Expr* ref_target = local_ref_target_expr(var, depth + 1)) {
                    if (expr_is_sensitive(ref_target, state, depth + 1)) return true;
                } else if (var->getType()->isReferenceType() && var->hasLocalStorage()) {
                    if (auto it = state.ref_targets.find(var); it != state.ref_targets.end()) {
                        for (const WriteTarget& t : it->second)
                            if (target_is_tainted(t, state)) return true;
                        if (state.ref_unknown.count(var) == 0 && !it->second.empty())
                            return state.vars.count(var) != 0;
                    }
                }
                const auto* canonical = canonical_local_var(var);
                if (state.vars.count(var) || state.has_any_field_for(var) ||
                    (canonical &&
                     (state.vars.count(canonical) || state.has_any_field_for(canonical))))
                    return true;
            }
            return false;
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
            const auto* field = dyn_cast<FieldDecl>(mem->getMemberDecl());
            if (field && is_sensitive_metadata_field(field)) return false;
            if (has_annot(mem->getMemberDecl(), "safecpp.sensitive")) return true;
            FieldPath path;
            bool crossed_array = false;
            if (member_path(mem, path, depth + 1, &crossed_array)) {
                std::set<WriteTarget> resolved;
                bool ref_uncertain = crossed_array;
                if (resolve_ref_field_targets(path, state, resolved, ref_uncertain)) {
                    for (const WriteTarget& t : resolved)
                        if (target_is_tainted(t, state)) return true;
                }
                if (is_field_tainted(path, state)) return true;
                if (path.first && state.vars.count(path.first) != 0) return true;
                if (is_intrinsically_sensitive_decl(path.first)) return true;
                if (is_sensitive_this_field_path(path)) return true;
                for (const auto* f : path.second)
                    if (is_intrinsically_sensitive_decl(f)) return true;
                return false;
            }
            if (depth <= 8) {
                std::vector<FieldPath> base_paths;
                bool ref_unc = false;
                if (resolve_indirect_member_paths(mem, state, base_paths, ref_unc, depth + 1)) {
                    for (const FieldPath& fp : base_paths) {
                        std::set<WriteTarget> resolved;
                        bool local_unc = ref_unc;
                        if (resolve_ref_field_targets(fp, state, resolved, local_unc)) {
                            for (const WriteTarget& t : resolved)
                                if (target_is_tainted(t, state)) return true;
                        }
                        if (is_field_tainted(fp, state)) return true;
                    }
                }
            }
            return expr_is_sensitive(mem->getBase(), state, depth + 1);
        }
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr)) {
            std::set<WriteTarget> ptr_targets;
            collect_pointer_expr_targets(sub->getBase(), state, ptr_targets, depth + 1);
            for (const WriteTarget& t : ptr_targets)
                if (target_is_tainted(t, state)) return true;
            return expr_is_sensitive(sub->getBase(), state, depth + 1);
        }
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr)) {
            const Expr* sub = cast->getSubExpr();
            if (expr_is_sensitive(sub, state, depth + 1)) return true;
            if ((cast->getCastKind() == CK_PointerToIntegral ||
                 (isa<BuiltinBitCastExpr>(cast) &&
                  cast->getType()->isIntegralOrEnumerationType())) &&
                expr_has_tainted_pointer_offset(sub, state, depth + 1))
                return true;
            return false;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            bool condition_value = false;
            const bool is_constant = constant_boolean_condition(bcond->getCond(), condition_value);
            if (is_constant)
                return condition_value
                    ? expr_is_sensitive(bcond->getCommon(), state, depth + 1)
                    : expr_is_sensitive(bcond->getFalseExpr(), state, depth + 1);
            return expr_is_sensitive(bcond->getCommon(), state, depth + 1) ||
                   expr_is_sensitive(bcond->getFalseExpr(), state, depth + 1);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            bool condition_value = false;
            const bool is_constant = constant_boolean_condition(cond->getCond(), condition_value);
            if (is_constant)
                return expr_is_sensitive(condition_value ? cond->getTrueExpr() : cond->getFalseExpr(),
                                         state, depth + 1);
            return expr_is_sensitive(cond->getTrueExpr(), state, depth + 1) ||
                   expr_is_sensitive(cond->getFalseExpr(), state, depth + 1);
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            for (const Expr* arg : ctor->arguments())
                if (expr_is_sensitive(arg, state, depth + 1)) return true;
            return false;
        }
        if (const auto* list = dyn_cast<InitListExpr>(expr)) {
            const InitListExpr* sem = list->isSemanticForm() ? list : list->getSemanticForm();
            const InitListExpr* target = sem ? sem : list;
            for (const Expr* init : target->inits())
                if (expr_is_sensitive(init, state, depth + 1)) return true;
            if (const Expr* filler = target->getArrayFiller())
                if (expr_is_sensitive(filler, state, depth + 1)) return true;
            return false;
        }
        if (const auto* paren = dyn_cast<CXXParenListInitExpr>(expr)) {
            for (const Expr* init : paren->getInitExprs())
                if (expr_is_sensitive(init, state, depth + 1)) return true;
            return false;
        }
        if (const auto* literal = dyn_cast<CompoundLiteralExpr>(expr))
            return expr_is_sensitive(literal->getInitializer(), state, depth + 1);
        return false;
    }

    static bool is_comparison_op_call(const CXXOperatorCallExpr* op_call) {
        if (!op_call) return false;
        const auto op = op_call->getOperator();
        return op == OO_EqualEqual || op == OO_ExclaimEqual || op == OO_Less ||
               op == OO_LessEqual || op == OO_Greater || op == OO_GreaterEqual ||
               op == OO_Spaceship;
    }

    static bool field_path_has_tainted_offset(const FieldPath& path, const CryptoState& state) {
        const FieldPath norm = truncate_at_union_boundary(path);
        if (norm.first && norm.second.empty() && state.tainted_offset_vars.count(norm.first) != 0)
            return true;
        for (auto it = state.tainted_offset_fields.lower_bound({norm.first, {}});
             it != state.tainted_offset_fields.end() && it->first == norm.first; ++it) {
            if (CryptoState::is_prefix(it->second, norm.second)) return true;
        }
        return false;
    }

    static bool target_has_tainted_offset(const WriteTarget& t, const CryptoState& state) {
        if (t.is_field) return field_path_has_tainted_offset(t.field, state);
        return t.var && state.tainted_offset_vars.count(t.var) != 0;
    }

    bool constant_boolean_condition(const Expr* condition, bool& value) const {
        return condition && !condition->isValueDependent() &&
               condition->EvaluateAsBooleanCondition(value, context);
    }

    bool expr_has_tainted_pointer_offset(const Expr* expr, const CryptoState& state,
                                         unsigned depth = 0) const {
        if (!expr || depth > 16) return false;
        expr = unwrap_value_wrappers(expr);
        if (!expr) return false;
        if (const auto* def_arg = dyn_cast<CXXDefaultArgExpr>(expr))
            return expr_has_tainted_pointer_offset(def_arg->getExpr(), state, depth + 1);
        if (const auto* def_init = dyn_cast<CXXDefaultInitExpr>(expr))
            return expr_has_tainted_pointer_offset(def_init->getExpr(), state, depth + 1);
        if (const auto* stmt_expr = dyn_cast<StmtExpr>(expr)) {
            const auto* body = dyn_cast<CompoundStmt>(stmt_expr->getSubStmt());
            const auto* value = body && !body->body_empty()
                                    ? dyn_cast<Expr>(body->body_back())
                                    : nullptr;
            return expr_has_tainted_pointer_offset(value, state, depth + 1);
        }
        if (const auto* list = dyn_cast<InitListExpr>(expr);
            list && expr->getType()->isPointerType()) {
            const InitListExpr* sem = list->isSemanticForm() ? list : list->getSemanticForm();
            const InitListExpr* target = sem ? sem : list;
            return target->getNumInits() == 1 &&
                   expr_has_tainted_pointer_offset(target->getInit(0), state, depth + 1);
        }
        if (const auto* literal = dyn_cast<CompoundLiteralExpr>(expr);
            literal && expr->getType()->isPointerType()) {
            const Expr* init = literal->getInitializer();
            if (const auto* list = dyn_cast_or_null<InitListExpr>(init)) {
                if (list->getNumInits() != 1) return false;
                init = list->getInit(0);
            }
            return expr_has_tainted_pointer_offset(init, state, depth + 1);
        }
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr)) {
            const Expr* sub = cast->getSubExpr();
            const bool to_ptr =
                cast->getType()->isPointerType() || cast->getType()->isMemberPointerType();
            if (cast->getCastKind() == CK_IntegralToPointer ||
                (isa<BuiltinBitCastExpr>(cast) && to_ptr)) {
                if (expr_is_sensitive(sub, state, depth + 1)) return true;
            }
            return expr_has_tainted_pointer_offset(sub, state, depth + 1);
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(expr)) {
            if (bin->getOpcode() == BO_Comma || bin->getOpcode() == BO_Assign)
                return expr_has_tainted_pointer_offset(bin->getRHS(), state, depth + 1);
            if ((bin->getOpcode() == BO_PtrMemD || bin->getOpcode() == BO_PtrMemI) &&
                bin->getType()->isPointerType()) {
                const bool field_known =
                    resolve_data_member_ptr_field(bin->getRHS(), depth + 1) != nullptr;
                llvm::SmallVector<WriteTarget, 4> targets;
                if (collect_write_targets(bin, state, targets, depth + 1)) {
                    for (const WriteTarget& t : targets) {
                        if (target_has_tainted_offset(t, state)) return true;
                        if (!field_known) {
                            const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                            for (auto it = state.tainted_offset_fields.lower_bound({fp.first, {}});
                                 it != state.tainted_offset_fields.end() && it->first == fp.first;
                                 ++it) {
                                if (CryptoState::is_prefix(fp.second, it->second)) return true;
                            }
                        }
                    }
                }
                return false;
            }
            if (bin->getOpcode() == BO_Add || bin->getOpcode() == BO_Sub ||
                bin->getOpcode() == BO_AddAssign || bin->getOpcode() == BO_SubAssign) {
                const Expr* ptr = bin->getLHS()->getType()->isPointerType()
                                      ? bin->getLHS()
                                      : (bin->getRHS()->getType()->isPointerType() ? bin->getRHS()
                                                                                   : nullptr);
                const Expr* off = (ptr == bin->getLHS()) ? bin->getRHS() : bin->getLHS();
                if (!ptr) return false;
                return expr_is_sensitive(off, state) ||
                       expr_has_tainted_pointer_offset(ptr, state, depth + 1);
            }
            return false;
        }
        if (const Expr* sub_addr = safecpp_addr_of_operand(expr)) {
            const Expr* inner = sub_addr->IgnoreParenImpCasts();
            while (const auto* mem = dyn_cast<MemberExpr>(inner)) {
                if (mem->isArrow()) break;
                inner = mem->getBase()->IgnoreParenImpCasts();
            }
            if (const auto* sub = dyn_cast<ArraySubscriptExpr>(inner)) {
                return expr_is_sensitive(sub->getIdx(), state) ||
                       expr_has_tainted_pointer_offset(sub->getBase(), state, depth + 1);
            }
            if (const auto* uop = dyn_cast<UnaryOperator>(inner);
                uop && uop->getOpcode() == UO_Deref) {
                return expr_has_tainted_pointer_offset(uop->getSubExpr(), state, depth + 1);
            }
            if (const auto* mem = dyn_cast<MemberExpr>(inner); mem && mem->isArrow()) {
                return expr_has_tainted_pointer_offset(mem->getBase(), state, depth + 1);
            }
            return false;
        }
        if (const auto* ae = dyn_cast<AtomicExpr>(expr)) {
            if (!ae->getType()->isPointerType() && !ae->getType()->isMemberPointerType())
                return false;
            const StringRef op = ae->getOpAsString();
            const bool returns_ptr =
                op.ends_with("_load_n") || op == "__c11_atomic_load" ||
                op == "__opencl_atomic_load" || op == "__hip_atomic_load" ||
                op.ends_with("_exchange_n") || op == "__c11_atomic_exchange" ||
                op == "__opencl_atomic_exchange" || op == "__hip_atomic_exchange" ||
                op.contains("_fetch_") || op.ends_with("_fetch");
            if (!returns_ptr) return false;
            std::set<WriteTarget> ptr_targets;
            collect_pointer_expr_targets(ae->getPtr(), state, ptr_targets, depth + 1);
            for (const WriteTarget& t : ptr_targets)
                if (target_has_tainted_offset(t, state)) return true;
            if (op.ends_with("_fetch") && ae->hasVal1Operand() &&
                expr_is_sensitive(ae->getVal1(), state, depth + 1))
                return true;
            return false;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(expr)) {
            bool condition_value = false;
            if (constant_boolean_condition(bcond->getCond(), condition_value))
                return expr_has_tainted_pointer_offset(
                    condition_value ? bcond->getCommon() : bcond->getFalseExpr(), state,
                    depth + 1);
            return expr_has_tainted_pointer_offset(bcond->getCommon(), state, depth + 1) ||
                   expr_has_tainted_pointer_offset(bcond->getFalseExpr(), state, depth + 1);
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(expr)) {
            bool condition_value = false;
            if (constant_boolean_condition(cond->getCond(), condition_value))
                return expr_has_tainted_pointer_offset(
                    condition_value ? cond->getTrueExpr() : cond->getFalseExpr(), state,
                    depth + 1);
            return expr_has_tainted_pointer_offset(cond->getTrueExpr(), state, depth + 1) ||
                   expr_has_tainted_pointer_offset(cond->getFalseExpr(), state, depth + 1);
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* bd = dyn_cast<BindingDecl>(ref->getDecl())) {
                if (const Expr* binding = bd->getBinding())
                    if (expr_has_tainted_pointer_offset(binding, state, depth + 1)) return true;
                if (const auto* holding = bd->getHoldingVar()) {
                    if (state.tainted_offset_vars.count(holding) != 0) return true;
                }
                if (const auto* decomp = dyn_cast_or_null<VarDecl>(bd->getDecomposedDecl())) {
                    if (state.tainted_offset_vars.count(decomp) != 0) return true;
                }
                return false;
            }
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                if (var->getType()->isReferenceType()) {
                    if (const Expr* ref_target = local_ref_target_expr(var, depth + 1)) {
                        if (expr_has_tainted_pointer_offset(ref_target, state, depth + 1))
                            return true;
                    } else if (auto it = state.ref_targets.find(var);
                               it != state.ref_targets.end()) {
                        for (const WriteTarget& t : it->second)
                            if (target_has_tainted_offset(t, state)) return true;
                    } else if (var->hasLocalStorage() && var->hasInit() &&
                               !is_non_temp_lvalue_init(var->getInit())) {
                        if (expr_has_tainted_pointer_offset(var->getInit(), state, depth + 1))
                            return true;
                    }
                }
                const auto* canonical = canonical_local_var(var);
                return state.tainted_offset_vars.count(var) != 0 ||
                       (canonical && state.tainted_offset_vars.count(canonical) != 0);
            }
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(expr)) {
            if (uop->isIncrementDecrementOp())
                return expr_has_tainted_pointer_offset(uop->getSubExpr(), state, depth + 1);
            if (uop->getOpcode() == UO_Deref) {
                if (depth <= 8) {
                    std::set<WriteTarget> ptr_targets;
                    collect_pointer_expr_targets(uop->getSubExpr(), state, ptr_targets, depth + 1);
                    for (const WriteTarget& t : ptr_targets)
                        if (target_has_tainted_offset(t, state)) return true;
                }
                return expr_has_tainted_pointer_offset(uop->getSubExpr(), state, depth + 1);
            }
        }
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr)) {
            if (depth <= 8) {
                std::set<WriteTarget> ptr_targets;
                collect_pointer_expr_targets(sub->getBase(), state, ptr_targets, depth + 1);
                for (const WriteTarget& t : ptr_targets)
                    if (target_has_tainted_offset(t, state)) return true;
            }
            return expr_has_tainted_pointer_offset(sub->getBase(), state, depth + 1);
        }
        if (const auto* mem = dyn_cast<MemberExpr>(expr)) {
            FieldPath path;
            bool crossed_array = false;
            if (member_path(mem, path, depth + 1, &crossed_array)) {
                std::set<WriteTarget> resolved;
                bool ref_uncertain = crossed_array;
                if (resolve_ref_field_targets(path, state, resolved, ref_uncertain)) {
                    for (const WriteTarget& t : resolved)
                        if (target_has_tainted_offset(t, state)) return true;
                }
                return field_path_has_tainted_offset(path, state);
            }
            if (depth <= 8) {
                std::vector<const FieldDecl*> reversed_fields;
                const Expr* cur = mem;
                while (cur && reversed_fields.size() < 16) {
                    if (const auto* m = dyn_cast<MemberExpr>(cur)) {
                        const auto* f = dyn_cast<FieldDecl>(m->getMemberDecl());
                        if (!f) break;
                        const Expr* base = unwrap_value_wrappers(m->getBase());
                        if (m->isArrow()) {
                            if (base && !isa<CXXThisExpr>(base->IgnoreParenImpCasts()) &&
                                base->getType()->isArrayType()) {
                                reversed_fields.push_back(f->getCanonicalDecl());
                                cur = base;
                                continue;
                            }
                            break;
                        }
                        reversed_fields.push_back(f->getCanonicalDecl());
                        cur = base;
                        continue;
                    }
                    if (const auto* sub = dyn_cast<ArraySubscriptExpr>(cur)) {
                        const Expr* base = unwrap_value_wrappers(sub->getBase());
                        if (base && base->getType()->isArrayType()) {
                            cur = base;
                            continue;
                        }
                        break;
                    }
                    break;
                }
                auto check_targets_with_tail = [&](const Expr* ptr_base) {
                    if (!ptr_base || reversed_fields.empty()) return false;
                    std::vector<const FieldDecl*> tail(reversed_fields.rbegin(),
                                                       reversed_fields.rend());
                    std::set<WriteTarget> ptr_targets;
                    collect_pointer_expr_targets(ptr_base, state, ptr_targets, depth + 1);
                    for (const WriteTarget& t : ptr_targets) {
                        FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                        if (!fp.first && fp.second.empty()) continue;
                        fp.second.insert(fp.second.end(), tail.begin(), tail.end());
                        std::set<WriteTarget> resolved;
                        bool ref_unc = false;
                        if (resolve_ref_field_targets(fp, state, resolved, ref_unc)) {
                            for (const WriteTarget& rt : resolved)
                                if (target_has_tainted_offset(rt, state)) return true;
                        }
                        if (field_path_has_tainted_offset(fp, state)) return true;
                    }
                    return false;
                };
                if (const auto* arrow = dyn_cast_or_null<MemberExpr>(cur);
                    arrow && arrow->isArrow() &&
                    !isa<CXXThisExpr>(arrow->getBase()->IgnoreParenImpCasts())) {
                    if (const auto* f = dyn_cast<FieldDecl>(arrow->getMemberDecl())) {
                        reversed_fields.push_back(f->getCanonicalDecl());
                        if (check_targets_with_tail(arrow->getBase())) return true;
                    }
                    return expr_has_tainted_pointer_offset(arrow->getBase(), state, depth + 1);
                }
                if (const auto* uop = dyn_cast_or_null<UnaryOperator>(cur);
                    uop && uop->getOpcode() == UO_Deref) {
                    if (check_targets_with_tail(uop->getSubExpr())) return true;
                    return expr_has_tainted_pointer_offset(uop, state, depth + 1);
                }
                if (const auto* sub = dyn_cast_or_null<ArraySubscriptExpr>(cur)) {
                    if (check_targets_with_tail(sub->getBase())) return true;
                    return expr_has_tainted_pointer_offset(sub, state, depth + 1);
                }
                return expr_has_tainted_pointer_offset(cur && cur != mem ? cur : mem->getBase(),
                                                       state, depth + 1);
            }
            return expr_has_tainted_pointer_offset(mem->getBase(), state, depth + 1);
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const auto* cd = ctor->getConstructor();
            if (cd && ctor->getNumArgs() == 1 &&
                (cd->isCopyConstructor() || cd->isMoveConstructor())) {
                return expr_has_tainted_pointer_offset(ctor->getArg(0), state, depth + 1);
            }
            if (cd && (has_annot(cd, "safecpp.redacted") || is_ct_verdict_callee(cd) ||
                       is_secure_zero_name(cd)))
                return false;
            for (const Expr* arg : ctor->arguments()) {
                if (!arg) continue;
                if (expr_has_tainted_pointer_offset(arg, state, depth + 1)) return true;
                const QualType arg_ty = arg->getType().getNonReferenceType();
                if (arg_ty->isIntegralOrEnumerationType() &&
                    expr_is_sensitive(arg, state, depth + 1))
                    return true;
            }
            return false;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr);
            call && call->getType()->isPointerType()) {
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call);
                mcall && is_metadata_method_call(mcall))
                return false;
            if (const auto* callee = call->getDirectCallee()) {
                if (has_annot(callee, "safecpp.redacted") || is_ct_verdict_callee(callee) ||
                    is_secure_zero_name(callee))
                    return false;
                if (const auto* method = dyn_cast<CXXMethodDecl>(callee);
                    method && method->getParent() && method->getParent()->isLambda()) {
                    if (lambda_returns_tainted_offset.count(method->getParent())) return true;
                }
            }
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                if (expr_has_tainted_offset_subtree(mcall->getImplicitObjectArgument(), state,
                                                    depth + 1))
                    return true;
            }
            for (const Expr* arg : call->arguments()) {
                if (!arg) continue;
                if (expr_has_tainted_offset_subtree(arg, state, depth + 1)) return true;
                const QualType arg_ty = arg->getType().getNonReferenceType();
                if (arg_ty->isIntegralOrEnumerationType() &&
                    expr_is_sensitive(arg, state, depth + 1))
                    return true;
            }
            return false;
        }
        return false;
    }

    bool expr_has_tainted_offset_subtree(const Expr* expr, const CryptoState& state,
                                         unsigned depth = 0) const {
        if (!expr || depth > 16) return false;
        if (expr_has_tainted_pointer_offset(expr, state, depth + 1)) return true;
        expr = unwrap_value_wrappers(expr);
        while (expr) {
            if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr);
                cast && cast->getCastKind() == CK_NoOp) {
                expr = unwrap_value_wrappers(cast->getSubExpr());
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(expr)) {
                expr = unwrap_value_wrappers(mte->getSubExpr());
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
                expr = unwrap_value_wrappers(bte->getSubExpr());
            } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(expr)) {
                expr = unwrap_value_wrappers(fce->getSubExpr());
            } else {
                break;
            }
        }
        if (!expr) return false;
        auto has_subtree = [&](const FieldPath& root) {
            for (auto it = state.tainted_offset_fields.lower_bound({root.first, {}});
                 it != state.tainted_offset_fields.end() && it->first == root.first; ++it) {
                if (CryptoState::is_prefix(root.second, it->second) ||
                    CryptoState::is_prefix(it->second, root.second))
                    return true;
            }
            return false;
        };
        if (const auto* uop = dyn_cast<UnaryOperator>(expr)) {
            if (uop->getOpcode() == UO_Deref || uop->isIncrementDecrementOp())
                return expr_has_tainted_offset_subtree(uop->getSubExpr(), state, depth + 1);
        }
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr)) {
            return expr_has_tainted_offset_subtree(sub->getBase(), state, depth + 1);
        }
        if (const auto* list = dyn_cast<InitListExpr>(expr)) {
            const InitListExpr* sem = list->isSemanticForm() ? list : list->getSemanticForm();
            const InitListExpr* target = sem ? sem : list;
            for (const Expr* elem : target->inits()) {
                if (elem && expr_has_tainted_offset_subtree(elem, state, depth + 1)) return true;
            }
            return false;
        }
        if (const auto* paren = dyn_cast<CXXParenListInitExpr>(expr)) {
            for (const Expr* elem : paren->getInitExprs()) {
                if (elem && expr_has_tainted_offset_subtree(elem, state, depth + 1)) return true;
            }
            return false;
        }
        if (const auto* mem_expr = dyn_cast<MemberExpr>(expr)) {
            FieldPath path;
            bool crossed_array = false;
            if (member_path(mem_expr, path, depth + 1, &crossed_array)) {
                if (has_subtree(path)) return true;
                return false;
            }
            std::vector<const FieldDecl*> reversed_fields;
            const Expr* cur = mem_expr;
            while (const auto* m = dyn_cast_or_null<MemberExpr>(cur)) {
                if (m->isArrow()) break;
                const auto* f = dyn_cast<FieldDecl>(m->getMemberDecl());
                if (!f || reversed_fields.size() >= 16) break;
                reversed_fields.push_back(f->getCanonicalDecl());
                cur = unwrap_value_wrappers(m->getBase());
            }
            if (const auto* arrow = dyn_cast_or_null<MemberExpr>(cur);
                arrow && arrow->isArrow() && depth <= 8 &&
                !isa<CXXThisExpr>(arrow->getBase()->IgnoreParenImpCasts())) {
                if (const auto* f = dyn_cast<FieldDecl>(arrow->getMemberDecl())) {
                    reversed_fields.push_back(f->getCanonicalDecl());
                    std::vector<const FieldDecl*> tail(reversed_fields.rbegin(),
                                                       reversed_fields.rend());
                    std::set<WriteTarget> ptr_targets;
                    collect_pointer_expr_targets(arrow->getBase(), state, ptr_targets, depth + 1);
                    for (const WriteTarget& t : ptr_targets) {
                        FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                        if (!fp.first && fp.second.empty()) continue;
                        fp.second.insert(fp.second.end(), tail.begin(), tail.end());
                        if (has_subtree(fp)) return true;
                    }
                    return false;
                }
            }
            return cur && cur != expr &&
                   expr_has_tainted_offset_subtree(cur, state, depth + 1);
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                if (var->getType()->isReferenceType()) {
                    if (const Expr* ref_target = local_ref_target_expr(var, depth + 1)) {
                        if (expr_has_tainted_offset_subtree(ref_target, state, depth + 1))
                            return true;
                    } else if (auto it = state.ref_targets.find(var);
                               it != state.ref_targets.end()) {
                        for (const WriteTarget& t : it->second) {
                            const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                            if ((fp.first || !fp.second.empty()) && has_subtree(fp)) return true;
                        }
                    }
                }
                if (has_subtree({var, {}})) return true;
                if (const auto* canonical = canonical_local_var(var);
                    canonical && has_subtree({canonical, {}}))
                    return true;
            }
        }
        if (isa<CXXThisExpr>(expr) && has_subtree({nullptr, {}})) return true;
        if (expr->getType().getNonReferenceType()->isPointerType() && depth <= 8) {
            std::set<WriteTarget> ptr_targets;
            collect_pointer_expr_targets(expr, state, ptr_targets, depth + 1);
            for (const WriteTarget& t : ptr_targets) {
                const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                if ((fp.first || !fp.second.empty()) && has_subtree(fp)) return true;
            }
        }
        return false;
    }

    void check_branch_cond(const Expr* cond, const CryptoState& state, unsigned depth = 0) {
        if (!cond || depth > 24) return;
        const Expr* peeled = cond->IgnoreParens();
        if (const auto* ic = dyn_cast<ImplicitCastExpr>(peeled)) {
            if (ic->getCastKind() == CK_PointerToBoolean ||
                ic->getCastKind() == CK_MemberPointerToBoolean)
                return;
            check_branch_cond(ic->getSubExpr(), state, depth + 1);
            return;
        }
        if (const auto* ec = dyn_cast<ExplicitCastExpr>(peeled)) {
            if (ec->getType()->isBooleanType()) {
                check_branch_cond(ec->getSubExpr(), state, depth + 1);
                return;
            }
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(peeled); uop && uop->getOpcode() == UO_LNot) {
            check_branch_cond(uop->getSubExpr(), state, depth + 1);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(peeled)) {
            if (bin->getOpcode() == BO_LAnd || bin->getOpcode() == BO_LOr) {
                check_branch_cond(bin->getLHS(), state, depth + 1);
                bool lhs_value = false;
                const bool lhs_is_constant = !bin->getLHS()->isValueDependent() &&
                    bin->getLHS()->EvaluateAsBooleanCondition(lhs_value, context);
                const bool rhs_is_evaluated = !lhs_is_constant ||
                    (bin->getOpcode() == BO_LAnd ? lhs_value : !lhs_value);
                if (rhs_is_evaluated)
                    check_branch_cond(bin->getRHS(), state, depth + 1);
                return;
            }
            if (bin->isComparisonOp()) {
                if (is_ptr_null_comparison(bin) || is_secret_buffer_alias_check(bin, current_fn))
                    return;
                // When Rule A is active, it reports this comparison directly.
                if (!current_fn_is_ct) return;
                if (expr_is_sensitive(bin, state)) {
                    report(bin->getSourceRange(),
                           "secret-dependent branch condition on sensitive data");
                }
                return;
            }
            if (bin->getOpcode() == BO_Comma) {
                check_branch_cond(bin->getRHS(), state, depth + 1);
                return;
            }
        }
        if (const auto* op_call = dyn_cast<CXXOperatorCallExpr>(peeled);
            op_call && is_comparison_op_call(op_call)) {
            if (!current_fn_is_ct || is_ct_verdict_callee(op_call->getDirectCallee())) return;
            for (const Expr* arg : op_call->arguments()) {
                if (expr_is_sensitive(arg, state)) {
                    report(op_call->getSourceRange(),
                           "secret-dependent branch condition on sensitive data");
                    break;
                }
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(peeled)) {
            llvm::StringRef name;
            if (is_non_ct_compare_callee(call->getDirectCallee(), &name)) return;
        }
        if (peeled->getType()->isPointerType() || peeled->getType()->isMemberPointerType()) return;
        if (expr_is_sensitive(peeled, state)) {
            report(peeled->getSourceRange(), "secret-dependent branch condition on sensitive data");
        }
    }

    static bool is_direct_non_ct_compare_call(const Expr* expr) {
        expr = unwrap_value_wrappers(expr);
        const auto* call = dyn_cast_or_null<CallExpr>(expr);
        if (!call) return false;
        llvm::StringRef name;
        return is_non_ct_compare_callee(call->getDirectCallee(), &name);
    }

    void check_zero_loop_assign(const Stmt* stmt, const Expr* lhs, const Expr* rhs,
                                const CryptoState& state) {
        if (current_fn_is_secure_zero) return;
        if (!loop_zero_assigns.count(stmt)) return;
        if (!lhs || !rhs || !is_zero_constant_expr(rhs)) return;
        const Expr* target = lhs->IgnoreParens();
        // Volatile element writes are explicitly allowed as anti-DSE erasure.
        if (target->getType().isVolatileQualified()) return;
        const Expr* base = nullptr;
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(target)) {
            base = sub->getBase();
        } else if (const auto* uop = dyn_cast<UnaryOperator>(target);
                   uop && uop->getOpcode() == UO_Deref) {
            base = uop->getSubExpr();
        } else if (const auto* ref = dyn_cast<DeclRefExpr>(target)) {
            // Range-for reference element binding: `for (u8& b : buf) b = 0;`.
            if (const auto* v = dyn_cast<VarDecl>(ref->getDecl());
                v && v->getType()->isReferenceType() && !v->getType().getNonReferenceType().isVolatileQualified()) {
                if (expr_is_sensitive(target, state)) {
                    report(stmt->getSourceRange(),
                           "DSE-vulnerable non-volatile zeroing loop on sensitive buffer "
                           "(use volatile write or safecpp::secure_zero)");
                }
            }
            return;
        }
        if (!base) return;
        if (expr_is_sensitive(base, state)) {
            report(stmt->getSourceRange(),
                   "DSE-vulnerable non-volatile zeroing loop on sensitive buffer "
                   "(use volatile write or safecpp::secure_zero)");
        }
    }

    void check_stmt_rules(const Stmt* stmt, const CryptoState& state, unsigned depth = 0) {
        if (!stmt || depth > 32 || is_unevaluated_builtin_node(stmt)) return;
        // CFG keeps evaluated defaults as wrapper nodes whose expressions are not
        // exposed through ordinary Stmt children. Inspect the initializer only
        // when the wrapper itself appears in a reachable CFG statement.
        if (const auto* def_arg = dyn_cast<CXXDefaultArgExpr>(stmt)) {
            check_stmt_rules(def_arg->getExpr(), state, depth + 1);
            return;
        }
        if (const auto* def_init = dyn_cast<CXXDefaultInitExpr>(stmt)) {
            check_stmt_rules(def_init->getExpr(), state, depth + 1);
            return;
        }
        if (isa<LambdaExpr, UnaryExprOrTypeTraitExpr, CXXNoexceptExpr, RequiresExpr>(stmt)) return;
        if (const auto* typeid_expr = dyn_cast<CXXTypeidExpr>(stmt);
            typeid_expr && !typeid_expr->isTypeOperand() &&
            !typeid_expr->isPotentiallyEvaluated())
            return;
        if (const auto* choose = dyn_cast<ChooseExpr>(stmt)) {
            if (!choose->isConditionDependent())
                check_stmt_rules(choose->getChosenSubExpr(), state, depth + 1);
            return;
        }
        if (const auto* generic = dyn_cast<GenericSelectionExpr>(stmt)) {
            if (!generic->isResultDependent())
                check_stmt_rules(generic->getResultExpr(), state, depth + 1);
            return;
        }

        auto check_deref_ptr_offset = [&](const Expr* ptr) {
            if (!ptr || !ptr->getType()->isPointerType()) return;
            // Avoid duplicate diagnostics when child traversal already flags `&p[i]` / `&*p`
            // / `&p->field`.
            if (const Expr* addr_sub = safecpp_addr_of_operand(ptr->IgnoreParenImpCasts())) {
                const Expr* inner = addr_sub->IgnoreParenImpCasts();
                if (isa<ArraySubscriptExpr>(inner)) return;
                if (const auto* u = dyn_cast<UnaryOperator>(inner);
                    u && u->getOpcode() == UO_Deref)
                    return;
                if (const auto* m = dyn_cast<MemberExpr>(inner); m && m->isArrow()) return;
            }
            if (expr_has_tainted_pointer_offset(ptr, state)) {
                report(ptr->getSourceRange(),
                       "secret-dependent pointer offset dereference "
                       "(cache-timing side-channel)");
            }
        };

        if (const auto* op_call = dyn_cast<CXXOperatorCallExpr>(stmt)) {
            if (op_call->getOperator() == OO_Subscript && op_call->getNumArgs() >= 2) {
                // Argument zero is the object for a member operator[]. C++23
                // permits additional index arguments, all of which can affect
                // the accessed element.
                for (unsigned i = 1; i < op_call->getNumArgs(); ++i) {
                    if (expr_is_sensitive(op_call->getArg(i), state)) {
                        report(op_call->getArg(i)->getSourceRange(),
                               "secret-dependent array subscript (cache-timing side-channel)");
                    }
                }
            } else if (is_comparison_op_call(op_call) && !current_fn_is_ct &&
                       !is_ct_verdict_callee(op_call->getDirectCallee()) &&
                       !range_for_conds.count(op_call)) {
                bool any_sens = false;
                for (const Expr* arg : op_call->arguments())
                    if (expr_is_sensitive(arg, state)) any_sens = true;
                if (any_sens) {
                    report(op_call->getSourceRange(),
                           "non-constant-time comparison operator on sensitive data "
                           "(use safecpp::constant_time_equal or SAFECPP_CONSTANT_TIME)");
                }
            } else if (op_call->getOperator() == OO_Equal && op_call->getNumArgs() == 2) {
                check_zero_loop_assign(op_call, op_call->getArg(0), op_call->getArg(1), state);
            } else if (op_call->getOperator() == OO_Call && op_call->getNumArgs() >= 2) {
                // C++20 ranges algorithms are function objects. Clang represents
                // `std::ranges::equal(...)` / `fill(...)` as operator() calls,
                // with the function object in argument zero.
                const auto* object_ref = dyn_cast<DeclRefExpr>(
                    op_call->getArg(0)->IgnoreParenImpCasts());
                const auto* object_decl = object_ref
                                              ? dyn_cast<ValueDecl>(object_ref->getDecl())
                                              : nullptr;
                if (object_decl && is_in_namespace(object_decl, "ranges",
                                                   /*allow_inline_or_ranges=*/true) &&
                    is_in_namespace(object_decl, "std", /*allow_inline_or_ranges=*/true)) {
                    const llvm::StringRef object_name = object_decl->getName();
                    const bool is_compare = object_name == "equal" ||
                                            object_name == "lexicographical_compare" ||
                                            object_name == "lexicographical_compare_three_way";
                    const bool is_fill = object_name == "fill" || object_name == "fill_n";
                    if (is_compare && !is_ct_verdict_callee(op_call->getDirectCallee())) {
                        bool any_sens = false;
                        for (unsigned i = 1; i < op_call->getNumArgs(); ++i) {
                            if (expr_is_sensitive(op_call->getArg(i), state)) {
                                any_sens = true;
                                break;
                            }
                        }
                        if (any_sens) {
                            report(op_call->getSourceRange(),
                                   "non-constant-time comparison '" + object_name.str() +
                                       "' on sensitive data "
                                   "(use safecpp::constant_time_equal)");
                        }
                    } else if (is_fill && expr_is_sensitive(op_call->getArg(1), state)) {
                        report(op_call->getSourceRange(),
                               "DSE-vulnerable erasure '" + object_name.str() +
                                   "' on sensitive data "
                               "(use safecpp::secure_zero or safecpp::explicit_zero)");
                    }
                }
            }
        } else if (const auto* call = dyn_cast<CallExpr>(stmt)) {
            const FunctionDecl* callee = call->getDirectCallee();
            llvm::StringRef cmp_name;
            llvm::StringRef erase_name;
            if (is_non_ct_compare_callee(callee, &cmp_name)) {
                bool any_sens = false;
                if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                    if (expr_is_sensitive(mcall->getImplicitObjectArgument(), state))
                        any_sens = true;
                }
                for (const Expr* arg : call->arguments()) {
                    if (expr_is_sensitive(arg, state)) {
                        any_sens = true;
                        break;
                    }
                }
                if (any_sens) {
                    report(call->getSourceRange(),
                           "non-constant-time comparison '" + cmp_name.str() +
                               "' on sensitive data (use safecpp::constant_time_equal)");
                }
            } else if (is_dse_erasure_callee(callee, &erase_name) && call->getNumArgs() >= 1) {
                if (expr_is_sensitive(call->getArg(0), state)) {
                    report(call->getSourceRange(),
                           "DSE-vulnerable erasure '" + erase_name.str() +
                               "' on sensitive data (use safecpp::secure_zero or "
                               "safecpp::explicit_zero)");
                }
            }
            ByteWriteOp byte_op;
            if (match_byte_write_op(call, byte_op)) {
                if (!byte_op.count || !is_const_zero_offset(byte_op.count, context)) {
                    check_deref_ptr_offset(byte_op.dst);
                    check_deref_ptr_offset(byte_op.src);
                }
            } else if (callee && callee->getIdentifier() && !isa<CXXMethodDecl>(callee)) {
                const llvm::StringRef name = callee->getName();
                const unsigned n = call->getNumArgs();
                auto count_is_zero = [&](unsigned idx) {
                    return idx < n && is_const_zero_offset(call->getArg(idx), context);
                };
                if (is_secure_zero_callee(callee)) {
                    bool zero_len = false;
                    if (is_secure_zero_name(callee) &&
                        (name == "memset_explicit" || name == "__builtin_memset_explicit"))
                        zero_len = count_is_zero(2);
                    else if (is_secure_zero_name(callee) && name == "memset_s")
                        zero_len = count_is_zero(3);
                    else if (n >= 2 && call->getArg(1)->getType()->isIntegralOrEnumerationType())
                        zero_len = count_is_zero(1);
                    if (!zero_len && n >= 1) check_deref_ptr_offset(call->getArg(0));
                } else if (is_in_namespace(callee, "safecpp") && name == "constant_time_equal") {
                    if (n >= 3 && !count_is_zero(2)) {
                        check_deref_ptr_offset(call->getArg(0));
                        check_deref_ptr_offset(call->getArg(1));
                    }
                } else if (is_in_namespace(callee, "safecpp") && name == "constant_time_is_zero") {
                    if (n >= 2 && !count_is_zero(1)) check_deref_ptr_offset(call->getArg(0));
                } else if (callee->getBuiltinID() != 0 || callee->isExternC() ||
                           is_in_std_or_ranges(callee) ||
                           callee->getEnclosingNamespaceContext()->isTranslationUnit()) {
                    if (name == "memccpy" || name == "__builtin_memccpy" ||
                        name == "__builtin___memccpy_chk") {
                        if (n >= 4 && !count_is_zero(3)) {
                            check_deref_ptr_offset(call->getArg(0));
                            check_deref_ptr_offset(call->getArg(1));
                        }
                    } else if (name == "memchr" || name == "__builtin_memchr" ||
                               name == "wmemchr" || name == "memrchr" ||
                               name == "__builtin_memrchr") {
                        if (n >= 3 && !count_is_zero(2)) check_deref_ptr_offset(call->getArg(0));
                    } else if (name == "memcmp" || name == "__builtin_memcmp" ||
                               name == "__builtin___memcmp_chk" || name == "wmemcmp" ||
                               name == "bcmp" || name == "__builtin_bcmp" || name == "strncmp" ||
                               name == "__builtin_strncmp" || name == "strncasecmp" ||
                               name == "__builtin_strncasecmp" || name == "memicmp" ||
                               name == "CRYPTO_memcmp" || name == "sodium_memcmp" ||
                               name == "timingsafe_bcmp" || name == "timingsafe_memcmp" ||
                               name == "mbedtls_ct_memcmp") {
                        if (n >= 3 && !count_is_zero(2)) {
                            check_deref_ptr_offset(call->getArg(0));
                            check_deref_ptr_offset(call->getArg(1));
                        }
                    } else if (name == "strnlen" || name == "__builtin_strnlen") {
                        if (n >= 2 && !count_is_zero(1)) check_deref_ptr_offset(call->getArg(0));
                    } else if (name == "strcmp" || name == "__builtin_strcmp" ||
                               name == "strcasecmp" || name == "__builtin_strcasecmp" ||
                               name == "strstr" || name == "__builtin_strstr") {
                        if (n >= 2) {
                            check_deref_ptr_offset(call->getArg(0));
                            check_deref_ptr_offset(call->getArg(1));
                        }
                    } else if (name == "strlen" || name == "__builtin_strlen" || name == "wcslen" ||
                               name == "strchr" || name == "__builtin_strchr" || name == "strrchr" ||
                               name == "__builtin_strrchr") {
                        if (n >= 1) check_deref_ptr_offset(call->getArg(0));
                    }
                }
            }
        } else if (const auto* bin = dyn_cast<BinaryOperator>(stmt)) {
            if (bin->getOpcode() == BO_Assign) {
                check_zero_loop_assign(bin, bin->getLHS(), bin->getRHS(), state);
            } else if (bin->getOpcode() == BO_PtrMemI) {
                if (expr_has_tainted_pointer_offset(bin->getLHS(), state)) {
                    report(bin->getSourceRange(),
                           "secret-dependent pointer offset dereference "
                           "(cache-timing side-channel)");
                }
            } else if (bin->isComparisonOp()) {
                if (!current_fn_is_ct && !range_for_conds.count(bin) &&
                    !is_ptr_null_comparison(bin) &&
                    !is_secret_buffer_alias_check(bin, current_fn)) {
                    const bool lhs_is_cmp_call = is_direct_non_ct_compare_call(bin->getLHS());
                    const bool rhs_is_cmp_call = is_direct_non_ct_compare_call(bin->getRHS());
                    const bool lhs_sens =
                        !lhs_is_cmp_call && expr_is_sensitive(bin->getLHS(), state);
                    const bool rhs_sens =
                        !rhs_is_cmp_call && expr_is_sensitive(bin->getRHS(), state);
                    if (lhs_sens || rhs_sens) {
                        report(bin->getSourceRange(),
                               "non-constant-time comparison operator on sensitive data "
                               "(use safecpp::constant_time_equal or SAFECPP_CONSTANT_TIME)");
                    }
                }
            }
        } else if (const auto* sub = dyn_cast<ArraySubscriptExpr>(stmt)) {
            const Expr* sub_base = sub->getBase()->IgnoreParenImpCasts();
            bool is_ptr_array_elem_read = false;
            if ((sub->getType()->isPointerType() || sub->getType()->isArrayType()) &&
                sub_base->getType()->isArrayType()) {
                const Expr* root = sub_base;
                for (unsigned step = 0; step < 8; ++step) {
                    const auto* inner = dyn_cast<ArraySubscriptExpr>(root);
                    if (!inner) break;
                    const Expr* inner_base = inner->getBase()->IgnoreParenImpCasts();
                    if (!inner_base->getType()->isArrayType()) break;
                    root = inner_base;
                }
                FieldPath base_path;
                bool base_crossed_array = false;
                is_ptr_array_elem_read =
                    (isa<DeclRefExpr>(root) && isa<VarDecl>(cast<DeclRefExpr>(root)->getDecl())) ||
                    (isa<MemberExpr>(root) &&
                     member_path(root, base_path, 0, &base_crossed_array));
            }
            if (expr_is_sensitive(sub->getIdx(), state)) {
                report(sub->getIdx()->getSourceRange(),
                       "secret-dependent array subscript (cache-timing side-channel)");
            } else if (!is_ptr_array_elem_read &&
                       expr_has_tainted_pointer_offset(sub->getBase(), state)) {
                report(sub->getSourceRange(),
                       "secret-dependent pointer offset dereference "
                       "(cache-timing side-channel)");
            }
        } else if (const auto* uop = dyn_cast<UnaryOperator>(stmt);
                   uop && uop->getOpcode() == UO_Deref) {
            if (expr_has_tainted_pointer_offset(uop->getSubExpr(), state)) {
                report(uop->getSourceRange(),
                       "secret-dependent pointer offset dereference "
                       "(cache-timing side-channel)");
            }
        } else if (const auto* mem = dyn_cast<MemberExpr>(stmt); mem && mem->isArrow()) {
            if (expr_has_tainted_pointer_offset(mem->getBase(), state)) {
                report(mem->getSourceRange(),
                       "secret-dependent pointer offset dereference "
                       "(cache-timing side-channel)");
            }
        } else if (const auto* ae = dyn_cast<AtomicExpr>(stmt)) {
            check_deref_ptr_offset(ae->getPtr());
            const StringRef op = ae->getOpAsString();
            const bool val1_is_ptr = ae->isCmpXChg() || op == "__atomic_load" ||
                                     op == "__scoped_atomic_load" || op == "__atomic_store" ||
                                     op == "__scoped_atomic_store" || op == "__atomic_exchange" ||
                                     op == "__scoped_atomic_exchange";
            if (ae->hasVal1Operand() && val1_is_ptr) check_deref_ptr_offset(ae->getVal1());
            const bool val2_is_ptr =
                op == "__atomic_exchange" || op == "__scoped_atomic_exchange" ||
                op == "__atomic_compare_exchange" || op == "__scoped_atomic_compare_exchange";
            if (val2_is_ptr) check_deref_ptr_offset(ae->getVal2());
        } else if (const auto* ne = dyn_cast<CXXNewExpr>(stmt)) {
            if (is_reserved_global_placement_new(ne) && ne->getNumPlacementArgs() > 0)
                check_deref_ptr_offset(ne->getPlacementArg(0));
        } else if (const auto* cond = dyn_cast<ConditionalOperator>(stmt)) {
            check_branch_cond(cond->getCond(), state);
        } else if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(stmt)) {
            check_branch_cond(bcond->getCond(), state);
        }

        // CFG elements can contain the whole conditional expression even though
        // the CFG only evaluates one of its constant-selected arms. Keep the
        // condition itself visible to the branch checker, but don't diagnose
        // operations in an arm (or short-circuit RHS) that cannot execute.
        if (const auto* cond = dyn_cast<ConditionalOperator>(stmt)) {
            bool condition_value = false;
            const bool is_constant = !cond->getCond()->isValueDependent() &&
                cond->getCond()->EvaluateAsBooleanCondition(condition_value, context);
            check_stmt_rules(cond->getCond(), state, depth + 1);
            if (!is_constant || condition_value)
                check_stmt_rules(cond->getTrueExpr(), state, depth + 1);
            if (!is_constant || !condition_value)
                check_stmt_rules(cond->getFalseExpr(), state, depth + 1);
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(stmt)) {
            bool condition_value = false;
            const bool is_constant = !bcond->getCond()->isValueDependent() &&
                bcond->getCond()->EvaluateAsBooleanCondition(condition_value, context);
            check_stmt_rules(bcond->getCommon(), state, depth + 1);
            if (!is_constant || !condition_value)
                check_stmt_rules(bcond->getFalseExpr(), state, depth + 1);
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(stmt);
            bin && (bin->getOpcode() == BO_LAnd || bin->getOpcode() == BO_LOr)) {
            bool lhs_value = false;
            const bool lhs_is_constant = !bin->getLHS()->isValueDependent() &&
                bin->getLHS()->EvaluateAsBooleanCondition(lhs_value, context);
            check_stmt_rules(bin->getLHS(), state, depth + 1);
            const bool rhs_is_evaluated = !lhs_is_constant ||
                (bin->getOpcode() == BO_LAnd ? lhs_value : !lhs_value);
            if (rhs_is_evaluated) check_stmt_rules(bin->getRHS(), state, depth + 1);
            return;
        }

        for (const Stmt* child : stmt->children()) {
            if (child) check_stmt_rules(child, state, depth + 1);
        }
    }

    void record_enclosing_taint_write(const FieldPath& fp) {
        if (!current_fn) return;
        const auto* method = dyn_cast<CXXMethodDecl>(current_fn);
        if (!method || !method->getParent() || !method->getParent()->isLambda()) return;
        if (fp.first == nullptr) {
            if (!fp.second.empty()) enclosing_tainted_writes.insert(fp);
        } else if (fp.first->hasLocalStorage() && fp.first->getDeclContext() != current_fn) {
            enclosing_tainted_writes.insert(fp);
        }
    }

    void taint_write_targets(llvm::ArrayRef<WriteTarget> targets, CryptoState& state) {
        for (const WriteTarget& t : targets) {
            if (t.is_field) {
                const FieldPath norm = truncate_at_union_boundary(t.field);
                if (norm.first && norm.second.empty()) {
                    state.vars.insert(norm.first);
                    record_enclosing_taint_write(norm);
                } else {
                    state.fields.insert(norm);
                    record_enclosing_taint_write(norm);
                }
            } else if (t.var) {
                state.vars.insert(t.var);
                record_enclosing_taint_write({t.var, {}});
            }
        }
    }

    void record_enclosing_ptr_mutation(const WriteTarget& t) {
        if (!current_fn) return;
        const auto* method = dyn_cast<CXXMethodDecl>(current_fn);
        if (!method || !method->getParent() || !method->getParent()->isLambda()) return;
        QualType ty;
        FieldPath fp;
        if (t.is_field) {
            if (t.field.second.empty()) return;
            if (t.field.first &&
                (!t.field.first->hasLocalStorage() || t.field.first->getDeclContext() == current_fn))
                return;
            ty = t.field.second.back()->getType();
            fp = t.field;
        } else if (t.var) {
            if (!t.var->hasLocalStorage() || t.var->getDeclContext() == current_fn) return;
            ty = t.var->getType();
            fp = {t.var, {}};
        } else {
            return;
        }
        if (ty.isNull()) return;
        ty = ty.getNonReferenceType();
        if (ty->isArrayType()) ty = context.getBaseElementType(ty);
        if (!ty->isPointerType() && !ty->isRecordType()) return;
        enclosing_ptr_mutations.insert(std::move(fp));
    }

    void add_tainted_offset_path(const FieldPath& fp, CryptoState& state) {
        const FieldPath norm = truncate_at_union_boundary(fp);
        if (!norm.first && norm.second.empty()) {
            if (fp.first == nullptr && !fp.second.empty()) {
                state.tainted_offset_fields.insert(norm);
                enclosing_tainted_offset_writes.insert(norm);
            }
            return;
        }
        if (norm.second.empty()) {
            state.tainted_offset_vars.insert(norm.first);
            if (norm.first->hasLocalStorage() && current_fn &&
                norm.first->getDeclContext() != current_fn)
                enclosing_tainted_offset_writes.insert(norm);
        } else {
            state.tainted_offset_fields.insert(norm);
            if (norm.first == nullptr || (norm.first->hasLocalStorage() && current_fn &&
                                          norm.first->getDeclContext() != current_fn))
                enclosing_tainted_offset_writes.insert(norm);
        }
    }

    static bool asm_has_memory_clobber(const AsmStmt* asm_stmt) {
        if (!asm_stmt) return false;
        for (unsigned i = 0; i < asm_stmt->getNumClobbers(); ++i)
            if (asm_stmt->getClobber(i) == "memory") return true;
        return false;
    }

    static bool asm_may_write_through_input(const AsmStmt* asm_stmt) {
        if (!asm_has_memory_clobber(asm_stmt)) return false;
        for (unsigned i = 0; i < asm_stmt->getNumInputs(); ++i) {
            const Expr* input = asm_stmt->getInputExpr(i);
            if (input && input->getType()->isPointerType()) return true;
        }
        return false;
    }

    void dirty_write_targets(llvm::ArrayRef<WriteTarget> targets, CryptoState& state) {
        if (current_fn_is_secure_zero) return;
        for (const WriteTarget& t : targets) {
            record_enclosing_ptr_mutation(t);
            const VarDecl* v = t.is_field ? t.field.first : t.var;
            if (!v) continue;
            if (is_rule_d_tracked_local(v)) {
                state.dirty_locals.insert(v);
            } else if (v->hasLocalStorage() && current_fn && v->getDeclContext() != current_fn) {
                enclosing_dirty_writes.insert(v);
            }
        }
    }

    void clear_taint_strong(const WriteTarget& t, CryptoState& state) const {
        if (t.is_weak || t.via_indirection) return;
        if (t.is_field) {
            if (!field_path_enters_union(t.field)) state.erase_field_subtree(t.field);
        } else if (t.var && !is_intrinsically_sensitive_decl(t.var)) {
            state.vars.erase(t.var);
            state.erase_all_fields_for(t.var);
        }
    }

    void copy_tainted_offset_subtree(const FieldPath& src, const FieldPath& dst,
                                     const CryptoState& src_state, CryptoState& dst_state) const {
        auto insert_tainted_offset = [&](const FieldPath& fp) {
            const FieldPath norm = truncate_at_union_boundary(fp);
            if (!norm.first && norm.second.empty()) {
                if (fp.first == nullptr && !fp.second.empty())
                    dst_state.tainted_offset_fields.insert(norm);
                return;
            }
            if (norm.second.empty())
                dst_state.tainted_offset_vars.insert(norm.first);
            else
                dst_state.tainted_offset_fields.insert(norm);
        };
        auto insert_whole_dst_tainted = [&]() {
            const FieldPath dst_norm = truncate_at_union_boundary(dst);
            insert_tainted_offset(dst);
            // If copying out of a tainted union/ancestor into a non-union record
            // variable, also record `{dst, {}}` in `tainted_offset_fields` so
            // member reads like `*x.p` match via prefix lookup.
            if (dst_norm.first && dst_norm.second.empty() && !src.second.empty())
                dst_state.tainted_offset_fields.insert(dst_norm);
        };
        const FieldPath src_norm = truncate_at_union_boundary(src);
        if (src_norm.first && src_norm.second.empty() &&
            src_state.tainted_offset_vars.count(src_norm.first) != 0) {
            insert_whole_dst_tainted();
        }
        for (auto it = src_state.tainted_offset_fields.lower_bound({src_norm.first, {}});
             it != src_state.tainted_offset_fields.end() && it->first == src_norm.first; ++it) {
            if (CryptoState::is_prefix(it->second, src_norm.second)) {
                insert_whole_dst_tainted();
                continue;
            }
            if (!CryptoState::is_prefix(src_norm.second, it->second)) continue;
            std::vector<const FieldDecl*> mapped = dst.second;
            mapped.insert(mapped.end(), it->second.begin() + src_norm.second.size(),
                          it->second.end());
            insert_tainted_offset({dst.first, std::move(mapped)});
        }
    }

    void collect_ptr_array_init(const Expr* init, const CryptoState& src_state,
                                std::set<WriteTarget>& merged, bool& all_ok,
                                bool& any_tainted_offset, unsigned& leaf_count,
                                unsigned depth = 0) const {
        if (!init || depth > 16) {
            all_ok = false;
            return;
        }
        const Expr* expr = unwrap_value_wrappers(init);
        while (const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(expr)) {
            if (cast->getCastKind() != CK_NoOp) break;
            expr = unwrap_value_wrappers(cast->getSubExpr());
        }
        if (!expr) {
            all_ok = false;
            return;
        }
        if (const auto* list = dyn_cast<InitListExpr>(expr)) {
            const InitListExpr* sem = list->isSemanticForm() ? list : list->getSemanticForm();
            const InitListExpr* target = sem ? sem : list;
            for (const Expr* elem : target->inits()) {
                if (elem)
                    collect_ptr_array_init(elem, src_state, merged, all_ok, any_tainted_offset,
                                           leaf_count, depth + 1);
                else
                    all_ok = false;
            }
            if (const Expr* filler = target->getArrayFiller()) {
                collect_ptr_array_init(filler, src_state, merged, all_ok, any_tainted_offset,
                                       leaf_count, depth + 1);
            }
            return;
        }
        if (const auto* paren = dyn_cast<CXXParenListInitExpr>(expr)) {
            for (const Expr* elem : paren->getInitExprs()) {
                if (elem)
                    collect_ptr_array_init(elem, src_state, merged, all_ok, any_tainted_offset,
                                           leaf_count, depth + 1);
                else
                    all_ok = false;
            }
            if (const Expr* filler = paren->getArrayFiller()) {
                collect_ptr_array_init(filler, src_state, merged, all_ok, any_tainted_offset,
                                       leaf_count, depth + 1);
            }
            return;
        }
        ++leaf_count;
        std::set<WriteTarget> elem_targets;
        if (!collect_pointer_expr_targets(expr, src_state, elem_targets) || elem_targets.empty())
            all_ok = false;
        merged.insert(elem_targets.begin(), elem_targets.end());
        if (expr_has_tainted_pointer_offset(expr, src_state)) any_tainted_offset = true;
    }

    void apply_record_tainted_offset_fields(const Expr* init, const FieldPath& dst,
                                            const CryptoState& src_state, CryptoState& dst_state,
                                            bool strong, unsigned depth = 0) {
        if (!init || depth > 16) return;
        if (strong) {
            if (dst.second.empty())
                dst_state.erase_all_tainted_offset_fields_for(dst.first);
            else if (!field_path_enters_union(dst))
                dst_state.erase_tainted_offset_fields_subtree(dst);
        }
        auto insert_tainted_offset = [&](const FieldPath& fp) {
            const FieldPath norm = truncate_at_union_boundary(fp);
            if (!norm.first && norm.second.empty()) {
                if (fp.first == nullptr && !fp.second.empty())
                    dst_state.tainted_offset_fields.insert(norm);
                return;
            }
            if (norm.second.empty())
                dst_state.tainted_offset_vars.insert(norm.first);
            else
                dst_state.tainted_offset_fields.insert(norm);
        };
        auto apply_field_init = [&](const FieldDecl* field, const Expr* field_init) {
            if (!field || !field_init) return;
            FieldPath child = dst;
            child.second.push_back(field->getCanonicalDecl());
            if (field->getType()->isPointerType()) {
                if (expr_has_tainted_pointer_offset(field_init, src_state))
                    insert_tainted_offset(child);
            } else if (field->getType()->isArrayType() &&
                       context.getBaseElementType(field->getType())->isPointerType()) {
                std::set<WriteTarget> unused_targets;
                bool all_ok = true;
                bool any_offset = false;
                unsigned leaf_count = 0;
                collect_ptr_array_init(field_init, src_state, unused_targets, all_ok, any_offset,
                                       leaf_count);
                if (any_offset) insert_tainted_offset(child);
            } else if (field->getType()->isRecordType() ||
                       (field->getType()->isArrayType() &&
                        context.getBaseElementType(field->getType())->isRecordType())) {
                apply_record_tainted_offset_fields(field_init, child, src_state, dst_state,
                                                   /*strong=*/false, depth + 1);
            }
        };
        const Expr* expr = unwrap_value_wrappers(init);
        while (expr) {
            if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr);
                cast && cast->getCastKind() == CK_NoOp) {
                expr = unwrap_value_wrappers(cast->getSubExpr());
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(expr)) {
                expr = unwrap_value_wrappers(mte->getSubExpr());
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
                expr = unwrap_value_wrappers(bte->getSubExpr());
            } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(expr)) {
                expr = unwrap_value_wrappers(fce->getSubExpr());
            } else {
                break;
            }
        }
        if (!expr) return;
        if (const auto* list = dyn_cast<InitListExpr>(expr)) {
            const InitListExpr* sem = list->isSemanticForm() ? list : list->getSemanticForm();
            const InitListExpr* target = sem ? sem : list;
            if (target->getType()->isArrayType()) {
                for (const Expr* elem : target->inits()) {
                    if (elem)
                        apply_record_tainted_offset_fields(elem, dst, src_state, dst_state,
                                                           /*strong=*/false, depth + 1);
                }
                if (const Expr* filler = target->getArrayFiller()) {
                    apply_record_tainted_offset_fields(filler, dst, src_state, dst_state,
                                                       /*strong=*/false, depth + 1);
                }
                return;
            }
            const auto* rec = target->getType()->getAsCXXRecordDecl();
            const auto* def = rec ? rec->getDefinition() : nullptr;
            if (!def) return;
            if (def->isUnion()) {
                if (target->getNumInits() > 0) {
                    const FieldDecl* uf = target->getInitializedFieldInUnion();
                    if (!uf) {
                        for (const auto* field : def->fields()) {
                            if (!field->isUnnamedBitField()) {
                                uf = field;
                                break;
                            }
                        }
                    }
                    apply_field_init(uf, target->getInit(0));
                }
                return;
            }
            unsigned idx = 0;
            for (unsigned b = 0; b < def->getNumBases() && idx < target->getNumInits(); ++b) {
                apply_record_tainted_offset_fields(target->getInit(idx++), dst, src_state,
                                                   dst_state, /*strong=*/false, depth + 1);
            }
            for (const auto* field : def->fields()) {
                if (field->isUnnamedBitField() || idx >= target->getNumInits()) continue;
                apply_field_init(field, target->getInit(idx++));
            }
            return;
        }
        if (const auto* paren = dyn_cast<CXXParenListInitExpr>(expr)) {
            if (paren->getType()->isArrayType()) {
                for (const Expr* elem : paren->getInitExprs()) {
                    if (elem)
                        apply_record_tainted_offset_fields(elem, dst, src_state, dst_state,
                                                           /*strong=*/false, depth + 1);
                }
                if (const Expr* filler = paren->getArrayFiller()) {
                    apply_record_tainted_offset_fields(filler, dst, src_state, dst_state,
                                                       /*strong=*/false, depth + 1);
                }
                return;
            }
            const auto* rec = paren->getType()->getAsCXXRecordDecl();
            const auto* def = rec ? rec->getDefinition() : nullptr;
            if (!def) return;
            const auto inits = paren->getInitExprs();
            if (def->isUnion()) {
                if (!inits.empty()) {
                    const FieldDecl* uf = nullptr;
                    for (const auto* field : def->fields()) {
                        if (!field->isUnnamedBitField()) {
                            uf = field;
                            break;
                        }
                    }
                    apply_field_init(uf, inits[0]);
                }
                return;
            }
            unsigned idx = 0;
            for (unsigned b = 0; b < def->getNumBases() && idx < inits.size(); ++b) {
                apply_record_tainted_offset_fields(inits[idx++], dst, src_state, dst_state,
                                                   /*strong=*/false, depth + 1);
            }
            for (const auto* field : def->fields()) {
                if (field->isUnnamedBitField() || idx >= inits.size()) continue;
                apply_field_init(field, inits[idx++]);
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const auto* cd = ctor->getConstructor();
            if (cd && ctor->getNumArgs() == 1 &&
                (cd->isCopyConstructor() || cd->isMoveConstructor())) {
                apply_record_tainted_offset_fields(ctor->getArg(0), dst, src_state, dst_state,
                                                   /*strong=*/false, depth + 1);
                return;
            }
            if (cd && (has_annot(cd, "safecpp.redacted") || is_ct_verdict_callee(cd) ||
                       is_secure_zero_name(cd)))
                return;
            // A record construction expression does not expose default member
            // initializers as ordinary arguments. Read the constructor's
            // initializer list so in-class pointer initializers retain their
            // offset taint in the constructed record.
            if (cd) {
                for (const CXXCtorInitializer* ctor_init : cd->inits()) {
                    if (ctor_init && ctor_init->isMemberInitializer() &&
                        isa<CXXDefaultInitExpr>(ctor_init->getInit())) {
                        apply_field_init(ctor_init->getAnyMember(), ctor_init->getInit());
                    }
                }
            }
            bool any_offset_or_sens_int = false;
            for (const Expr* arg : ctor->arguments()) {
                if (!arg) continue;
                if (expr_has_tainted_pointer_offset(arg, src_state, depth + 1)) {
                    any_offset_or_sens_int = true;
                    break;
                }
                const QualType arg_ty = arg->getType().getNonReferenceType();
                if (arg_ty->isIntegralOrEnumerationType() &&
                    expr_is_sensitive(arg, src_state, depth + 1)) {
                    any_offset_or_sens_int = true;
                    break;
                }
            }
            if (any_offset_or_sens_int) {
                const QualType dst_ty = expr->getType().getNonReferenceType();
                if (dst_ty->isRecordType())
                    add_record_ptr_field_offsets(dst, dst_ty, dst_state);
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && (has_annot(callee, "safecpp.redacted") || is_ct_verdict_callee(callee) ||
                           is_secure_zero_name(callee)))
                return;
            bool any_offset_or_sens_int = false;
            if (const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
                method && method->getParent() && method->getParent()->isLambda() &&
                lambda_returns_tainted_offset.count(method->getParent()) != 0) {
                any_offset_or_sens_int = true;
            }
            if (!any_offset_or_sens_int) {
                if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                    if (const Expr* obj = mcall->getImplicitObjectArgument()) {
                        if (expr_has_tainted_offset_subtree(obj, src_state, depth + 1))
                            any_offset_or_sens_int = true;
                    }
                }
            }
            if (!any_offset_or_sens_int) {
                const unsigned arg_offset =
                    isa<CXXOperatorCallExpr>(call) && isa_and_nonnull<CXXMethodDecl>(callee) &&
                            !cast<CXXMethodDecl>(callee)->isStatic()
                        ? 1
                        : 0;
                for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                    const Expr* arg = call->getArg(i);
                    if (!arg) continue;
                    if (i < arg_offset) {
                        if (expr_has_tainted_offset_subtree(arg, src_state, depth + 1)) {
                            any_offset_or_sens_int = true;
                            break;
                        }
                        continue;
                    }
                    if (expr_has_tainted_pointer_offset(arg, src_state, depth + 1) ||
                        expr_has_tainted_offset_subtree(arg, src_state, depth + 1)) {
                        any_offset_or_sens_int = true;
                        break;
                    }
                    const QualType arg_ty = arg->getType().getNonReferenceType();
                    if (arg_ty->isIntegralOrEnumerationType() &&
                        expr_is_sensitive(arg, src_state, depth + 1)) {
                        any_offset_or_sens_int = true;
                        break;
                    }
                }
            }
            if (any_offset_or_sens_int) {
                const QualType dst_ty = expr->getType().getNonReferenceType();
                if (dst_ty->isRecordType())
                    add_record_ptr_field_offsets(dst, dst_ty, dst_state);
            }
            return;
        }
        FieldPath src_path;
        if (bool crossed_array = false; member_path(expr, src_path, depth + 1, &crossed_array)) {
            copy_tainted_offset_subtree(src_path, dst, src_state, dst_state);
            return;
        }
        if (const VarDecl* src_var = direct_var(expr)) {
            copy_tainted_offset_subtree({src_var, {}}, dst, src_state, dst_state);
        }
    }

    void copy_ptr_targets_subtree(const FieldPath& src, const FieldPath& dst,
                                  const CryptoState& src_state, CryptoState& dst_state,
                                  bool weaken = false) const {
        for (auto it = src_state.ptr_targets.lower_bound({src.first, {}});
             it != src_state.ptr_targets.end() && it->first.first == src.first; ++it) {
            if (!CryptoState::is_prefix(src.second, it->first.second)) continue;
            std::vector<const FieldDecl*> mapped = dst.second;
            mapped.insert(mapped.end(), it->first.second.begin() + src.second.size(),
                          it->first.second.end());
            FieldPath dst_key{dst.first, std::move(mapped)};
            auto& target_set = dst_state.ptr_targets[dst_key];
            if (weaken) {
                for (WriteTarget wt : it->second) {
                    wt.is_weak = true;
                    wt.via_indirection = true;
                    target_set.insert(std::move(wt));
                }
                dst_state.ptr_unknown.insert(dst_key);
            } else {
                target_set.insert(it->second.begin(), it->second.end());
            }
        }
        for (auto it = src_state.ptr_unknown.lower_bound({src.first, {}});
             it != src_state.ptr_unknown.end() && it->first == src.first; ++it) {
            if (!CryptoState::is_prefix(src.second, it->second)) continue;
            std::vector<const FieldDecl*> mapped = dst.second;
            mapped.insert(mapped.end(), it->second.begin() + src.second.size(), it->second.end());
            dst_state.ptr_unknown.emplace(dst.first, std::move(mapped));
        }
        for (auto it = src_state.ref_field_targets.lower_bound({src.first, {}});
             it != src_state.ref_field_targets.end() && it->first.first == src.first; ++it) {
            if (!CryptoState::is_prefix(src.second, it->first.second)) continue;
            std::vector<const FieldDecl*> mapped = dst.second;
            mapped.insert(mapped.end(), it->first.second.begin() + src.second.size(),
                          it->first.second.end());
            FieldPath dst_key{dst.first, std::move(mapped)};
            auto& target_set = dst_state.ref_field_targets[dst_key];
            if (weaken) {
                for (WriteTarget wt : it->second) {
                    wt.is_weak = true;
                    wt.via_indirection = true;
                    target_set.insert(std::move(wt));
                }
                dst_state.ref_field_unknown.insert(dst_key);
            } else {
                target_set.insert(it->second.begin(), it->second.end());
            }
        }
        for (auto it = src_state.ref_field_unknown.lower_bound({src.first, {}});
             it != src_state.ref_field_unknown.end() && it->first == src.first; ++it) {
            if (!CryptoState::is_prefix(src.second, it->second)) continue;
            std::vector<const FieldDecl*> mapped = dst.second;
            mapped.insert(mapped.end(), it->second.begin() + src.second.size(), it->second.end());
            dst_state.ref_field_unknown.emplace(dst.first, std::move(mapped));
        }
    }

    struct CallArgTargets {
        std::set<WriteTarget> mut_ptr;
        std::set<WriteTarget> all_ptr;
        std::set<WriteTarget> mut_ref;
        std::set<WriteTarget> all_ref;
        bool empty() const {
            return mut_ptr.empty() && all_ptr.empty() && mut_ref.empty() && all_ref.empty();
        }
    };

    void collect_call_arg_ptr_targets(llvm::ArrayRef<const Expr*> args,
                                      const FunctionDecl* callee, const CryptoState& src_state,
                                      CallArgTargets& out, unsigned depth = 0,
                                      unsigned skip_idx = ~0u,
                                      const FunctionProtoType* proto = nullptr) const {
        if (depth > 8) return;
        const unsigned num_params =
            callee ? callee->getNumParams() : (proto ? proto->getNumParams() : 0);
        for (unsigned i = 0; i < args.size(); ++i) {
            if (i == skip_idx) continue;
            const Expr* arg = args[i];
            if (!arg) continue;
            const QualType pt =
                (i < num_params && (callee || proto))
                    ? (callee ? callee->getParamDecl(i)->getType() : proto->getParamType(i))
                    : arg->getType();
            const QualType non_ref = pt.getNonReferenceType();
            const bool is_mut_ptr = pt->isPointerType() &&
                                    !pt->getPointeeType().isConstQualified() &&
                                    !pt->isFunctionPointerType();
            const bool is_const_ptr = pt->isPointerType() &&
                                      pt->getPointeeType().isConstQualified() &&
                                      !pt->isFunctionPointerType();
            const bool is_mut_ref = pt->isReferenceType() && !non_ref.isConstQualified();
            if (pt->isReferenceType()) {
                llvm::SmallVector<WriteTarget, 4> wt;
                collect_write_targets(arg, src_state, wt, depth + 1);
                out.all_ref.insert(wt.begin(), wt.end());
                if (is_mut_ref) out.mut_ref.insert(wt.begin(), wt.end());
            }
            if (is_mut_ptr || is_const_ref_to_mut_ptr(pt)) {
                std::set<WriteTarget> tmp;
                collect_pointer_expr_targets(arg, src_state, tmp, depth + 1);
                out.mut_ptr.insert(tmp.begin(), tmp.end());
                out.all_ptr.insert(tmp.begin(), tmp.end());
            } else if (is_const_ptr) {
                std::set<WriteTarget> tmp;
                collect_pointer_expr_targets(arg, src_state, tmp, depth + 1);
                out.all_ptr.insert(tmp.begin(), tmp.end());
            } else if (is_mut_ref) {
                if (non_ref->isPointerType()) {
                    std::set<WriteTarget> tmp;
                    collect_pointer_expr_targets(arg, src_state, tmp, depth + 1);
                    out.all_ptr.insert(tmp.begin(), tmp.end());
                    if (!non_ref->getPointeeType().isConstQualified())
                        out.mut_ptr.insert(tmp.begin(), tmp.end());
                } else if (non_ref->isRecordType()) {
                    std::set<WriteTarget> tmp;
                    collect_receiver_mutable_targets(arg, src_state, tmp, depth + 1);
                    out.mut_ptr.insert(tmp.begin(), tmp.end());
                    out.all_ptr.insert(tmp.begin(), tmp.end());
                }
            } else if (non_ref->isRecordType()) {
                std::set<WriteTarget> tmp;
                collect_receiver_mutable_targets(arg, src_state, tmp, depth + 1);
                out.mut_ptr.insert(tmp.begin(), tmp.end());
                out.all_ptr.insert(tmp.begin(), tmp.end());
            }
        }
    }

    void add_record_ptr_field_targets(const FieldPath& root, QualType rec_type,
                                      const CallArgTargets& targets, CryptoState& dst_state,
                                      unsigned depth = 0) const {
        if (depth > 8 || rec_type.isNull() || targets.empty()) return;
        const auto* rec = rec_type->getAsCXXRecordDecl();
        const auto* def = rec ? rec->getDefinition() : nullptr;
        if (!def) return;
        for (const auto& base : def->bases()) {
            add_record_ptr_field_targets(root, base.getType(), targets, dst_state, depth + 1);
        }
        for (const auto* field : def->fields()) {
            if (field->isUnnamedBitField()) continue;
            FieldPath child = root;
            child.second.push_back(field->getCanonicalDecl());
            const QualType raw_fty = field->getType();
            if (raw_fty->isReferenceType()) {
                const QualType ref_non_ref = raw_fty.getNonReferenceType();
                const std::set<WriteTarget>& chosen =
                    ref_non_ref.isConstQualified() ? targets.all_ref : targets.mut_ref;
                if (!chosen.empty()) {
                    auto& out_set = dst_state.ref_field_targets[child];
                    for (WriteTarget wt : chosen) {
                        wt.is_weak = true;
                        wt.via_indirection = true;
                        out_set.insert(std::move(wt));
                    }
                    dst_state.ref_field_unknown.insert(child);
                }
                if (ref_non_ref->isRecordType()) {
                    add_record_ptr_field_targets(child, ref_non_ref, targets, dst_state, depth + 1);
                }
                continue;
            }
            const QualType fty = raw_fty.getNonReferenceType();
            const QualType elem_ty =
                fty->isArrayType() ? context.getBaseElementType(fty) : fty;
            if (elem_ty->isPointerType() && !elem_ty->isFunctionPointerType()) {
                const std::set<WriteTarget>& chosen =
                    elem_ty->getPointeeType().isConstQualified() ? targets.all_ptr
                                                                 : targets.mut_ptr;
                if (chosen.empty()) continue;
                auto& out_set = dst_state.ptr_targets[child];
                for (WriteTarget wt : chosen) {
                    wt.is_weak = true;
                    wt.via_indirection = true;
                    out_set.insert(std::move(wt));
                }
                dst_state.ptr_unknown.insert(child);
            } else if (elem_ty->isRecordType()) {
                add_record_ptr_field_targets(child, elem_ty, targets, dst_state, depth + 1);
            }
        }
    }

    void apply_record_ptr_field_targets(const Expr* init, const FieldPath& dst,
                                        const CryptoState& src_state, CryptoState& dst_state,
                                        bool strong, unsigned depth = 0,
                                        bool merge_array = false) const {
        if (!init || depth > 16) return;
        if (strong) {
            if (dst.second.empty())
                dst_state.erase_all_ptr_targets_for(dst.first);
            else
                dst_state.erase_ptr_targets_subtree(dst);
        }
        const Expr* expr = unwrap_value_wrappers(init);
        if (const auto* default_init = dyn_cast_or_null<CXXDefaultInitExpr>(expr))
            expr = unwrap_value_wrappers(default_init->getExpr());
        while (expr) {
            if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr);
                cast && cast->getCastKind() == CK_NoOp) {
                expr = unwrap_value_wrappers(cast->getSubExpr());
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(expr)) {
                expr = unwrap_value_wrappers(mte->getSubExpr());
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
                expr = unwrap_value_wrappers(bte->getSubExpr());
            } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(expr)) {
                expr = unwrap_value_wrappers(fce->getSubExpr());
            } else {
                break;
            }
        }
        if (!expr) return;
        if (const auto* list = dyn_cast<InitListExpr>(expr)) {
            const InitListExpr* sem = list->isSemanticForm() ? list : list->getSemanticForm();
            const InitListExpr* target = sem ? sem : list;
            if (target->getType()->isArrayType()) {
                for (const Expr* elem : target->inits()) {
                    if (elem)
                        apply_record_ptr_field_targets(elem, dst, src_state, dst_state,
                                                       /*strong=*/false, depth + 1,
                                                       /*merge_array=*/true);
                }
                if (const Expr* filler = target->getArrayFiller()) {
                    apply_record_ptr_field_targets(filler, dst, src_state, dst_state,
                                                   /*strong=*/false, depth + 1,
                                                   /*merge_array=*/true);
                }
                return;
            }
            const auto* rec = target->getType()->getAsCXXRecordDecl();
            const auto* def = rec ? rec->getDefinition() : nullptr;
            if (!def) return;
            unsigned idx = 0;
            for (unsigned b = 0; b < def->getNumBases() && idx < target->getNumInits(); ++b) {
                apply_record_ptr_field_targets(target->getInit(idx++), dst, src_state, dst_state,
                                               /*strong=*/false, depth + 1, merge_array);
            }
            for (const auto* field : def->fields()) {
                if (field->isUnnamedBitField() || idx >= target->getNumInits()) continue;
                const Expr* field_init = target->getInit(idx++);
                FieldPath child = dst;
                child.second.push_back(field->getCanonicalDecl());
                if (field->getType()->isReferenceType()) {
                    llvm::SmallVector<WriteTarget, 4> wt;
                    bool ok = true;
                    collect_write_targets(field_init, src_state, wt, depth + 1, &ok);
                    std::set<WriteTarget> rt(wt.begin(), wt.end());
                    if (merge_array) {
                        auto& out_set = dst_state.ref_field_targets[child];
                        for (WriteTarget t : rt) {
                            t.is_weak = true;
                            t.via_indirection = true;
                            out_set.insert(std::move(t));
                        }
                        (void)ok;
                        dst_state.ref_field_unknown.insert(child);
                    } else {
                        dst_state.set_ref_field_targets(child, rt, ok && !rt.empty());
                    }
                } else if (field->getType()->isPointerType()) {
                    std::set<WriteTarget> pt;
                    const bool ok = collect_pointer_expr_targets(field_init, src_state, pt);
                    if (merge_array) {
                        auto& out_set = dst_state.ptr_targets[child];
                        for (WriteTarget wt : pt) {
                            wt.is_weak = true;
                            wt.via_indirection = true;
                            out_set.insert(std::move(wt));
                        }
                        (void)ok;
                        dst_state.ptr_unknown.insert(child);
                    } else {
                        dst_state.set_ptr_targets(child, pt, ok);
                    }
                } else if (field->getType()->isArrayType() &&
                           context.getBaseElementType(field->getType())->isPointerType()) {
                    std::set<WriteTarget> pt;
                    bool all_ok = true;
                    bool any_offset = false;
                    unsigned leaf_count = 0;
                    collect_ptr_array_init(field_init, src_state, pt, all_ok, any_offset,
                                           leaf_count);
                    auto& out_set = dst_state.ptr_targets[child];
                    for (WriteTarget wt : pt) {
                        wt.is_weak = true;
                        wt.via_indirection = true;
                        out_set.insert(std::move(wt));
                    }
                    (void)all_ok;
                    dst_state.ptr_unknown.insert(child);
                } else if (field->getType()->isRecordType() ||
                           (field->getType()->isArrayType() &&
                            context.getBaseElementType(field->getType())->isRecordType())) {
                    apply_record_ptr_field_targets(field_init, child, src_state, dst_state,
                                                   /*strong=*/false, depth + 1, merge_array);
                }
            }
            return;
        }
        if (const auto* paren = dyn_cast<CXXParenListInitExpr>(expr)) {
            if (paren->getType()->isArrayType()) {
                for (const Expr* elem : paren->getInitExprs()) {
                    if (elem)
                        apply_record_ptr_field_targets(elem, dst, src_state, dst_state,
                                                       /*strong=*/false, depth + 1,
                                                       /*merge_array=*/true);
                }
                if (const Expr* filler = paren->getArrayFiller()) {
                    apply_record_ptr_field_targets(filler, dst, src_state, dst_state,
                                                   /*strong=*/false, depth + 1,
                                                   /*merge_array=*/true);
                }
                return;
            }
            const auto* rec = paren->getType()->getAsCXXRecordDecl();
            const auto* def = rec ? rec->getDefinition() : nullptr;
            if (!def) return;
            const auto inits = paren->getInitExprs();
            unsigned idx = 0;
            for (unsigned b = 0; b < def->getNumBases() && idx < inits.size(); ++b) {
                apply_record_ptr_field_targets(inits[idx++], dst, src_state, dst_state,
                                               /*strong=*/false, depth + 1, merge_array);
            }
            for (const auto* field : def->fields()) {
                if (field->isUnnamedBitField() || idx >= inits.size()) continue;
                const Expr* field_init = inits[idx++];
                FieldPath child = dst;
                child.second.push_back(field->getCanonicalDecl());
                if (field->getType()->isReferenceType()) {
                    llvm::SmallVector<WriteTarget, 4> wt;
                    bool ok = true;
                    collect_write_targets(field_init, src_state, wt, depth + 1, &ok);
                    std::set<WriteTarget> rt(wt.begin(), wt.end());
                    if (merge_array) {
                        auto& out_set = dst_state.ref_field_targets[child];
                        for (WriteTarget t : rt) {
                            t.is_weak = true;
                            t.via_indirection = true;
                            out_set.insert(std::move(t));
                        }
                        (void)ok;
                        dst_state.ref_field_unknown.insert(child);
                    } else {
                        dst_state.set_ref_field_targets(child, rt, ok && !rt.empty());
                    }
                } else if (field->getType()->isPointerType()) {
                    std::set<WriteTarget> pt;
                    const bool ok = collect_pointer_expr_targets(field_init, src_state, pt);
                    if (merge_array) {
                        auto& out_set = dst_state.ptr_targets[child];
                        for (WriteTarget wt : pt) {
                            wt.is_weak = true;
                            wt.via_indirection = true;
                            out_set.insert(std::move(wt));
                        }
                        (void)ok;
                        dst_state.ptr_unknown.insert(child);
                    } else {
                        dst_state.set_ptr_targets(child, pt, ok);
                    }
                } else if (field->getType()->isArrayType() &&
                           context.getBaseElementType(field->getType())->isPointerType()) {
                    std::set<WriteTarget> pt;
                    bool all_ok = true;
                    bool any_offset = false;
                    unsigned leaf_count = 0;
                    collect_ptr_array_init(field_init, src_state, pt, all_ok, any_offset,
                                           leaf_count);
                    auto& out_set = dst_state.ptr_targets[child];
                    for (WriteTarget wt : pt) {
                        wt.is_weak = true;
                        wt.via_indirection = true;
                        out_set.insert(std::move(wt));
                    }
                    (void)all_ok;
                    dst_state.ptr_unknown.insert(child);
                } else if (field->getType()->isRecordType() ||
                           (field->getType()->isArrayType() &&
                            context.getBaseElementType(field->getType())->isRecordType())) {
                    apply_record_ptr_field_targets(field_init, child, src_state, dst_state,
                                                   /*strong=*/false, depth + 1, merge_array);
                }
            }
            return;
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const auto* cd = ctor->getConstructor();
            if (cd && ctor->getNumArgs() == 1 &&
                (cd->isCopyConstructor() || cd->isMoveConstructor())) {
                apply_record_ptr_field_targets(ctor->getArg(0), dst, src_state, dst_state,
                                               /*strong=*/false, depth + 1, merge_array);
                return;
            }
            if (cd && (has_annot(cd, "safecpp.redacted") || is_ct_verdict_callee(cd) ||
                       is_secure_zero_name(cd)))
                return;
            if (cd) {
                for (const CXXCtorInitializer* ctor_init : cd->inits()) {
                    if (!ctor_init || !ctor_init->isMemberInitializer() ||
                        !isa<CXXDefaultInitExpr>(ctor_init->getInit()))
                        continue;
                    FieldPath child = dst;
                    child.second.push_back(ctor_init->getAnyMember()->getCanonicalDecl());
                    const Expr* field_init = ctor_init->getInit();
                    if (ctor_init->getAnyMember()->getType()->isPointerType()) {
                        std::set<WriteTarget> targets;
                        const bool known = collect_pointer_expr_targets(field_init, src_state,
                                                                        targets);
                        if (merge_array) {
                            auto& out_set = dst_state.ptr_targets[child];
                            for (WriteTarget wt : targets) {
                                wt.is_weak = true;
                                wt.via_indirection = true;
                                out_set.insert(std::move(wt));
                            }
                            (void)known;
                            dst_state.ptr_unknown.insert(child);
                        } else {
                            dst_state.set_ptr_targets(child, targets, known);
                        }
                    } else if (ctor_init->getAnyMember()->getType()->isRecordType()) {
                        apply_record_ptr_field_targets(field_init, child, src_state, dst_state,
                                                       /*strong=*/false, depth + 1, merge_array);
                    }
                }
            }
            CallArgTargets arg_targets;
            const llvm::ArrayRef<const Expr*> args(ctor->getArgs(), ctor->getNumArgs());
            collect_call_arg_ptr_targets(args, cd, src_state, arg_targets, depth + 1);
            const QualType dst_ty = expr->getType().getNonReferenceType();
            if (dst_ty->isRecordType()) {
                add_record_ptr_field_targets(dst, dst_ty, arg_targets, dst_state);
            }
            return;
        }
        if (const auto* call = dyn_cast<CallExpr>(expr)) {
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && (has_annot(callee, "safecpp.redacted") || is_ct_verdict_callee(callee) ||
                           is_secure_zero_name(callee)))
                return;
            CallArgTargets arg_targets;
            if (const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
                method && method->getParent() && method->getParent()->isLambda()) {
                if (auto lit = lambda_return_targets.find(method->getParent());
                    lit != lambda_return_targets.end()) {
                    arg_targets.all_ptr.insert(lit->second.ptr_targets.begin(),
                                               lit->second.ptr_targets.end());
                    arg_targets.mut_ptr.insert(lit->second.mut_ptr_targets.begin(),
                                               lit->second.mut_ptr_targets.end());
                    arg_targets.all_ref.insert(lit->second.ref_targets.begin(),
                                               lit->second.ref_targets.end());
                    arg_targets.mut_ref.insert(lit->second.mut_ref_targets.begin(),
                                               lit->second.mut_ref_targets.end());
                }
            }
            const unsigned arg_offset =
                isa<CXXOperatorCallExpr>(call) && isa_and_nonnull<CXXMethodDecl>(callee) &&
                        !cast<CXXMethodDecl>(callee)->isStatic()
                    ? 1
                    : 0;
            const llvm::ArrayRef<const Expr*> args =
                arg_offset <= call->getNumArgs()
                    ? llvm::ArrayRef<const Expr*>(call->getArgs(), call->getNumArgs())
                          .slice(arg_offset)
                    : llvm::ArrayRef<const Expr*>{};
            collect_call_arg_ptr_targets(args, callee, src_state, arg_targets, depth + 1);
            const Expr* obj = nullptr;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call))
                obj = mcall->getImplicitObjectArgument();
            else if (arg_offset == 1 && call->getNumArgs() >= 1)
                obj = call->getArg(0);
            if (obj) {
                std::set<WriteTarget> recv_mut;
                collect_receiver_mutable_targets(obj, src_state, recv_mut, depth + 1);
                arg_targets.mut_ptr.insert(recv_mut.begin(), recv_mut.end());
                arg_targets.all_ptr.insert(recv_mut.begin(), recv_mut.end());
                arg_targets.mut_ref.insert(recv_mut.begin(), recv_mut.end());
                arg_targets.all_ref.insert(recv_mut.begin(), recv_mut.end());
                llvm::SmallVector<WriteTarget, 4> obj_wt;
                collect_write_targets(obj, src_state, obj_wt, depth + 1);
                arg_targets.all_ref.insert(obj_wt.begin(), obj_wt.end());
                const QualType obj_ty = obj->getType().getNonReferenceType();
                if (!obj_ty.isConstQualified() &&
                    !(obj_ty->isPointerType() && obj_ty->getPointeeType().isConstQualified())) {
                    arg_targets.mut_ref.insert(obj_wt.begin(), obj_wt.end());
                }
            }
            const QualType dst_ty = expr->getType().getNonReferenceType();
            if (dst_ty->isRecordType()) {
                add_record_ptr_field_targets(dst, dst_ty, arg_targets, dst_state);
            }
            return;
        }
        FieldPath src_path;
        if (bool crossed_array = false; member_path(expr, src_path, depth + 1, &crossed_array)) {
            copy_ptr_targets_subtree(src_path, dst, src_state, dst_state,
                                     /*weaken=*/merge_array || crossed_array);
            return;
        }
        if (const VarDecl* src_var = direct_var(expr)) {
            copy_ptr_targets_subtree({src_var, {}}, dst, src_state, dst_state,
                                     /*weaken=*/merge_array);
        }
    }

    void record_enclosing_ptr_targets(const FieldPath& key,
                                      const std::set<WriteTarget>& rhs_targets) {
        if (!current_fn || rhs_targets.empty()) return;
        const auto* method = dyn_cast<CXXMethodDecl>(current_fn);
        if (!method || !method->getParent() || !method->getParent()->isLambda()) return;
        if (key.first == nullptr) {
            if (key.second.empty()) return;
        } else if (!key.first->hasLocalStorage() || key.first->getDeclContext() == current_fn) {
            return;
        }
        auto& dst = enclosing_assigned_ptr_targets[key];
        for (WriteTarget wt : rhs_targets) {
            const VarDecl* tv = wt.is_field ? wt.field.first : wt.var;
            if (tv && tv->hasLocalStorage() && tv->getDeclContext() == current_fn) continue;
            wt.is_weak = true;
            wt.via_indirection = true;
            dst.insert(std::move(wt));
        }
    }

    static bool is_repr_bitcast_ptr(const Expr* expr, unsigned depth = 0) {
        if (!expr || depth > 8) return false;
        expr = expr->IgnoreParenImpCasts();
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr)) {
            if (cast->getCastKind() == CK_BitCast) {
                const Expr* sub = cast->getSubExpr()->IgnoreParenImpCasts();
                if (safecpp_addr_of_operand(sub)) return true;
                const QualType sub_ty = sub->getType().getNonReferenceType();
                if (sub_ty->isPointerType()) {
                    const QualType pt = sub_ty->getPointeeType().getNonReferenceType();
                    if (pt->isPointerType() || pt->isRecordType()) return true;
                }
            }
            return is_repr_bitcast_ptr(cast->getSubExpr(), depth + 1);
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl());
                var && var->hasLocalStorage() && var->hasInit() &&
                var->getType().getNonReferenceType()->isPointerType()) {
                return is_repr_bitcast_ptr(var->getInit(), depth + 1);
            }
        }
        return false;
    }

    static bool is_repr_bitcast_lvalue(const Expr* expr, unsigned depth = 0) {
        if (!expr || depth > 8) return false;
        expr = expr->IgnoreParenImpCasts();
        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr)) {
            if (cast->getCastKind() == CK_LValueBitCast) return true;
            return is_repr_bitcast_lvalue(cast->getSubExpr(), depth + 1);
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(expr); uop && uop->getOpcode() == UO_Deref)
            return is_repr_bitcast_ptr(uop->getSubExpr(), depth + 1);
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(expr))
            return is_repr_bitcast_ptr(sub->getBase(), depth + 1);
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl());
                var && var->hasLocalStorage() && var->hasInit() &&
                var->getType()->isReferenceType()) {
                return is_repr_bitcast_lvalue(var->getInit(), depth + 1);
            }
        }
        return false;
    }

    void apply_assignment(const Expr* lhs_expr, const Expr* rhs_expr, bool is_plain_assign,
                          CryptoState& state) {
        if (!lhs_expr || !rhs_expr) return;
        const bool rhs_sensitive = expr_is_sensitive(rhs_expr, state);
        llvm::SmallVector<WriteTarget, 4> targets;
        bool all_resolved = true;
        collect_write_targets(lhs_expr, state, targets, 0, &all_resolved);

        const QualType lhs_type = lhs_expr->getType().getNonReferenceType();
        if (rhs_sensitive) {
            taint_write_targets(targets, state);
            if (!lhs_type->isPointerType() && !lhs_type->isRecordType() &&
                is_repr_bitcast_lvalue(lhs_expr)) {
                for (const WriteTarget& t : targets) {
                    const QualType target_ty =
                        t.is_field ? (t.field.second.empty()
                                          ? (t.field.first ? t.field.first->getType() : QualType())
                                          : t.field.second.back()->getType())
                                   : (t.var ? t.var->getType() : QualType());
                    if (target_ty.isNull()) continue;
                    const QualType non_ref = target_ty.getNonReferenceType();
                    const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                    if (non_ref->isPointerType() || non_ref->isMemberPointerType()) {
                        add_tainted_offset_path(fp, state);
                    } else if (non_ref->isRecordType()) {
                        add_record_ptr_field_offsets(fp, non_ref, state);
                    }
                }
            }
        } else if (is_plain_assign && all_resolved && targets.size() == 1 && !targets[0].is_weak &&
                   !targets[0].via_indirection) {
            clear_taint_strong(targets[0], state);
        }

        // Update pointer alias map and tainted-offset tracking on pointer/record assignments.
        if (lhs_type->isPointerType()) {
            const bool rhs_has_offset_taint =
                is_plain_assign ? expr_has_tainted_pointer_offset(rhs_expr, state)
                                : expr_is_sensitive(rhs_expr, state);
            const FieldDecl* arrow_field = nullptr;
            if (const auto* mem = dyn_cast<MemberExpr>(lhs_expr->IgnoreParenImpCasts());
                mem && mem->isArrow() &&
                !isa<CXXThisExpr>(mem->getBase()->IgnoreParenImpCasts())) {
                if (const auto* f = dyn_cast<FieldDecl>(mem->getMemberDecl());
                    f && !f->getType()->isReferenceType())
                    arrow_field = f->getCanonicalDecl();
            }
            if (targets.size() == 1 && !targets[0].is_weak && !targets[0].via_indirection) {
                const FieldPath key =
                    targets[0].is_field ? targets[0].field : FieldPath{targets[0].var, {}};
                if (is_plain_assign) {
                    std::set<WriteTarget> ptr_targets;
                    const bool ptr_ok = collect_pointer_expr_targets(rhs_expr, state, ptr_targets);
                    state.set_ptr_targets(key, ptr_targets, ptr_ok);
                    record_enclosing_ptr_targets(key, ptr_targets);
                    if (rhs_has_offset_taint) {
                        add_tainted_offset_path(key, state);
                    } else {
                        if (targets[0].is_field) {
                            if (!field_path_enters_union(targets[0].field))
                                state.erase_tainted_offset_fields_subtree(targets[0].field);
                        } else if (targets[0].var) {
                            state.tainted_offset_vars.erase(targets[0].var);
                        }
                    }
                } else {
                    weaken_ptr_targets(lhs_expr, state);
                    if (rhs_has_offset_taint) add_tainted_offset_path(key, state);
                }
            } else {
                // Weak or multi-target pointer write: weaken alias precision and
                // conservatively propagate RHS offset taint to all possible targets.
                if (is_plain_assign) {
                    std::set<WriteTarget> rhs_ptr_targets;
                    collect_pointer_expr_targets(rhs_expr, state, rhs_ptr_targets);
                    std::set<WriteTarget> weakened_rhs;
                    for (WriteTarget wt : rhs_ptr_targets) {
                        wt.is_weak = true;
                        wt.via_indirection = true;
                        weakened_rhs.insert(std::move(wt));
                    }
                    for (const WriteTarget& t : targets) {
                        const FieldPath key =
                            t.is_field
                                ? t.field
                                : (arrow_field && t.var ? FieldPath{t.var, {arrow_field}}
                                                        : FieldPath{t.var, {}});
                        if (!key.first && key.second.empty()) continue;
                        weaken_ptr_targets_subtree(key, state);
                        if (!weakened_rhs.empty()) {
                            auto& dst = state.ptr_targets[key];
                            dst.insert(weakened_rhs.begin(), weakened_rhs.end());
                            record_enclosing_ptr_targets(key, rhs_ptr_targets);
                        }
                        state.ptr_unknown.insert(key);
                    }
                } else {
                    weaken_ptr_targets(lhs_expr, state);
                }
                if (rhs_has_offset_taint) {
                    for (const WriteTarget& t : targets) {
                        const FieldPath key =
                            t.is_field
                                ? t.field
                                : (arrow_field && t.var ? FieldPath{t.var, {arrow_field}}
                                                        : FieldPath{t.var, {}});
                        add_tainted_offset_path(key, state);
                    }
                }
                if (const auto* pmb = dyn_cast<BinaryOperator>(lhs_expr->IgnoreParenImpCasts());
                    pmb && (pmb->getOpcode() == BO_PtrMemD || pmb->getOpcode() == BO_PtrMemI) &&
                    !resolve_data_member_ptr_field(pmb->getRHS())) {
                    QualType rec_ty = pmb->getLHS()->getType().getNonReferenceType();
                    if (pmb->getOpcode() == BO_PtrMemI && rec_ty->isPointerType())
                        rec_ty = rec_ty->getPointeeType().getNonReferenceType();
                    llvm::SmallVector<const FieldDecl*, 4> ptr_fields;
                    collect_compatible_ptr_fields(rec_ty, lhs_type, ptr_fields);
                    if (!ptr_fields.empty()) {
                        std::set<WriteTarget> rhs_ptr_targets;
                        std::set<WriteTarget> weakened_rhs;
                        if (is_plain_assign) {
                            collect_pointer_expr_targets(rhs_expr, state, rhs_ptr_targets);
                            for (WriteTarget wt : rhs_ptr_targets) {
                                wt.is_weak = true;
                                wt.via_indirection = true;
                                weakened_rhs.insert(std::move(wt));
                            }
                        }
                        for (const WriteTarget& t : targets) {
                            if (!t.is_field && !t.var) continue;
                            const FieldPath base_fp = t.is_field ? t.field : FieldPath{t.var, {}};
                            for (const FieldDecl* f : ptr_fields) {
                                FieldPath fk = base_fp;
                                fk.second.push_back(f);
                                if (is_plain_assign) {
                                    weaken_ptr_targets_subtree(fk, state);
                                    if (!weakened_rhs.empty()) {
                                        auto& dst = state.ptr_targets[fk];
                                        dst.insert(weakened_rhs.begin(), weakened_rhs.end());
                                        record_enclosing_ptr_targets(fk, rhs_ptr_targets);
                                    }
                                    state.ptr_unknown.insert(fk);
                                }
                                if (rhs_has_offset_taint) add_tainted_offset_path(fk, state);
                            }
                        }
                    }
                }
            }
        } else if (is_plain_assign && lhs_type->isRecordType() && targets.size() == 1 &&
                   !targets[0].is_weak && !targets[0].via_indirection) {
            const FieldPath dst_path =
                targets[0].is_field ? targets[0].field : FieldPath{targets[0].var, {}};
            const CryptoState src_state = state;
            apply_record_tainted_offset_fields(rhs_expr, dst_path, src_state, state,
                                               /*strong=*/true);
            apply_record_ptr_field_targets(rhs_expr, dst_path, src_state, state, /*strong=*/true);
            for (auto it = state.ptr_targets.lower_bound({dst_path.first, {}});
                 it != state.ptr_targets.end() && it->first.first == dst_path.first; ++it) {
                if (CryptoState::is_prefix(dst_path.second, it->first.second))
                    record_enclosing_ptr_targets(it->first, it->second);
            }
        }

        dirty_write_targets(targets, state);
    }

    bool member_wipe_covers_whole_object(const FunctionDecl* callee,
                                         const CXXMemberCallExpr* mcall,
                                         QualType target_obj_ty) const {
        if (!callee || !is_secure_zero_callee(callee)) return false;
        if (callee->getNumParams() != 0) return false;
        const auto* method = dyn_cast<CXXMethodDecl>(callee);
        if (!method || method->isStatic()) return false;
        const CXXRecordDecl* method_rec =
            method->getParent() ? method->getParent()->getCanonicalDecl() : nullptr;
        const CXXRecordDecl* target_rec = nullptr;
        if (!target_obj_ty.isNull()) {
            if (const auto* raw_rec = target_obj_ty.getNonReferenceType()->getAsCXXRecordDecl())
                target_rec = raw_rec->getCanonicalDecl();
        }
        if (!method_rec || !target_rec || method_rec != target_rec) return false;
        if (method->isVirtual()) {
            const bool is_final =
                method->hasAttr<FinalAttr>() ||
                (method->getParent() && method->getParent()->hasAttr<FinalAttr>());
            bool is_qualified = false;
            bool is_concrete_obj = false;
            if (mcall) {
                if (const auto* me = dyn_cast<MemberExpr>(mcall->getCallee()->IgnoreParenImpCasts()))
                    is_qualified = me->hasQualifier();
                const Expr* obj = unwrap_value_wrappers(mcall->getImplicitObjectArgument());
                if (obj && !obj->getType()->isPointerType()) {
                    if (const auto* ref = dyn_cast<DeclRefExpr>(obj)) {
                        if (const auto* vd = dyn_cast<VarDecl>(ref->getDecl()))
                            is_concrete_obj = !vd->getType()->isReferenceType();
                    } else if (isa<CXXConstructExpr>(obj) || isa<InitListExpr>(obj) ||
                               isa<CXXTemporaryObjectExpr>(obj) ||
                               isa<CXXFunctionalCastExpr>(obj)) {
                        is_concrete_obj = true;
                    }
                }
            }
            if (!is_final && !is_qualified && !is_concrete_obj) return false;
        }
        const FunctionDecl* def = nullptr;
        if (callee->hasBody(def) && def) {
            const auto* def_method = dyn_cast<CXXMethodDecl>(def);
            const auto* rec = def_method ? def_method->getParent() : nullptr;
            const auto* rec_def = rec ? rec->getDefinition() : nullptr;
            if (!rec_def) return false;
            llvm::SmallPtrSet<const FunctionDecl*, 8> seen;
            seen.insert(def);
            return method_unconditionally_wipes_object(rec_def, def, seen, 0);
        }
        return true;
    }

    void handle_secure_zero_call(const CallExpr* call, const FunctionDecl* callee,
                                 CryptoState& state) const {
        if (!callee || !is_secure_zero_callee(callee)) return;
        // Member wipe method (e.g. `k.wipe()`).
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
            llvm::SmallVector<WriteTarget, 4> targets;
            bool all_ok = true;
            collect_write_targets(mcall->getImplicitObjectArgument(), state, targets, 0, &all_ok);
            if (all_ok && targets.size() == 1 && !targets[0].is_weak &&
                !targets[0].via_indirection && !targets[0].is_field && targets[0].var) {
                if (member_wipe_covers_whole_object(callee, mcall, targets[0].var->getType()))
                    state.dirty_locals.erase(targets[0].var);
            }
            return;
        }
        if (call->getNumArgs() < 1) return;
        const Expr* dst = call->getArg(0);

        llvm::SmallVector<WriteTarget, 4> targets;
        bool all_ok = true;
        if (dst->getType()->isPointerType()) {
            std::set<WriteTarget> ptr_targets;
            all_ok = collect_pointer_expr_targets(dst, state, ptr_targets);
            for (const WriteTarget& wt : ptr_targets) targets.push_back(wt);
        } else {
            collect_write_targets(dst, state, targets, 0, &all_ok);
        }
        if (!all_ok || targets.size() != 1) return;
        const WriteTarget& t = targets[0];
        if (t.is_weak || t.via_indirection) return;

        const VarDecl* var = t.is_field ? t.field.first : t.var;
        if (!var || !is_rule_d_tracked_local(var)) return;
        const QualType var_type = var->getType();
        if (var_type->isIncompleteType() || var_type->isDependentType()) return;
        const int64_t var_bytes = context.getTypeSizeInChars(var_type).getQuantity();
        if (!verify_wipe_call_args(call, callee, var_bytes, var_type)) return;
        state.dirty_locals.erase(var);
    }

    static const VarDecl* resolve_direct_wipe_target_var(const Expr* expr,
                                                         bool* out_is_certain_non_cap) {
        if (out_is_certain_non_cap) *out_is_certain_non_cap = false;
        const Expr* cur = unwrap_value_wrappers(expr);
        while (cur) {
            cur = unwrap_value_wrappers(cur);
            if (!cur) return nullptr;
            if (const auto* cast = dyn_cast<ExplicitCastExpr>(cur)) {
                cur = cast->getSubExpr();
                continue;
            }
            if (const auto* sub = dyn_cast<ArraySubscriptExpr>(cur)) {
                const Expr* base = unwrap_value_wrappers(sub->getBase());
                if (base && base->getType()->isArrayType()) {
                    cur = base;
                    continue;
                }
                return nullptr;
            }
            if (const auto* mem = dyn_cast<MemberExpr>(cur)) {
                if (mem->isArrow()) return nullptr;
                cur = mem->getBase();
                continue;
            }
            if (const auto* addr_op = safecpp_addr_of_operand(cur)) {
                cur = addr_op;
                continue;
            }
            if (const auto* ref = dyn_cast<DeclRefExpr>(cur)) {
                const auto* var = dyn_cast<VarDecl>(ref->getDecl());
                if (!var || var->getType()->isReferenceType()) return nullptr;
                if (out_is_certain_non_cap) *out_is_certain_non_cap = true;
                return var;
            }
            return nullptr;
        }
        return nullptr;
    }

    const VarDecl* resolve_full_wipe_arg_var(const Expr* expr, bool is_obj_arg) const {
        const Expr* cur = unwrap_value_wrappers(expr);
        bool saw_addr = false;
        while (cur) {
            cur = unwrap_value_wrappers(cur);
            if (!cur) return nullptr;
            if (const auto* cast = dyn_cast<ExplicitCastExpr>(cur)) {
                cur = cast->getSubExpr();
                continue;
            }
            if (const auto* addr_op = safecpp_addr_of_operand(cur)) {
                saw_addr = true;
                const Expr* inner = unwrap_value_wrappers(addr_op);
                if (const auto* sub = dyn_cast<ArraySubscriptExpr>(inner)) {
                    const auto* base = unwrap_value_wrappers(sub->getBase());
                    const auto* idx = sub->getIdx();
                    if (base && base->getType()->isArrayType() &&
                        is_const_zero_offset(idx, context)) {
                        cur = base;
                        continue;
                    }
                    return nullptr;
                }
                cur = inner;
                continue;
            }
            if (const auto* ref = dyn_cast<DeclRefExpr>(cur)) {
                const auto* var = dyn_cast<VarDecl>(ref->getDecl());
                if (!var || var->getType()->isReferenceType()) return nullptr;
                if (!is_obj_arg && !saw_addr && var->getType()->isPointerType()) return nullptr;
                return var;
            }
            return nullptr;
        }
        return nullptr;
    }

    // Proves which by-ref captured variables a lambda unconditionally wipes on every
    // normal return path (including caught exception paths) with no subsequent write.
    std::set<const VarDecl*> compute_lambda_unconditional_wipes(
        const FunctionDecl* fn, const std::set<const VarDecl*>& candidates) const {
        if (!fn || !fn->getBody() || candidates.empty()) return {};
        llvm::DenseSet<const Stmt*> unevaluated_stmts;
        struct UnevaluatedProofStmtCollector
            : RecursiveASTVisitor<UnevaluatedProofStmtCollector> {
            llvm::DenseSet<const Stmt*>& out;
            bool skipped = false;
            explicit UnevaluatedProofStmtCollector(llvm::DenseSet<const Stmt*>& out) : out(out) {}

            bool TraverseStmt(Stmt* stmt) {
                if (!stmt) return true;
                if (skipped || isa<UnaryExprOrTypeTraitExpr, CXXNoexceptExpr, RequiresExpr>(stmt) ||
                    (isa<CXXTypeidExpr>(stmt) &&
                     !cast<CXXTypeidExpr>(stmt)->isPotentiallyEvaluated())) {
                    out.insert(stmt);
                    llvm::SaveAndRestore<bool> guard(skipped, true);
                    return RecursiveASTVisitor<UnevaluatedProofStmtCollector>::TraverseStmt(stmt);
                }
                const Expr* selected = nullptr;
                if (const auto* choose = dyn_cast<ChooseExpr>(stmt)) {
                    if (choose->isConditionDependent()) return true;
                    selected = choose->getChosenSubExpr();
                } else if (const auto* generic = dyn_cast<GenericSelectionExpr>(stmt)) {
                    if (generic->isResultDependent()) return true;
                    selected = generic->getResultExpr();
                }
                if (selected) {
                    for (Stmt* child : stmt->children()) {
                        if (!child) continue;
                        llvm::SaveAndRestore<bool> guard(skipped, child != selected);
                        if (!TraverseStmt(child)) return false;
                    }
                    return true;
                }
                return RecursiveASTVisitor<UnevaluatedProofStmtCollector>::TraverseStmt(stmt);
            }
        };
        UnevaluatedProofStmtCollector(unevaluated_stmts).TraverseStmt(
            const_cast<Stmt*>(fn->getBody()));
        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.AddInitializers = false;
        opts.AddEHEdges = true;
        auto graph = CFG::buildCFG(fn, fn->getBody(), &context, opts);
        if (!graph || graph->getNumBlockIDs() > 4096) return {};

        auto invalidate_target = [&](const Expr* e, std::set<const VarDecl*>& st) {
            bool is_certain_non_cap = false;
            const VarDecl* v = resolve_direct_wipe_target_var(e, &is_certain_non_cap);
            if (v && candidates.count(v)) {
                st.erase(v);
            } else if (!is_certain_non_cap) {
                st.clear();
            }
        };

        auto invalidate_ptr_target = [&](const Expr* e, std::set<const VarDecl*>& st) {
            const Expr* cur = unwrap_value_wrappers(e);
            while (const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(cur))
                cur = unwrap_value_wrappers(cast->getSubExpr());
            if (!cur) {
                st.clear();
                return;
            }
            if (const Expr* addr_op = safecpp_addr_of_operand(cur)) {
                const QualType addr_ty = addr_op->getType().getNonReferenceType();
                if (addr_ty->isPointerType() || addr_ty->isRecordType()) {
                    st.clear();
                    return;
                }
                invalidate_target(addr_op, st);
                return;
            }
            if (cur->getType()->isArrayType()) {
                invalidate_target(cur, st);
                return;
            }
            st.clear();
        };

        auto intersect_from = [](std::set<const VarDecl*>& dst,
                                 const std::set<const VarDecl*>& other) {
            bool changed = false;
            for (auto it = dst.begin(); it != dst.end();) {
                if (!other.count(*it)) {
                    it = dst.erase(it);
                    changed = true;
                } else {
                    ++it;
                }
            }
            return changed;
        };

        auto invalidate_non_const_arg = [&](const QualType pt, const Expr* arg,
                                            std::set<const VarDecl*>& st) {
            if (pt->isPointerType() && !pt->getPointeeType().isConstQualified() &&
                !pt->isFunctionPointerType()) {
                invalidate_ptr_target(arg, st);
            } else if (pt->isReferenceType() && !pt.getNonReferenceType().isConstQualified()) {
                invalidate_target(arg, st);
                if (pt.getNonReferenceType()->isPointerType())
                    invalidate_ptr_target(arg, st);
                else if (type_has_mutable_indirection(pt))
                    st.clear();
            } else if (is_const_ref_to_mut_ptr(pt)) {
                invalidate_ptr_target(arg, st);
            } else if (pt->isReferenceType() && pt.getNonReferenceType()->isRecordType() &&
                       record_has_mutable_field(
                           pt.getNonReferenceType()->getAsCXXRecordDecl())) {
                invalidate_target(arg, st);
                if (type_has_mutable_indirection(pt)) st.clear();
            } else if (pt->isPointerType() && !pt->isFunctionPointerType() &&
                       pt->getPointeeType().getNonReferenceType()->isRecordType() &&
                       record_has_mutable_field(
                           pt->getPointeeType().getNonReferenceType()->getAsCXXRecordDecl())) {
                invalidate_ptr_target(arg, st);
            } else if (type_has_mutable_indirection(pt)) {
                st.clear();
            }
        };

        auto transfer_call_like = [&](const CallExpr* call, std::set<const VarDecl*>& st,
                                      auto&& self, unsigned depth) {
            for (const Expr* arg : call->arguments())
                if (arg) self(arg, st, depth + 1, self);
            const FunctionDecl* callee = call->getDirectCallee();
            if (callee && is_secure_zero_callee(callee)) {
                const VarDecl* target = nullptr;
                if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                    target = resolve_full_wipe_arg_var(mcall->getImplicitObjectArgument(),
                                                       /*is_obj_arg=*/true);
                } else if (call->getNumArgs() >= 1) {
                    const bool is_obj_arg = callee->getNumParams() >= 1 &&
                                            callee->getParamDecl(0)->getType()->isReferenceType();
                    target = resolve_full_wipe_arg_var(call->getArg(0), is_obj_arg);
                }
                if (target && candidates.count(target)) {
                    const QualType ty = target->getType();
                    if (!ty.isNull() && !ty->isIncompleteType() && !ty->isDependentType()) {
                        const int64_t bytes = context.getTypeSizeInChars(ty).getQuantity();
                        const bool full_wipe =
                            isa<CXXMemberCallExpr>(call)
                                ? member_wipe_covers_whole_object(
                                      callee, cast<CXXMemberCallExpr>(call), ty)
                                : verify_wipe_call_args(call, callee, bytes, ty);
                        if (full_wipe) {
                            st.insert(target);
                            return;
                        }
                    }
                }
            }
            if (!callee) {
                st.clear();
                return;
            }
            if (const auto* method = dyn_cast<CXXMethodDecl>(callee);
                method && method->getParent() && method->getParent()->isLambda()) {
                st.clear();
                return;
            }
            ByteWriteOp byte_op;
            if (match_byte_write_op(call, byte_op) && byte_op.dst) {
                invalidate_ptr_target(byte_op.dst, st);
                return;
            }
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
                self(mcall->getImplicitObjectArgument(), st, depth + 1, self);
                if (const auto* method = dyn_cast<CXXMethodDecl>(callee);
                    method && !method->isStatic()) {
                    // Don't trust `isConst()` on a non-wipe member call: it can mutate
                    // `mutable` fields, write through pointer fields, or const_cast.
                    if (type_has_mutable_indirection(
                            mcall->getImplicitObjectArgument()->getType())) {
                        st.clear();
                    } else {
                        invalidate_target(mcall->getImplicitObjectArgument(), st);
                    }
                }
            } else if (const auto* op_call = dyn_cast<CXXOperatorCallExpr>(call);
                       op_call && op_call->getNumArgs() >= 1) {
                if (const auto* method = dyn_cast<CXXMethodDecl>(callee);
                    method && !method->isStatic()) {
                    const QualType recv_ty = op_call->getArg(0)->getType();
                    if (type_has_mutable_indirection(recv_ty)) {
                        st.clear();
                    } else if (is_mutating_overloaded_op(op_call->getOperator()) ||
                               !method->isConst() ||
                               record_has_mutable_field(method->getParent())) {
                        invalidate_target(op_call->getArg(0), st);
                    }
                } else if (is_mutating_overloaded_op(op_call->getOperator())) {
                    invalidate_target(op_call->getArg(0), st);
                }
            }
            const unsigned num_params = callee->getNumParams();
            const unsigned arg_offset =
                isa<CXXOperatorCallExpr>(call) && isa<CXXMethodDecl>(callee) &&
                        !cast<CXXMethodDecl>(callee)->isStatic()
                    ? 1
                    : 0;
            for (unsigned i = arg_offset; i < call->getNumArgs(); ++i) {
                const unsigned p_idx = i - arg_offset;
                if (p_idx >= num_params) {
                    st.clear();
                    return;
                }
                invalidate_non_const_arg(callee->getParamDecl(p_idx)->getType(), call->getArg(i),
                                         st);
            }
        };

        auto transfer = [&](const Stmt* s, std::set<const VarDecl*>& st, unsigned depth,
                            auto&& self) -> void {
            if (!s || unevaluated_stmts.count(s) != 0) return;
            if (depth > 24) {
                st.clear();
                return;
            }
            if (isa<LambdaExpr, UnaryExprOrTypeTraitExpr, CXXNoexceptExpr, RequiresExpr>(s)) return;
            if (const auto* typeid_expr = dyn_cast<CXXTypeidExpr>(s);
                typeid_expr && !typeid_expr->isTypeOperand() &&
                !typeid_expr->isPotentiallyEvaluated())
                return;
            if (const auto* choose = dyn_cast<ChooseExpr>(s)) {
                if (!choose->isConditionDependent())
                    self(choose->getChosenSubExpr(), st, depth + 1, self);
                return;
            }
            if (const auto* generic = dyn_cast<GenericSelectionExpr>(s)) {
                if (!generic->isResultDependent())
                    self(generic->getResultExpr(), st, depth + 1, self);
                return;
            }
            if (isa<AtomicExpr>(s)) {
                st.clear();
                return;
            }
            // CFG blocks own the conditional arms and short-circuit RHS. A CFGStmt
            // may still contain the enclosing expression at a join, so only visit
            // operands that execute unconditionally here.
            if (const auto* cond = dyn_cast<ConditionalOperator>(s)) {
                self(cond->getCond(), st, depth + 1, self);
                return;
            }
            if (const auto* cond = dyn_cast<BinaryConditionalOperator>(s)) {
                self(cond->getCommon(), st, depth + 1, self);
                return;
            }
            if (const auto* bin = dyn_cast<BinaryOperator>(s);
                bin && (bin->getOpcode() == BO_LAnd || bin->getOpcode() == BO_LOr)) {
                self(bin->getLHS(), st, depth + 1, self);
                return;
            }
            if (const auto* call = dyn_cast<CallExpr>(s)) {
                transfer_call_like(call, st, self, depth);
                return;
            }
            if (const auto* asm_stmt = dyn_cast<AsmStmt>(s)) {
                for (unsigned i = 0; i < asm_stmt->getNumInputs(); ++i)
                    if (const Expr* input = asm_stmt->getInputExpr(i))
                        self(input, st, depth + 1, self);
                if (asm_stmt->getNumOutputs() != 0 ||
                    asm_may_write_through_input(asm_stmt))
                    st.clear();
                return;
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
                for (const Expr* arg : ctor->arguments())
                    if (arg) self(arg, st, depth + 1, self);
                const auto* cd = ctor->getConstructor();
                if (!cd) {
                    st.clear();
                    return;
                }
                const unsigned num_params = cd->getNumParams();
                for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                    if (i >= num_params) {
                        st.clear();
                        return;
                    }
                    invalidate_non_const_arg(cd->getParamDecl(i)->getType(), ctor->getArg(i), st);
                }
                return;
            }
            if (const auto* bin = dyn_cast<BinaryOperator>(s); bin && bin->isAssignmentOp()) {
                self(bin->getRHS(), st, depth + 1, self);
                self(bin->getLHS(), st, depth + 1, self);
                invalidate_target(bin->getLHS(), st);
                return;
            }
            if (const auto* uop = dyn_cast<UnaryOperator>(s);
                uop && uop->isIncrementDecrementOp()) {
                self(uop->getSubExpr(), st, depth + 1, self);
                invalidate_target(uop->getSubExpr(), st);
                return;
            }
            if (const auto* new_e = dyn_cast<CXXNewExpr>(s);
                new_e && new_e->getNumPlacementArgs() > 0) {
                st.clear();
                return;
            }
            for (const Stmt* child : s->children())
                if (child) self(child, st, depth + 1, self);
        };

        std::map<const CFGBlock*, std::set<const VarDecl*>> incoming;
        incoming.emplace(&graph->getEntry(), std::set<const VarDecl*>{});
        std::deque<const CFGBlock*> work{&graph->getEntry()};
        unsigned steps = 0;
        const unsigned max_steps = graph->getNumBlockIDs() * 16 + 64;
        while (!work.empty() && steps++ < max_steps) {
            const auto* block = work.front();
            work.pop_front();
            std::set<const VarDecl*> out = incoming.at(block);
            const Stmt* term = block->getTerminatorStmt();
            const bool last_is_throw = !block->empty() && block->back().getAs<CFGStmt>() &&
                                       isa<CXXThrowExpr>(block->back().getAs<CFGStmt>()->getStmt());
            const bool is_throw_term = (term && isa<CXXThrowExpr>(term)) || last_is_throw;
            const bool has_eh_edges =
                !block->getTerminator().isValid() && block->succ_size() > 1 && !block->empty();
            std::set<const VarDecl*> eh_state = out;
            const size_t n = block->size();
            for (size_t i = 0; i < n; ++i) {
                const bool is_tail = has_eh_edges && i + 1 == n;
                if (is_tail) eh_state = out;
                if (auto item = (*block)[i].getAs<CFGStmt>())
                    transfer(item->getStmt(), out, 0, transfer);
                else if (auto dtor_item = (*block)[i].getAs<CFGImplicitDtor>()) {
                    const CXXDestructorDecl* d = dtor_item->getDestructorDecl(context);
                    if (!d || !d->isTrivial()) out.clear();
                }
                if (is_tail) intersect_from(eh_state, out);
            }
            if (!has_eh_edges) eh_state = out;
            size_t succ_idx = 0;
            for (const auto& edge : block->succs()) {
                const auto* next = edge.getReachableBlock();
                const size_t idx = succ_idx++;
                if (!next) continue;
                const bool is_eh_edge = (has_eh_edges && idx > 0) || is_throw_term;
                if (is_eh_edge && next == &graph->getExit()) continue;
                const std::set<const VarDecl*>& edge_state = is_eh_edge ? eh_state : out;
                auto [it, fresh] = incoming.try_emplace(next, edge_state);
                if (fresh || intersect_from(it->second, edge_state)) work.push_back(next);
            }
        }
        if (!work.empty()) return {};
        auto exit_it = incoming.find(&graph->getExit());
        if (exit_it == incoming.end()) return {};
        return exit_it->second;
    }

    void weaken_ptr_targets_subtree(const FieldPath& root, CryptoState& state) const {
        if (!root.first && root.second.empty()) return;
        for (auto it = state.ptr_targets.lower_bound({root.first, {}});
             it != state.ptr_targets.end() && it->first.first == root.first; ++it) {
            if (!CryptoState::is_prefix(root.second, it->first.second)) continue;
            std::set<WriteTarget> weakened;
            for (WriteTarget wt : it->second) {
                wt.is_weak = true;
                wt.via_indirection = true;
                weakened.insert(std::move(wt));
            }
            it->second = std::move(weakened);
            state.ptr_unknown.insert(it->first);
        }
        state.ptr_unknown.insert(root);
    }

    void weaken_ptr_targets_for_write_targets(llvm::ArrayRef<WriteTarget> targets,
                                              CryptoState& state) const {
        for (const WriteTarget& t : targets) {
            QualType ty;
            FieldPath key;
            if (t.is_field) {
                if (!t.field.first || t.field.second.empty()) continue;
                ty = t.field.second.back()->getType();
                key = t.field;
            } else if (t.var) {
                ty = t.var->getType();
                key = {t.var, {}};
            } else {
                continue;
            }
            if (ty.isNull()) continue;
            ty = ty.getNonReferenceType();
            if (ty->isArrayType()) ty = context.getBaseElementType(ty);
            if (!ty->isPointerType() && !ty->isRecordType()) continue;
            weaken_ptr_targets_subtree(key, state);
        }
    }

    static const FunctionProtoType* extract_callee_proto(
        const CallExpr* call, const FunctionDecl* callee,
        const BinaryOperator** out_pmf_bin = nullptr) {
        if (out_pmf_bin) *out_pmf_bin = nullptr;
        if (callee) return callee->getType()->getAs<FunctionProtoType>();
        if (!call || !call->getCallee()) return nullptr;
        const Expr* ce = unwrap_value_wrappers(call->getCallee());
        while (const auto* cast = dyn_cast_or_null<ExplicitCastExpr>(ce)) {
            if (cast->getCastKind() != CK_NoOp) break;
            ce = unwrap_value_wrappers(cast->getSubExpr());
        }
        if (!ce) return nullptr;
        if (const auto* bin = dyn_cast<BinaryOperator>(ce);
            bin && (bin->getOpcode() == BO_PtrMemD || bin->getOpcode() == BO_PtrMemI)) {
            if (const auto* mpt = bin->getRHS()->getType()->getAs<MemberPointerType>();
                mpt && mpt->isMemberFunctionPointer()) {
                if (out_pmf_bin) *out_pmf_bin = bin;
                return mpt->getPointeeType()->getAs<FunctionProtoType>();
            }
            return nullptr;
        }
        QualType cty = ce->getType().getNonReferenceType();
        if (cty->isPointerType()) cty = cty->getPointeeType().getNonReferenceType();
        return cty->getAs<FunctionProtoType>();
    }

    static bool is_const_ref_to_mut_ptr(QualType pt) {
        if (!pt->isReferenceType()) return false;
        const QualType non_ref = pt.getNonReferenceType();
        return non_ref.isConstQualified() && non_ref->isPointerType() &&
               !non_ref->getPointeeType().isConstQualified() && !non_ref->isFunctionPointerType();
    }

    void propagate_mutable_args(const FunctionDecl* callee, const FunctionProtoType* proto,
                                llvm::ArrayRef<const Expr*> args, unsigned arg_offset,
                                CryptoState& state) {
        const bool can_merge_aliases =
            !callee ||
            (!has_annot(callee, "safecpp.redacted") && !is_secure_zero_name(callee));
        const unsigned num_params =
            callee ? callee->getNumParams() : (proto ? proto->getNumParams() : 0);
        bool needs_alias_merge = false;
        if (can_merge_aliases && (callee || proto)) {
            for (unsigned i = arg_offset; i < args.size(); ++i) {
                const unsigned p_idx = i - arg_offset;
                if (p_idx >= num_params) break;
                const QualType pty =
                    callee ? callee->getParamDecl(p_idx)->getType() : proto->getParamType(p_idx);
                const QualType non_ref = pty.getNonReferenceType();
                const bool is_mut_rec_or_ptr =
                    (pty->isReferenceType() && !non_ref.isConstQualified() &&
                     (non_ref->isRecordType() ||
                      (non_ref->isPointerType() && !non_ref->isFunctionPointerType()))) ||
                    (pty->isReferenceType() && non_ref->isRecordType() &&
                     record_has_mutable_field(non_ref->getAsCXXRecordDecl())) ||
                    (pty->isPointerType() && !pty->isFunctionPointerType() &&
                     ((!pty->getPointeeType().isConstQualified() &&
                       (pty->getPointeeType().getNonReferenceType()->isRecordType() ||
                        (pty->getPointeeType()->isPointerType() &&
                         !pty->getPointeeType()->isFunctionPointerType()))) ||
                      (pty->getPointeeType().getNonReferenceType()->isRecordType() &&
                       record_has_mutable_field(
                           pty->getPointeeType().getNonReferenceType()->getAsCXXRecordDecl()))));
                if (is_mut_rec_or_ptr) {
                    needs_alias_merge = true;
                    break;
                }
            }
        }
        const CryptoState pre_state = needs_alias_merge ? state : CryptoState{};
        const llvm::ArrayRef<const Expr*> eff_args =
            arg_offset <= args.size() ? args.slice(arg_offset) : llvm::ArrayRef<const Expr*>{};
        for (unsigned i = arg_offset; i < args.size(); ++i) {
            const unsigned p_idx = i - arg_offset;
            const Expr* arg = args[i];
            if (!arg) continue;
            bool may_write = false;
            bool is_ref_param = false;
            bool pointee_only = false;
            bool ref_pointee_mutable = true;
            QualType pt;
            if (p_idx < num_params && (callee || proto)) {
                pt = callee ? callee->getParamDecl(p_idx)->getType() : proto->getParamType(p_idx);
                const QualType non_ref = pt.getNonReferenceType();
                if (pt->isPointerType() && !pt->getPointeeType().isConstQualified() &&
                    !pt->isFunctionPointerType()) {
                    may_write = true;
                } else if (pt->isReferenceType() && !non_ref.isConstQualified()) {
                    may_write = true;
                    is_ref_param = true;
                    ref_pointee_mutable = !non_ref->isPointerType() ||
                                          !non_ref->getPointeeType().isConstQualified();
                } else if (is_const_ref_to_mut_ptr(pt)) {
                    may_write = true;
                    pointee_only = true;
                } else if (pt->isReferenceType() && non_ref->isRecordType() &&
                           record_has_mutable_field(non_ref->getAsCXXRecordDecl())) {
                    may_write = true;
                    is_ref_param = true;
                } else if (pt->isPointerType() && !pt->isFunctionPointerType() &&
                           pt->getPointeeType().getNonReferenceType()->isRecordType() &&
                           record_has_mutable_field(
                               pt->getPointeeType().getNonReferenceType()->getAsCXXRecordDecl())) {
                    may_write = true;
                }
            } else if ((!callee && !proto) || p_idx >= num_params) {
                if (arg->getType()->isPointerType() &&
                    !arg->getType()->getPointeeType().isConstQualified() &&
                    !arg->getType()->isFunctionPointerType()) {
                    may_write = true;
                }
            }
            if (!may_write) continue;
            llvm::SmallVector<WriteTarget, 4> targets;
            if (pointee_only) {
                std::set<WriteTarget> ptr_targets;
                collect_pointer_expr_targets(arg, state, ptr_targets);
                for (const WriteTarget& wt : ptr_targets) targets.push_back(wt);
                dirty_write_targets(targets, state);
                weaken_ptr_targets_for_write_targets(targets, state);
            } else if (is_ref_param) {
                collect_write_targets(arg, state, targets);
                dirty_write_targets(targets, state);
                weaken_ptr_targets_for_write_targets(targets, state);
                if (arg->getType()->isPointerType() && ref_pointee_mutable) {
                    llvm::SmallVector<WriteTarget, 4> pointees;
                    std::set<WriteTarget> ptr_targets;
                    collect_pointer_expr_targets(arg, state, ptr_targets);
                    for (const WriteTarget& wt : ptr_targets) pointees.push_back(wt);
                    dirty_write_targets(pointees, state);
                    weaken_ptr_targets_for_write_targets(pointees, state);
                }
            } else if (arg->getType()->isPointerType()) {
                std::set<WriteTarget> ptr_targets;
                const bool ok = collect_pointer_expr_targets(arg, state, ptr_targets);
                for (const WriteTarget& wt : ptr_targets) targets.push_back(wt);
                if (!ok) collect_write_targets(arg, state, targets);
                dirty_write_targets(targets, state);
                weaken_ptr_targets_for_write_targets(targets, state);
            } else {
                collect_write_targets(arg, state, targets);
                dirty_write_targets(targets, state);
                weaken_ptr_targets_for_write_targets(targets, state);
            }
            if (needs_alias_merge && !pointee_only && !pt.isNull() && !targets.empty()) {
                const QualType non_ref = pt.getNonReferenceType();
                const QualType dst_ty =
                    pt->isReferenceType()
                        ? non_ref
                        : (pt->isPointerType() && !pt->isFunctionPointerType()
                               ? pt->getPointeeType().getNonReferenceType()
                               : QualType());
                if (!dst_ty.isNull() &&
                    (dst_ty->isRecordType() ||
                     (dst_ty->isPointerType() && !dst_ty->isFunctionPointerType()))) {
                    CallArgTargets other_targets;
                    collect_call_arg_ptr_targets(eff_args, callee, pre_state, other_targets, 0,
                                                 /*skip_idx=*/p_idx, proto);
                    if (!other_targets.empty()) {
                        for (const WriteTarget& t : targets) {
                            const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                            if (!fp.first && fp.second.empty()) continue;
                            if (dst_ty->isRecordType()) {
                                add_record_ptr_field_targets(fp, dst_ty, other_targets, state);
                            } else {
                                const auto& chosen = dst_ty->getPointeeType().isConstQualified()
                                                         ? other_targets.all_ptr
                                                         : other_targets.mut_ptr;
                                if (chosen.empty()) continue;
                                auto& out_set = state.ptr_targets[fp];
                                for (WriteTarget wt : chosen) {
                                    wt.is_weak = true;
                                    wt.via_indirection = true;
                                    out_set.insert(std::move(wt));
                                }
                                state.ptr_unknown.insert(fp);
                                record_enclosing_ptr_targets(fp, chosen);
                            }
                        }
                    }
                }
            }
        }
    }

    void add_record_ptr_field_offsets(const FieldPath& root, QualType rec_type,
                                      CryptoState& state, unsigned depth = 0) {
        if (depth > 8 || rec_type.isNull()) return;
        const auto* rec = rec_type->getAsCXXRecordDecl();
        const auto* def = rec ? rec->getDefinition() : nullptr;
        if (!def) return;
        for (const auto& base : def->bases()) {
            add_record_ptr_field_offsets(root, base.getType(), state, depth + 1);
        }
        for (const auto* field : def->fields()) {
            if (field->isUnnamedBitField()) continue;
            FieldPath child = root;
            child.second.push_back(field->getCanonicalDecl());
            const QualType fty = field->getType().getNonReferenceType();
            const QualType elem_ty =
                fty->isArrayType() ? context.getBaseElementType(fty) : fty;
            if (elem_ty->isPointerType()) {
                add_tainted_offset_path(child, state);
            } else if (elem_ty->isRecordType()) {
                add_record_ptr_field_offsets(child, elem_ty, state, depth + 1);
            }
        }
    }

    void taint_mutable_out_params(const FunctionDecl* callee, const FunctionProtoType* proto,
                                  llvm::ArrayRef<const Expr*> args, unsigned arg_offset,
                                  CryptoState& state, bool receiver_sensitive = false) {
        if (callee && (has_annot(callee, "safecpp.redacted") || is_secure_zero_name(callee)))
            return;
        if (!callee && !proto) return;
        const unsigned num_params = callee ? callee->getNumParams() : proto->getNumParams();
        for (unsigned i = arg_offset; i < args.size(); ++i) {
            const unsigned p_idx = i - arg_offset;
            if (p_idx >= num_params) break;
            const Expr* arg = args[i];
            if (!arg) continue;
            const QualType pt =
                callee ? callee->getParamDecl(p_idx)->getType() : proto->getParamType(p_idx);
            const QualType non_ref = pt.getNonReferenceType();
            const bool is_mut_ptr = pt->isPointerType() &&
                                    !pt->getPointeeType().isConstQualified() &&
                                    !pt->isFunctionPointerType();
            const bool is_mut_ref = pt->isReferenceType() && !non_ref.isConstQualified();
            const bool is_cref_mut_ptr = is_const_ref_to_mut_ptr(pt);
            const bool is_cref_mut_record =
                pt->isReferenceType() && non_ref->isRecordType() &&
                record_has_mutable_field(non_ref->getAsCXXRecordDecl());
            const bool is_cptr_mut_record =
                pt->isPointerType() && !pt->isFunctionPointerType() &&
                pt->getPointeeType().getNonReferenceType()->isRecordType() &&
                record_has_mutable_field(
                    pt->getPointeeType().getNonReferenceType()->getAsCXXRecordDecl());
            if (!is_mut_ptr && !is_mut_ref && !is_cref_mut_ptr && !is_cref_mut_record &&
                !is_cptr_mut_record)
                continue;
            bool source_sensitive = receiver_sensitive;
            if (!source_sensitive) {
                for (unsigned j = arg_offset; j < args.size(); ++j) {
                    if (j != i && args[j] && expr_is_sensitive(args[j], state)) {
                        source_sensitive = true;
                        break;
                    }
                }
            }
            if (!source_sensitive) continue;
            const FieldDecl* arrow_field = nullptr;
            if (const auto* mem = dyn_cast<MemberExpr>(arg->IgnoreParenImpCasts());
                mem && mem->isArrow() &&
                !isa<CXXThisExpr>(mem->getBase()->IgnoreParenImpCasts())) {
                if (const auto* f = dyn_cast<FieldDecl>(mem->getMemberDecl());
                    f && !f->getType()->isReferenceType())
                    arrow_field = f->getCanonicalDecl();
            }
            llvm::SmallVector<WriteTarget, 4> targets;
            if (is_mut_ref || is_cref_mut_record) {
                collect_write_targets(arg, state, targets);
            } else if (is_cref_mut_ptr) {
                std::set<WriteTarget> ptr_targets;
                collect_pointer_expr_targets(arg, state, ptr_targets);
                for (const WriteTarget& wt : ptr_targets) targets.push_back(wt);
            } else {
                std::set<WriteTarget> ptr_targets;
                const bool ok = collect_pointer_expr_targets(arg, state, ptr_targets);
                for (const WriteTarget& wt : ptr_targets) targets.push_back(wt);
                if (!ok) collect_write_targets(arg, state, targets);
            }
            taint_write_targets(targets, state);

            // Propagate pointer-offset taint only when the callee can overwrite a pointer
            // address itself (T*&, T*&&, T**, T** const&, or record-bearing out-params),
            // never for plain byte buffers (u8* out).
            const QualType dst_ty = (is_mut_ref || is_cref_mut_record)
                                        ? non_ref
                                        : non_ref->getPointeeType().getNonReferenceType();
            if (!dst_ty.isNull() && (dst_ty->isPointerType() || dst_ty->isRecordType())) {
                for (const WriteTarget& t : targets) {
                    const FieldPath fp =
                        t.is_field
                            ? t.field
                            : (arrow_field && t.var ? FieldPath{t.var, {arrow_field}}
                                                    : FieldPath{t.var, {}});
                    if (!fp.first && fp.second.empty()) continue;
                    if (dst_ty->isPointerType())
                        add_tainted_offset_path(fp, state);
                    else
                        add_record_ptr_field_offsets(fp, dst_ty, state);
                }
            }
        }
    }

    void propagate_nested_construct_effects(const Stmt* stmt, CryptoState& state,
                                            unsigned depth = 0) {
        if (!stmt || depth > 24 || is_unevaluated_builtin_node(stmt)) return;
        if (isa<CXXDefaultArgExpr, CXXDefaultInitExpr>(stmt)) return;
        if (isa<LambdaExpr, UnaryExprOrTypeTraitExpr, CXXNoexceptExpr, RequiresExpr>(stmt))
            return;
        if (const auto* typeid_expr = dyn_cast<CXXTypeidExpr>(stmt);
            typeid_expr && !typeid_expr->isTypeOperand() &&
            !typeid_expr->isPotentiallyEvaluated())
            return;
        if (const auto* choose = dyn_cast<ChooseExpr>(stmt)) {
            if (!choose->isConditionDependent())
                propagate_nested_construct_effects(choose->getChosenSubExpr(), state, depth + 1);
            return;
        }
        if (const auto* generic = dyn_cast<GenericSelectionExpr>(stmt)) {
            if (!generic->isResultDependent())
                propagate_nested_construct_effects(generic->getResultExpr(), state, depth + 1);
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(stmt)) {
            propagate_nested_construct_effects(cond->getCond(), state, depth + 1);
            bool value = false;
            const bool constant = constant_boolean_condition(cond->getCond(), value);
            if (constant) {
                propagate_nested_construct_effects(value ? cond->getTrueExpr()
                                                         : cond->getFalseExpr(),
                                                   state, depth + 1);
            } else {
                CryptoState yes = state;
                CryptoState no = state;
                propagate_nested_construct_effects(cond->getTrueExpr(), yes, depth + 1);
                propagate_nested_construct_effects(cond->getFalseExpr(), no, depth + 1);
                state = yes;
                state.merge_all_from(no);
            }
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(stmt)) {
            propagate_nested_construct_effects(bcond->getCommon(), state, depth + 1);
            bool value = false;
            const bool constant = constant_boolean_condition(bcond->getCond(), value);
            if (constant) {
                if (!value)
                    propagate_nested_construct_effects(bcond->getFalseExpr(), state, depth + 1);
            } else {
                CryptoState no = state;
                propagate_nested_construct_effects(bcond->getFalseExpr(), no, depth + 1);
                state.merge_all_from(no);
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(stmt);
            bin && (bin->getOpcode() == BO_LAnd || bin->getOpcode() == BO_LOr)) {
            propagate_nested_construct_effects(bin->getLHS(), state, depth + 1);
            bool value = false;
            const bool constant = constant_boolean_condition(bin->getLHS(), value);
            const bool rhs_runs = !constant ||
                (bin->getOpcode() == BO_LAnd ? value : !value);
            if (!rhs_runs) return;
            if (constant) {
                propagate_nested_construct_effects(bin->getRHS(), state, depth + 1);
            } else {
                CryptoState skipped = state;
                CryptoState executed = state;
                propagate_nested_construct_effects(bin->getRHS(), executed, depth + 1);
                state = executed;
                state.merge_all_from(skipped);
            }
            return;
        }
        for (const Stmt* child : stmt->children()) {
            if (child) propagate_nested_construct_effects(child, state, depth + 1);
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(stmt))
            propagate_construct_effects(ctor, state);
    }

    void propagate_construct_effects(const CXXConstructExpr* ctor, CryptoState& state) {
        if (!ctor) return;
        const auto* cd = ctor->getConstructor();
        if (!cd || cd->isCopyOrMoveConstructor()) return;
        const FunctionProtoType* proto = cd->getType()->getAs<FunctionProtoType>();
        const llvm::ArrayRef<const Expr*> args(ctor->getArgs(), ctor->getNumArgs());
        propagate_mutable_args(cd, proto, args, 0, state);
        taint_mutable_out_params(cd, proto, args, 0, state);
    }

    void collect_root_mutable_targets(const FieldPath& root, const CryptoState& state,
                                      std::set<WriteTarget>& out, unsigned depth = 0) const {
        if (depth > 8) return;
        if (root.second.empty() && root.first) {
            if (auto it = state.dtor_captured_targets.find(root.first);
                it != state.dtor_captured_targets.end()) {
                out.insert(it->second.begin(), it->second.end());
            }
        }
        for (auto it = state.ptr_targets.lower_bound({root.first, {}});
             it != state.ptr_targets.end() && it->first.first == root.first; ++it) {
            if (!CryptoState::is_prefix(root.second, it->first.second)) continue;
            if (!it->first.second.empty()) {
                const QualType fty = context.getBaseElementType(
                    it->first.second.back()->getType().getNonReferenceType());
                if (fty->isPointerType() && fty->getPointeeType().isConstQualified()) continue;
            }
            out.insert(it->second.begin(), it->second.end());
        }
        for (auto it = state.ref_field_targets.lower_bound({root.first, {}});
             it != state.ref_field_targets.end() && it->first.first == root.first; ++it) {
            if (!CryptoState::is_prefix(root.second, it->first.second)) continue;
            if (it->first.second.empty()) continue;
            const QualType ref_non_ref = it->first.second.back()->getType().getNonReferenceType();
            if (!ref_non_ref.isConstQualified()) {
                out.insert(it->second.begin(), it->second.end());
            }
            if (ref_non_ref->isRecordType()) {
                for (const WriteTarget& t : it->second) {
                    const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                    if (fp.first || !fp.second.empty())
                        collect_root_mutable_targets(fp, state, out, depth + 1);
                }
            }
        }
    }

    void collect_receiver_mutable_targets(const Expr* obj, const CryptoState& state,
                                          std::set<WriteTarget>& out, unsigned depth = 0) const {
        if (!obj || depth > 12) return;
        obj = unwrap_value_wrappers(obj);
        while (obj) {
            if (const auto* cast = dyn_cast<ExplicitCastExpr>(obj);
                cast && cast->getCastKind() == CK_NoOp) {
                obj = unwrap_value_wrappers(cast->getSubExpr());
            } else if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(obj)) {
                obj = unwrap_value_wrappers(mte->getSubExpr());
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(obj)) {
                obj = unwrap_value_wrappers(bte->getSubExpr());
            } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(obj)) {
                obj = unwrap_value_wrappers(fce->getSubExpr());
            } else {
                break;
            }
        }
        if (!obj) return;
        if (isa<InitListExpr>(obj) || isa<CXXParenListInitExpr>(obj) ||
            isa<CXXConstructExpr>(obj)) {
            collect_dtor_captured_targets(obj, state, out, depth + 1);
            return;
        }
        auto add_root_targets = [&](const FieldPath& root) {
            collect_root_mutable_targets(root, state, out, 0);
        };
        if (isa<CXXThisExpr>(obj)) {
            add_root_targets({nullptr, {}});
            return;
        }
        if (obj->getType().getNonReferenceType()->isPointerType()) {
            std::set<WriteTarget> ptr_targets;
            collect_pointer_expr_targets(obj, state, ptr_targets, depth + 1);
            for (const WriteTarget& t : ptr_targets) {
                const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                if (fp.first || !fp.second.empty()) add_root_targets(fp);
            }
            return;
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(obj);
            uop && uop->getOpcode() == UO_Deref) {
            collect_receiver_mutable_targets(uop->getSubExpr(), state, out, depth + 1);
            return;
        }
        FieldPath path;
        if (bool crossed_array = false; member_path(obj, path, depth + 1, &crossed_array)) {
            add_root_targets(path);
            return;
        }
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(obj)) {
            collect_receiver_mutable_targets(sub->getBase(), state, out, depth + 1);
            return;
        }
        if (const auto* mem_expr = dyn_cast<MemberExpr>(obj)) {
            std::vector<const FieldDecl*> reversed_fields;
            const Expr* cur = mem_expr;
            while (const auto* m = dyn_cast_or_null<MemberExpr>(cur)) {
                if (m->isArrow()) break;
                const auto* f = dyn_cast<FieldDecl>(m->getMemberDecl());
                if (!f || reversed_fields.size() >= 16) break;
                reversed_fields.push_back(f->getCanonicalDecl());
                cur = unwrap_value_wrappers(m->getBase());
            }
            if (const auto* arrow = dyn_cast_or_null<MemberExpr>(cur);
                arrow && arrow->isArrow() &&
                !isa<CXXThisExpr>(arrow->getBase()->IgnoreParenImpCasts())) {
                if (const auto* f = dyn_cast<FieldDecl>(arrow->getMemberDecl())) {
                    reversed_fields.push_back(f->getCanonicalDecl());
                    std::vector<const FieldDecl*> tail(reversed_fields.rbegin(),
                                                       reversed_fields.rend());
                    std::set<WriteTarget> ptr_targets;
                    collect_pointer_expr_targets(arrow->getBase(), state, ptr_targets, depth + 1);
                    for (const WriteTarget& t : ptr_targets) {
                        FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                        if (!fp.first && fp.second.empty()) continue;
                        fp.second.insert(fp.second.end(), tail.begin(), tail.end());
                        add_root_targets(fp);
                    }
                    return;
                }
            }
            if (cur && cur != obj) {
                collect_receiver_mutable_targets(cur, state, out, depth + 1);
                return;
            }
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(obj)) {
            if (const auto* var = dyn_cast<VarDecl>(ref->getDecl())) {
                if (var->getType()->isReferenceType()) {
                    if (const Expr* ref_target = local_ref_target_expr(var, depth + 1)) {
                        collect_receiver_mutable_targets(ref_target, state, out, depth + 1);
                        return;
                    }
                    if (auto it = state.ref_targets.find(var); it != state.ref_targets.end()) {
                        for (const WriteTarget& t : it->second) {
                            const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                            if (fp.first || !fp.second.empty()) add_root_targets(fp);
                        }
                        return;
                    }
                }
                add_root_targets({var, {}});
                if (const auto* canonical = canonical_local_var(var); canonical && canonical != var)
                    add_root_targets({canonical, {}});
                return;
            }
        }
    }

    void apply_pointee_write_effects(const std::set<WriteTarget>& pointees, bool sens,
                                     bool off, CryptoState& state) {
        if (pointees.empty()) return;
        llvm::SmallVector<WriteTarget, 4> vec(pointees.begin(), pointees.end());
        dirty_write_targets(vec, state);
        weaken_ptr_targets_for_write_targets(vec, state);
        if (sens || off) taint_write_targets(vec, state);
        if (off) {
            for (const WriteTarget& t : vec) {
                const QualType target_ty =
                    t.is_field ? (t.field.second.empty()
                                      ? (t.field.first ? t.field.first->getType() : QualType())
                                      : t.field.second.back()->getType())
                               : (t.var ? t.var->getType() : QualType());
                const QualType non_ref =
                    target_ty.isNull() ? QualType() : target_ty.getNonReferenceType();
                const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                if (!non_ref.isNull() && non_ref->isPointerType())
                    add_tainted_offset_path(fp, state);
                else if (!non_ref.isNull() && non_ref->isRecordType())
                    add_record_ptr_field_offsets(fp, non_ref, state);
            }
        }
    }

    void propagate_receiver_pointee_effects(const Expr* obj, const CallExpr* call,
                                            const FunctionDecl* callee, unsigned arg_start,
                                            CryptoState& state) {
        if (!obj || !call) return;
        if (callee && (has_annot(callee, "safecpp.redacted") || is_secure_zero_name(callee)))
            return;
        std::set<WriteTarget> pointees;
        collect_receiver_mutable_targets(obj, state, pointees);
        if (pointees.empty()) return;
        bool any_arg_sens = expr_is_sensitive(obj, state);
        bool any_arg_offset = expr_has_tainted_offset_subtree(obj, state);
        for (unsigned i = arg_start; i < call->getNumArgs(); ++i) {
            const Expr* arg = call->getArg(i);
            if (!arg) continue;
            if (expr_is_sensitive(arg, state)) any_arg_sens = true;
            if (expr_has_tainted_offset_subtree(arg, state)) any_arg_offset = true;
        }
        apply_pointee_write_effects(pointees, any_arg_sens, any_arg_offset, state);
    }

    void propagate_record_arg_pointee_effects(const FunctionDecl* callee,
                                              llvm::ArrayRef<const Expr*> args,
                                              unsigned arg_offset, bool receiver_sensitive,
                                              bool receiver_offset, CryptoState& state) {
        if (callee && (has_annot(callee, "safecpp.redacted") || is_secure_zero_name(callee)))
            return;
        bool any_sens = receiver_sensitive;
        bool any_offset = receiver_offset;
        bool has_record_arg = false;
        for (unsigned i = arg_offset; i < args.size(); ++i) {
            const Expr* arg = args[i];
            if (!arg) continue;
            if (expr_is_sensitive(arg, state)) any_sens = true;
            if (expr_has_tainted_offset_subtree(arg, state)) any_offset = true;
            QualType ty = arg->getType().getNonReferenceType();
            if (ty->isPointerType()) ty = ty->getPointeeType().getNonReferenceType();
            if (ty->isRecordType()) has_record_arg = true;
        }
        if (!has_record_arg) return;
        std::set<WriteTarget> all_pointees;
        for (unsigned i = arg_offset; i < args.size(); ++i) {
            const Expr* arg = args[i];
            if (!arg) continue;
            QualType ty = arg->getType().getNonReferenceType();
            if (ty->isPointerType()) ty = ty->getPointeeType().getNonReferenceType();
            if (!ty->isRecordType()) continue;
            collect_receiver_mutable_targets(arg, state, all_pointees);
        }
        apply_pointee_write_effects(all_pointees, any_sens, any_offset, state);
    }

    void propagate_call_effects(const CallExpr* call, const FunctionDecl* callee,
                                CryptoState& state, bool allow_lambda_refresh) {
        if (!call) return;
        if (callee && is_secure_zero_name(callee)) {
            handle_secure_zero_call(call, callee, state);
            return;
        }
        // User-annotated SAFECPP_SECURE_ZERO helpers establish DSE-safe erasure, not
        // freedom from other side effects; apply normal call effects first, then any
        // verified wipe obligation erasure.
        const bool is_annotated_wipe = callee && is_secure_zero_callee(callee);

        // Refresh by-ref capture taint and propagate mutations/wipes when invoking a lambda.
        if (const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
            method && method->getParent() && method->getParent()->isLambda()) {
            const CXXRecordDecl* closure = method->getParent();
            if (allow_lambda_refresh) {
                if (auto lam_it = lambda_expr_by_closure.find(closure);
                    lam_it != lambda_expr_by_closure.end()) {
                    process_lambda(lam_it->second, state, /*ref_captures_only=*/true);
                }
            }
            if (auto it = lambda_dirty_caps.find(closure); it != lambda_dirty_caps.end()) {
                for (const VarDecl* v : it->second) {
                    if (is_rule_d_tracked_local(v)) {
                        state.dirty_locals.insert(v);
                    } else if (v->hasLocalStorage() && current_fn &&
                               v->getDeclContext() != current_fn) {
                        enclosing_dirty_writes.insert(v);
                    }
                }
            }
            if (auto pit = lambda_mutated_ptr_caps.find(closure);
                pit != lambda_mutated_ptr_caps.end()) {
                for (const FieldPath& fp : pit->second) {
                    weaken_ptr_targets_subtree(fp, state);
                    if (current_fn &&
                        ((fp.first == nullptr) ||
                         (fp.first->hasLocalStorage() && fp.first->getDeclContext() != current_fn))) {
                        enclosing_ptr_mutations.insert(fp);
                    }
                }
            }
            if (auto ait = lambda_assigned_ptr_targets.find(closure);
                ait != lambda_assigned_ptr_targets.end()) {
                for (const auto& [fp, targets] : ait->second) {
                    if (targets.empty()) continue;
                    auto& dst = state.ptr_targets[fp];
                    for (WriteTarget wt : targets) {
                        wt.is_weak = true;
                        wt.via_indirection = true;
                        dst.insert(std::move(wt));
                    }
                    state.ptr_unknown.insert(fp);
                    record_enclosing_ptr_targets(fp, targets);
                }
            }
            if (auto tit = lambda_tainted_caps.find(closure); tit != lambda_tainted_caps.end()) {
                for (const FieldPath& fp : tit->second) {
                    const FieldPath norm = truncate_at_union_boundary(fp);
                    if (norm.second.empty() && norm.first)
                        state.vars.insert(norm.first);
                    else
                        state.fields.insert(norm);
                    record_enclosing_taint_write(norm);
                }
            }
            if (auto toit = lambda_tainted_offset_caps.find(closure);
                toit != lambda_tainted_offset_caps.end()) {
                for (const FieldPath& fp : toit->second) {
                    const FieldPath norm = truncate_at_union_boundary(fp);
                    add_tainted_offset_path(fp, state);
                    if (norm.second.empty() && norm.first)
                        state.vars.insert(norm.first);
                    else
                        state.fields.insert(norm);
                    record_enclosing_taint_write(norm);
                }
            }
            if (auto wit = lambda_wiped_caps.find(callee); wit != lambda_wiped_caps.end()) {
                for (const VarDecl* v : wit->second) {
                    if (is_rule_d_tracked_local(v)) state.dirty_locals.erase(v);
                }
            }
        }

        bool receiver_sensitive = false;
        bool is_meta_mcall = false;
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call)) {
            is_meta_mcall = is_metadata_method_call(mcall);
            const bool recv_sens = expr_is_sensitive(mcall->getImplicitObjectArgument(), state);
            const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
            if (!is_meta_mcall && (!method || !method->isStatic())) receiver_sensitive = recv_sens;

            // Preserve pointer out-param taint for sensitive_value::try_forward without
            // tainting its public length out-parameter (`&out_len`).
            if (is_meta_mcall && recv_sens && method &&
                is_safecpp_record(method->getParent(), "sensitive_value") &&
                method->getName() == "try_forward" && mcall->getNumArgs() >= 4) {
                const Expr* arg = mcall->getArg(3);
                std::set<WriteTarget> ptr_targets;
                if (collect_pointer_expr_targets(arg, state, ptr_targets) && !ptr_targets.empty()) {
                    llvm::SmallVector<WriteTarget, 4> targets(ptr_targets.begin(),
                                                              ptr_targets.end());
                    taint_write_targets(targets, state);
                } else if (const Expr* sub = safecpp_addr_of_operand(arg->IgnoreParenImpCasts());
                           sub && sub->getType()->isPointerType()) {
                    llvm::SmallVector<WriteTarget, 4> targets;
                    collect_write_targets(sub, state, targets);
                    taint_write_targets(targets, state);
                }
            }
            // Non-const member calls on a tracked local may write to it or rebind pointer fields.
            if (method && !method->isStatic() && !is_metadata_method_call(mcall)) {
                propagate_receiver_pointee_effects(mcall->getImplicitObjectArgument(), call, callee,
                                                   0, state);
            }
            const QualType mcall_recv_ty = mcall->getObjectType().getNonReferenceType();
            const bool mcall_may_mutate =
                method && !method->isStatic() &&
                (!method->isConst() ||
                 (!is_metadata_method_call(mcall) &&
                  record_has_mutable_field(mcall_recv_ty->getAsCXXRecordDecl())));
            if (mcall_may_mutate) {
                llvm::SmallVector<WriteTarget, 4> targets;
                const Expr* obj = mcall->getImplicitObjectArgument();
                if (obj && obj->getType().getNonReferenceType()->isPointerType() &&
                    !isa<CXXThisExpr>(obj->IgnoreParenImpCasts())) {
                    std::set<WriteTarget> ptr_targets;
                    const bool ok = collect_pointer_expr_targets(obj, state, ptr_targets);
                    for (const WriteTarget& wt : ptr_targets) targets.push_back(wt);
                    if (!ok) collect_write_targets(obj, state, targets);
                } else {
                    collect_write_targets(obj, state, targets);
                }
                CallArgTargets mcall_arg_targets;
                if (mcall_recv_ty->isRecordType() && !is_metadata_method_call(mcall) &&
                    !has_annot(method, "safecpp.redacted") && !is_secure_zero_name(method)) {
                    const llvm::ArrayRef<const Expr*> margs(mcall->getArgs(), mcall->getNumArgs());
                    collect_call_arg_ptr_targets(margs, method, state, mcall_arg_targets);
                }
                dirty_write_targets(targets, state);
                weaken_ptr_targets_for_write_targets(targets, state);
                if (!mcall_arg_targets.empty()) {
                    for (const WriteTarget& t : targets) {
                        const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                        if (!fp.first && fp.second.empty()) continue;
                        add_record_ptr_field_targets(fp, mcall_recv_ty, mcall_arg_targets, state);
                    }
                }
                if (!is_metadata_method_call(mcall) && !has_annot(method, "safecpp.redacted") &&
                    !is_secure_zero_name(method)) {
                    bool any_arg_sens = false;
                    for (unsigned i = 0; i < mcall->getNumArgs(); ++i) {
                        if (mcall->getArg(i) && expr_is_sensitive(mcall->getArg(i), state)) {
                            any_arg_sens = true;
                            break;
                        }
                    }
                    if (any_arg_sens) {
                        taint_write_targets(targets, state);
                        if (mcall_recv_ty->isRecordType()) {
                            for (const WriteTarget& t : targets) {
                                const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                                if (!fp.first && fp.second.empty()) continue;
                                add_record_ptr_field_offsets(fp, mcall_recv_ty, state);
                            }
                        }
                    }
                }
            }
        }

        // Non-const (or mutable-field const) overloaded member operators.
        if (const auto* oce = dyn_cast<CXXOperatorCallExpr>(call); oce && oce->getNumArgs() >= 1) {
            const auto* method = dyn_cast_or_null<CXXMethodDecl>(callee);
            if (method && !method->isStatic() && method->getParent() &&
                !method->getParent()->isLambda()) {
                receiver_sensitive = expr_is_sensitive(oce->getArg(0), state);
                propagate_receiver_pointee_effects(oce->getArg(0), call, callee, 1, state);
                const QualType oce_recv_ty = oce->getArg(0)->getType().getNonReferenceType();
                const bool oce_may_mutate =
                    !method->isConst() ||
                    record_has_mutable_field(oce_recv_ty->getAsCXXRecordDecl());
                if (oce_may_mutate) {
                    llvm::SmallVector<WriteTarget, 4> targets;
                    collect_write_targets(oce->getArg(0), state, targets);
                    dirty_write_targets(targets, state);
                    weaken_ptr_targets_for_write_targets(targets, state);
                    if (!has_annot(method, "safecpp.redacted") && !is_secure_zero_name(method)) {
                        bool any_rhs_sens = false;
                        for (unsigned i = 1; i < oce->getNumArgs(); ++i) {
                            if (oce->getArg(i) && expr_is_sensitive(oce->getArg(i), state)) {
                                any_rhs_sens = true;
                                break;
                            }
                        }
                        if (any_rhs_sens) {
                            taint_write_targets(targets, state);
                            if (oce_recv_ty->isRecordType()) {
                                for (const WriteTarget& t : targets) {
                                    const FieldPath fp =
                                        t.is_field ? t.field : FieldPath{t.var, {}};
                                    if (!fp.first && fp.second.empty()) continue;
                                    add_record_ptr_field_offsets(fp, oce_recv_ty, state);
                                }
                            }
                        }
                    }
                }
            }
        }

        // Propagate byte copies (memcpy / memmove / strncpy / bcopy).
        ByteWriteOp byte_op;
        if (match_byte_write_op(call, byte_op) && byte_op.dst) {
            llvm::SmallVector<WriteTarget, 4> dst_targets;
            std::set<WriteTarget> ptr_targets;
            const bool ptr_ok = collect_pointer_expr_targets(byte_op.dst, state, ptr_targets);
            for (const WriteTarget& wt : ptr_targets) dst_targets.push_back(wt);
            const bool dst_is_ptr_targets = !ptr_targets.empty();
            if (!ptr_ok || dst_targets.empty())
                collect_write_targets(byte_op.dst, state, dst_targets);
            const bool src_sensitive = byte_op.src && expr_is_sensitive(byte_op.src, state);
            if (src_sensitive) taint_write_targets(dst_targets, state);
            llvm::SmallVector<WriteTarget, 4> src_targets;
            bool copy_src_meta = false;
            if (byte_op.is_raw_copy && byte_op.src && !dst_targets.empty()) {
                std::set<WriteTarget> src_ptr_targets;
                const bool src_ptr_ok =
                    collect_pointer_expr_targets(byte_op.src, state, src_ptr_targets);
                for (const WriteTarget& wt : src_ptr_targets) src_targets.push_back(wt);
                if (!src_ptr_ok || src_targets.empty())
                    collect_write_targets(byte_op.src, state, src_targets);
                auto has_copyable_meta = [&](const FieldPath& fp) {
                    if (!fp.first && fp.second.empty()) return false;
                    if (fp.second.empty() && state.tainted_offset_vars.count(fp.first))
                        return true;
                    auto has_prefix = [&](const auto& c) {
                        for (auto it = c.lower_bound({fp.first, {}});
                             it != c.end() && it->first == fp.first; ++it) {
                            if (CryptoState::is_prefix(fp.second, it->second)) return true;
                        }
                        return false;
                    };
                    auto has_map_prefix = [&](const auto& m) {
                        for (auto it = m.lower_bound({fp.first, {}});
                             it != m.end() && it->first.first == fp.first; ++it) {
                            if (CryptoState::is_prefix(fp.second, it->first.second)) return true;
                        }
                        return false;
                    };
                    return has_map_prefix(state.ptr_targets) || has_prefix(state.ptr_unknown) ||
                           has_map_prefix(state.ref_field_targets) ||
                           has_prefix(state.ref_field_unknown) ||
                           has_prefix(state.tainted_offset_fields);
                };
                for (const WriteTarget& st : src_targets) {
                    const FieldPath src_fp = st.is_field ? st.field : FieldPath{st.var, {}};
                    if (has_copyable_meta(src_fp)) {
                        copy_src_meta = true;
                        break;
                    }
                }
            }
            const CryptoState src_state = copy_src_meta ? state : CryptoState{};
            dirty_write_targets(dst_targets, state);
            weaken_ptr_targets_for_write_targets(dst_targets, state);
            if (byte_op.is_raw_copy && src_sensitive && dst_is_ptr_targets) {
                // Only infer pointer-offset taint from raw-copy sensitivity when the source
                // object is non-pointer (e.g. `memcpy(&p, &addr, sizeof(p))`). When copying a
                // pointer variable (e.g. `memcpy(&p, &q, sizeof(p))` with `q = key`), exact
                // offset taint is already copied by `copy_src_meta` below.
                bool src_has_non_ptr_target = src_targets.empty();
                for (const WriteTarget& st : src_targets) {
                    const QualType src_ty =
                        st.is_field ? (st.field.second.empty()
                                           ? (st.field.first ? st.field.first->getType()
                                                             : QualType())
                                           : st.field.second.back()->getType())
                                    : (st.var ? st.var->getType() : QualType());
                    if (src_ty.isNull() ||
                        (!src_ty.getNonReferenceType()->isPointerType() &&
                         !src_ty.getNonReferenceType()->isMemberPointerType())) {
                        src_has_non_ptr_target = true;
                        break;
                    }
                }
                if (src_has_non_ptr_target) {
                    for (const WriteTarget& dt : dst_targets) {
                        const QualType target_ty =
                            dt.is_field ? (dt.field.second.empty()
                                               ? (dt.field.first ? dt.field.first->getType()
                                                                 : QualType())
                                               : dt.field.second.back()->getType())
                                        : (dt.var ? dt.var->getType() : QualType());
                        if (target_ty.isNull()) continue;
                        const QualType non_ref = target_ty.getNonReferenceType();
                        const FieldPath dst_fp = dt.is_field ? dt.field : FieldPath{dt.var, {}};
                        if (non_ref->isPointerType() || non_ref->isMemberPointerType()) {
                            add_tainted_offset_path(dst_fp, state);
                        } else if (non_ref->isRecordType()) {
                            add_record_ptr_field_offsets(dst_fp, non_ref, state);
                        }
                    }
                }
            }
            if (copy_src_meta) {
                for (const WriteTarget& dt : dst_targets) {
                    const FieldPath dst_fp = dt.is_field ? dt.field : FieldPath{dt.var, {}};
                    if (!dst_fp.first && dst_fp.second.empty()) continue;
                    for (const WriteTarget& st : src_targets) {
                        const FieldPath src_fp = st.is_field ? st.field : FieldPath{st.var, {}};
                        if (!src_fp.first && src_fp.second.empty()) continue;
                        copy_ptr_targets_subtree(src_fp, dst_fp, src_state, state,
                                                 /*weaken=*/true);
                        for (auto it = src_state.ptr_targets.lower_bound({src_fp.first, {}});
                             it != src_state.ptr_targets.end() && it->first.first == src_fp.first;
                             ++it) {
                            if (!CryptoState::is_prefix(src_fp.second, it->first.second)) continue;
                            std::vector<const FieldDecl*> mapped = dst_fp.second;
                            mapped.insert(mapped.end(),
                                          it->first.second.begin() + src_fp.second.size(),
                                          it->first.second.end());
                            record_enclosing_ptr_targets({dst_fp.first, std::move(mapped)},
                                                         it->second);
                        }
                        if (src_fp.second.empty() &&
                            src_state.tainted_offset_vars.count(src_fp.first)) {
                            add_tainted_offset_path(dst_fp, state);
                        }
                        for (auto it =
                                 src_state.tainted_offset_fields.lower_bound({src_fp.first, {}});
                             it != src_state.tainted_offset_fields.end() &&
                             it->first == src_fp.first;
                             ++it) {
                            if (!CryptoState::is_prefix(src_fp.second, it->second)) continue;
                            std::vector<const FieldDecl*> mapped = dst_fp.second;
                            mapped.insert(mapped.end(), it->second.begin() + src_fp.second.size(),
                                          it->second.end());
                            add_tainted_offset_path({dst_fp.first, std::move(mapped)}, state);
                        }
                    }
                }
            }
            return;
        }

        // Non-const pointer/reference args may mutate a tracked local sensitive buffer
        // or rebind a pointer / pointer-bearing record alias.
        const BinaryOperator* pmf_bin = nullptr;
        const FunctionProtoType* proto = extract_callee_proto(call, callee, &pmf_bin);
        if (pmf_bin && proto) {
            receiver_sensitive = expr_is_sensitive(pmf_bin->getLHS(), state);
            propagate_receiver_pointee_effects(pmf_bin->getLHS(), call, callee, 0, state);
            QualType recv_ty = pmf_bin->getLHS()->getType().getNonReferenceType();
            if (pmf_bin->getOpcode() == BO_PtrMemI && recv_ty->isPointerType())
                recv_ty = recv_ty->getPointeeType().getNonReferenceType();
            const bool pmf_may_mutate =
                !proto->isConst() || record_has_mutable_field(recv_ty->getAsCXXRecordDecl());
            if (pmf_may_mutate) {
                llvm::SmallVector<WriteTarget, 4> targets;
                if (pmf_bin->getOpcode() == BO_PtrMemD) {
                    collect_write_targets(pmf_bin->getLHS(), state, targets);
                } else {
                    std::set<WriteTarget> ptr_targets;
                    const bool ok =
                        collect_pointer_expr_targets(pmf_bin->getLHS(), state, ptr_targets);
                    for (const WriteTarget& wt : ptr_targets) targets.push_back(wt);
                    if (!ok) collect_write_targets(pmf_bin->getLHS(), state, targets);
                }
                dirty_write_targets(targets, state);
                weaken_ptr_targets_for_write_targets(targets, state);
                if (!callee || (!has_annot(callee, "safecpp.redacted") &&
                                !is_secure_zero_name(callee))) {
                    bool any_arg_sens = false;
                    for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                        if (call->getArg(i) && expr_is_sensitive(call->getArg(i), state)) {
                            any_arg_sens = true;
                            break;
                        }
                    }
                    if (any_arg_sens) {
                        taint_write_targets(targets, state);
                        if (recv_ty->isRecordType()) {
                            for (const WriteTarget& t : targets) {
                                const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                                if (!fp.first && fp.second.empty()) continue;
                                add_record_ptr_field_offsets(fp, recv_ty, state);
                            }
                        }
                    }
                }
            }
        }
        const unsigned arg_offset =
            isa<CXXOperatorCallExpr>(call) && isa_and_nonnull<CXXMethodDecl>(callee) &&
                    !cast<CXXMethodDecl>(callee)->isStatic()
                ? 1
                : 0;
        const llvm::ArrayRef<const Expr*> call_args(call->getArgs(), call->getNumArgs());
        propagate_mutable_args(callee, proto, call_args, arg_offset, state);
        if (!is_meta_mcall) {
            taint_mutable_out_params(callee, proto, call_args, arg_offset, state,
                                     receiver_sensitive);
            bool receiver_offset = false;
            if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(call))
                receiver_offset =
                    expr_has_tainted_offset_subtree(mcall->getImplicitObjectArgument(), state);
            else if (arg_offset == 1)
                receiver_offset = expr_has_tainted_offset_subtree(call->getArg(0), state);
            propagate_record_arg_pointee_effects(callee, call_args, arg_offset,
                                                 receiver_sensitive, receiver_offset, state);
        }
        if (is_annotated_wipe) handle_secure_zero_call(call, callee, state);
    }

    void process_lambda(const LambdaExpr* lambda, const CryptoState& state,
                        bool ref_captures_only = false) {
        if (!lambda) return;
        CXXRecordDecl* closure = lambda->getLambdaClass();
        CXXMethodDecl* call_op = lambda->getCallOperator();
        if (!closure || !call_op) return;
        lambda_expr_by_closure.try_emplace(closure, lambda);

        auto copy_this_state = [](CryptoState& dst, const CryptoState& src,
                                  bool check_ptr_mismatch) {
            for (auto it = src.fields.lower_bound({nullptr, {}});
                 it != src.fields.end() && it->first == nullptr; ++it) {
                dst.fields.insert(*it);
            }
            for (auto it = src.tainted_offset_fields.lower_bound({nullptr, {}});
                 it != src.tainted_offset_fields.end() && it->first == nullptr; ++it) {
                dst.tainted_offset_fields.insert(*it);
            }
            if (check_ptr_mismatch) {
                for (auto it = dst.ptr_targets.lower_bound({nullptr, {}});
                     it != dst.ptr_targets.end() && it->first.first == nullptr; ++it) {
                    if (it->second.empty()) continue;
                    auto oit = src.ptr_targets.find(it->first);
                    if (oit == src.ptr_targets.end() || oit->second.empty())
                        dst.ptr_unknown.insert(it->first);
                }
                for (auto it = src.ptr_targets.lower_bound({nullptr, {}});
                     it != src.ptr_targets.end() && it->first.first == nullptr; ++it) {
                    if (it->second.empty()) continue;
                    auto dit = dst.ptr_targets.find(it->first);
                    if (dit == dst.ptr_targets.end() || dit->second.empty())
                        dst.ptr_unknown.insert(it->first);
                }
            }
            for (auto it = src.ptr_targets.lower_bound({nullptr, {}});
                 it != src.ptr_targets.end() && it->first.first == nullptr; ++it) {
                auto& target_set = dst.ptr_targets[it->first];
                target_set.insert(it->second.begin(), it->second.end());
            }
            for (auto it = src.ptr_unknown.lower_bound({nullptr, {}});
                 it != src.ptr_unknown.end() && it->first == nullptr; ++it) {
                dst.ptr_unknown.insert(*it);
            }
            if (check_ptr_mismatch) {
                for (auto it = dst.ref_field_targets.lower_bound({nullptr, {}});
                     it != dst.ref_field_targets.end() && it->first.first == nullptr; ++it) {
                    if (it->second.empty()) continue;
                    auto oit = src.ref_field_targets.find(it->first);
                    if (oit == src.ref_field_targets.end() || oit->second.empty())
                        dst.ref_field_unknown.insert(it->first);
                }
                for (auto it = src.ref_field_targets.lower_bound({nullptr, {}});
                     it != src.ref_field_targets.end() && it->first.first == nullptr; ++it) {
                    if (it->second.empty()) continue;
                    auto dit = dst.ref_field_targets.find(it->first);
                    if (dit == dst.ref_field_targets.end() || dit->second.empty())
                        dst.ref_field_unknown.insert(it->first);
                }
            }
            for (auto it = src.ref_field_targets.lower_bound({nullptr, {}});
                 it != src.ref_field_targets.end() && it->first.first == nullptr; ++it) {
                auto& target_set = dst.ref_field_targets[it->first];
                target_set.insert(it->second.begin(), it->second.end());
            }
            for (auto it = src.ref_field_unknown.lower_bound({nullptr, {}});
                 it != src.ref_field_unknown.end() && it->first == nullptr; ++it) {
                dst.ref_field_unknown.insert(*it);
            }
        };

        auto copy_var_field_prefix = [&](CryptoState& dst, const CryptoState& src,
                                         const FieldPath& fp, bool check_ptr_mismatch) {
            if (!fp.first) return;
            const FieldPath norm = truncate_at_union_boundary(fp);
            if (src.vars.count(fp.first) != 0) dst.vars.insert(fp.first);
            for (auto it = src.fields.lower_bound({norm.first, {}});
                 it != src.fields.end() && it->first == norm.first; ++it) {
                if (CryptoState::is_prefix(norm.second, it->second) ||
                    CryptoState::is_prefix(it->second, norm.second))
                    dst.fields.insert(*it);
            }
            if (check_ptr_mismatch) {
                for (auto it = dst.ptr_targets.lower_bound({fp.first, {}});
                     it != dst.ptr_targets.end() && it->first.first == fp.first; ++it) {
                    if (!CryptoState::is_prefix(fp.second, it->first.second) || it->second.empty())
                        continue;
                    auto oit = src.ptr_targets.find(it->first);
                    if (oit == src.ptr_targets.end() || oit->second.empty())
                        dst.ptr_unknown.insert(it->first);
                }
                for (auto it = src.ptr_targets.lower_bound({fp.first, {}});
                     it != src.ptr_targets.end() && it->first.first == fp.first; ++it) {
                    if (!CryptoState::is_prefix(fp.second, it->first.second) || it->second.empty())
                        continue;
                    auto dit = dst.ptr_targets.find(it->first);
                    if (dit == dst.ptr_targets.end() || dit->second.empty())
                        dst.ptr_unknown.insert(it->first);
                }
                for (auto it = dst.ref_field_targets.lower_bound({fp.first, {}});
                     it != dst.ref_field_targets.end() && it->first.first == fp.first; ++it) {
                    if (!CryptoState::is_prefix(fp.second, it->first.second) || it->second.empty())
                        continue;
                    auto oit = src.ref_field_targets.find(it->first);
                    if (oit == src.ref_field_targets.end() || oit->second.empty())
                        dst.ref_field_unknown.insert(it->first);
                }
                for (auto it = src.ref_field_targets.lower_bound({fp.first, {}});
                     it != src.ref_field_targets.end() && it->first.first == fp.first; ++it) {
                    if (!CryptoState::is_prefix(fp.second, it->first.second) || it->second.empty())
                        continue;
                    auto dit = dst.ref_field_targets.find(it->first);
                    if (dit == dst.ref_field_targets.end() || dit->second.empty())
                        dst.ref_field_unknown.insert(it->first);
                }
            }
            for (auto it = src.ptr_targets.lower_bound({fp.first, {}});
                 it != src.ptr_targets.end() && it->first.first == fp.first; ++it) {
                if (!CryptoState::is_prefix(fp.second, it->first.second)) continue;
                dst.ptr_targets[it->first].insert(it->second.begin(), it->second.end());
            }
            for (auto it = src.ptr_unknown.lower_bound({fp.first, {}});
                 it != src.ptr_unknown.end() && it->first == fp.first; ++it) {
                if (CryptoState::is_prefix(fp.second, it->second)) dst.ptr_unknown.insert(*it);
            }
            for (auto it = src.ref_field_targets.lower_bound({fp.first, {}});
                 it != src.ref_field_targets.end() && it->first.first == fp.first; ++it) {
                if (!CryptoState::is_prefix(fp.second, it->first.second)) continue;
                dst.ref_field_targets[it->first].insert(it->second.begin(), it->second.end());
            }
            for (auto it = src.ref_field_unknown.lower_bound({fp.first, {}});
                 it != src.ref_field_unknown.end() && it->first == fp.first; ++it) {
                if (CryptoState::is_prefix(fp.second, it->second))
                    dst.ref_field_unknown.insert(*it);
            }
            if (norm.second.empty() && src.tainted_offset_vars.count(norm.first) != 0)
                dst.tainted_offset_vars.insert(norm.first);
            for (auto it = src.tainted_offset_fields.lower_bound({norm.first, {}});
                 it != src.tainted_offset_fields.end() && it->first == norm.first; ++it) {
                if (CryptoState::is_prefix(norm.second, it->second) ||
                    CryptoState::is_prefix(it->second, norm.second))
                    dst.tainted_offset_fields.insert(*it);
            }
        };

        auto copy_var_mismatch_and_taint = [&](CryptoState& dst, const CryptoState& src,
                                               const VarDecl* var, bool check_ptr_mismatch) {
            if (!var) return;
            if (var_is_sensitive_capture(var, src, 0)) dst.vars.insert(var);
            if (check_ptr_mismatch)
                copy_var_field_prefix(dst, src, {var, {}}, /*check_ptr_mismatch=*/true);
            dst.copy_var_taint_from(src, var, var);
        };

        auto copy_binding_capture_from = [&](CryptoState& dst, const CryptoState& src,
                                             const BindingDecl* bd, bool check_ptr_mismatch) {
            if (!bd) return;
            if (const auto* holding = bd->getHoldingVar()) {
                copy_var_mismatch_and_taint(dst, src, holding, check_ptr_mismatch);
                if (const auto* canonical = canonical_local_var(holding);
                    canonical && canonical != holding) {
                    copy_var_mismatch_and_taint(dst, src, canonical, check_ptr_mismatch);
                }
            }
            const auto* decomp = dyn_cast_or_null<VarDecl>(bd->getDecomposedDecl());
            bool copied_specific = false;
            if (const Expr* binding = bd->getBinding()) {
                FieldPath bp;
                bool crossed_array = false;
                if (member_path(binding, bp, 0, &crossed_array) && bp.first) {
                    copied_specific = true;
                    copy_var_field_prefix(dst, src, bp, check_ptr_mismatch);
                    if (is_intrinsically_sensitive_decl(bp.first)) dst.vars.insert(bp.first);
                    if (decomp && decomp != bp.first) {
                        if (decomp->getType()->isReferenceType()) {
                            if (auto rit = src.ref_targets.find(decomp);
                                rit != src.ref_targets.end()) {
                                dst.ref_targets[decomp].insert(rit->second.begin(),
                                                               rit->second.end());
                            }
                            if (src.ref_unknown.count(decomp) != 0) dst.ref_unknown.insert(decomp);
                        }
                        if (src.vars.count(decomp) != 0 || is_intrinsically_sensitive_decl(decomp))
                            dst.vars.insert(decomp);
                    }
                    if (bp.first->getType()->isReferenceType()) {
                        if (auto rit = src.ref_targets.find(bp.first);
                            rit != src.ref_targets.end()) {
                            dst.ref_targets[bp.first].insert(rit->second.begin(),
                                                             rit->second.end());
                            for (const WriteTarget& t : rit->second) {
                                FieldPath tfp = t.is_field ? t.field : FieldPath{t.var, {}};
                                if (!tfp.first) continue;
                                tfp.second.insert(tfp.second.end(), bp.second.begin(),
                                                  bp.second.end());
                                copy_var_field_prefix(dst, src, tfp, check_ptr_mismatch);
                            }
                        }
                        if (src.ref_unknown.count(bp.first) != 0)
                            dst.ref_unknown.insert(bp.first);
                    }
                }
            }
            if (!copied_specific && decomp)
                copy_var_mismatch_and_taint(dst, src, decomp, check_ptr_mismatch);
        };

        auto record_binding_capture_paths = [&](const BindingDecl* bd, const CryptoState& src,
                                                std::set<FieldPath>& out_paths) {
            if (!bd) return;
            if (const auto* holding = bd->getHoldingVar()) {
                out_paths.emplace(holding, std::vector<const FieldDecl*>{});
                if (const auto* canonical = canonical_local_var(holding);
                    canonical && canonical != holding) {
                    out_paths.emplace(canonical, std::vector<const FieldDecl*>{});
                }
            }
            if (const Expr* binding = bd->getBinding()) {
                FieldPath bp;
                bool crossed_array = false;
                if (member_path(binding, bp, 0, &crossed_array) && bp.first) {
                    if (bp.first->getType()->isReferenceType()) {
                        if (auto rit = src.ref_targets.find(bp.first);
                            rit != src.ref_targets.end()) {
                            for (const WriteTarget& t : rit->second) {
                                FieldPath tfp = t.is_field ? t.field : FieldPath{t.var, {}};
                                if (!tfp.first) continue;
                                tfp.second.insert(tfp.second.end(), bp.second.begin(),
                                                  bp.second.end());
                                out_paths.insert(std::move(tfp));
                            }
                        }
                    }
                    out_paths.insert(std::move(bp));
                    return;
                }
            }
            if (const auto* decomp = dyn_cast_or_null<VarDecl>(bd->getDecomposedDecl()))
                out_paths.emplace(decomp, std::vector<const FieldDecl*>{});
        };

        if (ref_captures_only) {
            auto existing_it = lambda_captured_state.find(closure);
            CryptoState captured =
                existing_it != lambda_captured_state.end() ? existing_it->second : CryptoState{};
            for (const auto& cap : lambda->captures()) {
                if (cap.capturesThis() && cap.getCaptureKind() == LCK_This) {
                    copy_this_state(captured, state, /*check_ptr_mismatch=*/true);
                    continue;
                }
                if (!cap.capturesVariable() || cap.getCaptureKind() != LCK_ByRef) continue;
                if (const auto* bd = dyn_cast<BindingDecl>(cap.getCapturedVar())) {
                    copy_binding_capture_from(captured, state, bd, /*check_ptr_mismatch=*/true);
                    continue;
                }
                const auto* var = dyn_cast<VarDecl>(cap.getCapturedVar());
                if (!var) continue;
                if (var_is_sensitive_capture(var, state, 0)) captured.vars.insert(var);
                for (auto it = captured.ptr_targets.lower_bound({var, {}});
                     it != captured.ptr_targets.end() && it->first.first == var; ++it) {
                    if (it->second.empty()) continue;
                    auto oit = state.ptr_targets.find(it->first);
                    if (oit == state.ptr_targets.end() || oit->second.empty())
                        captured.ptr_unknown.insert(it->first);
                }
                for (auto it = state.ptr_targets.lower_bound({var, {}});
                     it != state.ptr_targets.end() && it->first.first == var; ++it) {
                    if (it->second.empty()) continue;
                    auto dit = captured.ptr_targets.find(it->first);
                    if (dit == captured.ptr_targets.end() || dit->second.empty())
                        captured.ptr_unknown.insert(it->first);
                }
                for (auto it = captured.ref_field_targets.lower_bound({var, {}});
                     it != captured.ref_field_targets.end() && it->first.first == var; ++it) {
                    if (it->second.empty()) continue;
                    auto oit = state.ref_field_targets.find(it->first);
                    if (oit == state.ref_field_targets.end() || oit->second.empty())
                        captured.ref_field_unknown.insert(it->first);
                }
                for (auto it = state.ref_field_targets.lower_bound({var, {}});
                     it != state.ref_field_targets.end() && it->first.first == var; ++it) {
                    if (it->second.empty()) continue;
                    auto dit = captured.ref_field_targets.find(it->first);
                    if (dit == captured.ref_field_targets.end() || dit->second.empty())
                        captured.ref_field_unknown.insert(it->first);
                }
                captured.copy_var_taint_from(state, var, var);
            }
            if (existing_it != lambda_captured_state.end())
                existing_it->second = std::move(captured);
            else
                lambda_captured_state.emplace(closure, std::move(captured));
        } else {
            CryptoState captured;
            auto init_it = lambda->capture_init_begin();
            for (const auto& cap : lambda->captures()) {
                const Expr* init = init_it != lambda->capture_init_end() ? *init_it++ : nullptr;
                if (cap.capturesThis()) {
                    copy_this_state(captured, state, /*check_ptr_mismatch=*/false);
                    continue;
                }
                if (!cap.capturesVariable()) continue;
                if (const auto* bd = dyn_cast<BindingDecl>(cap.getCapturedVar())) {
                    copy_binding_capture_from(captured, state, bd, /*check_ptr_mismatch=*/false);
                    continue;
                }
                const auto* var = dyn_cast<VarDecl>(cap.getCapturedVar());
                if (!var) continue;
                const Expr* init_expr = var->isInitCapture() && var->hasInit() ? var->getInit() : init;
                if (var_is_sensitive_capture(var, state, 0) ||
                    (init_expr && expr_is_sensitive(init_expr, state))) {
                    captured.vars.insert(var);
                }
                captured.copy_var_taint_from(state, var, var);
                if (var->isInitCapture() && init_expr) {
                    if (var->getType()->isReferenceType()) {
                        if (is_non_temp_lvalue_init(init_expr)) {
                            llvm::SmallVector<WriteTarget, 4> snap;
                            bool all_ok = true;
                            collect_write_targets(init_expr, state, snap, 0, &all_ok);
                            std::set<WriteTarget> targets(snap.begin(), snap.end());
                            captured.set_ref_targets(var, targets, all_ok && !targets.empty());
                        }
                    } else if (var->getType()->isPointerType()) {
                        std::set<WriteTarget> init_ptr_targets;
                        const bool init_ptr_ok =
                            collect_pointer_expr_targets(init_expr, state, init_ptr_targets);
                        captured.set_ptr_targets({var, {}}, init_ptr_targets, init_ptr_ok);
                        if (expr_has_tainted_pointer_offset(init_expr, state))
                            captured.tainted_offset_vars.insert(var);
                    } else if (var->getType()->isRecordType()) {
                        apply_record_tainted_offset_fields(init_expr, {var, {}}, state, captured,
                                                           /*strong=*/true);
                        apply_record_ptr_field_targets(init_expr, {var, {}}, state, captured,
                                                       /*strong=*/true);
                    }
                } else if (init && expr_has_tainted_pointer_offset(init, state)) {
                    captured.tainted_offset_vars.insert(var);
                }
            }
            auto [cit, cfresh] = lambda_captured_state.try_emplace(closure, captured);
            if (!cfresh) cit->second.merge_taint_from(captured);
        }

        // Save/restore outer function analysis context while analyzing the lambda body
        // and any instantiated specializations of a generic lambda.
        const FunctionDecl* saved_fn = current_fn;
        // Recursive analysis rebuilds this set for the lambda's function. Move the
        // outer set aside so its exclusions remain available when CFG traversal resumes.
        auto saved_unevaluated_builtin_nodes = std::move(unevaluated_builtin_nodes);
        const bool saved_ct = current_fn_is_ct;
        const bool saved_sz = current_fn_is_secure_zero;
        llvm::SmallPtrSet<const Stmt*, 16> saved_loops = loop_zero_assigns;
        llvm::SmallPtrSet<const Stmt*, 8> saved_range_conds = range_for_conds;
        std::set<const VarDecl*> saved_ext_dirty = std::move(enclosing_dirty_writes);
        std::set<FieldPath> saved_ext_ptr_mut = std::move(enclosing_ptr_mutations);
        std::map<FieldPath, std::set<WriteTarget>> saved_ext_ptr_targets =
            std::move(enclosing_assigned_ptr_targets);
        std::set<FieldPath> saved_ext_tainted = std::move(enclosing_tainted_writes);
        std::set<FieldPath> saved_ext_tainted_off = std::move(enclosing_tainted_offset_writes);
        enclosing_dirty_writes.clear();
        enclosing_ptr_mutations.clear();
        enclosing_assigned_ptr_targets.clear();
        enclosing_tainted_writes.clear();
        enclosing_tainted_offset_writes.clear();
        std::set<const VarDecl*> ref_caps;
        std::set<const VarDecl*> copy_caps;
        std::set<FieldPath> ref_binding_paths;
        std::set<FieldPath> copy_binding_paths;
        bool captures_this_by_ptr = false;
        for (const auto& cap : lambda->captures()) {
            if (cap.capturesThis() && cap.getCaptureKind() == LCK_This)
                captures_this_by_ptr = true;
            if (!cap.capturesVariable()) continue;
            if (const auto* bd = dyn_cast<BindingDecl>(cap.getCapturedVar())) {
                if (cap.getCaptureKind() == LCK_ByRef)
                    record_binding_capture_paths(bd, state, ref_binding_paths);
                else if (cap.getCaptureKind() == LCK_ByCopy)
                    record_binding_capture_paths(bd, state, copy_binding_paths);
            } else if (const auto* var = dyn_cast<VarDecl>(cap.getCapturedVar())) {
                if (cap.getCaptureKind() == LCK_ByRef)
                    ref_caps.insert(var);
                else if (cap.getCaptureKind() == LCK_ByCopy)
                    copy_caps.insert(var);
            }
        }
        if (const auto* tmpl = call_op->getDescribedFunctionTemplate()) {
            for (const auto* spec : tmpl->specializations()) {
                analyze_function(spec);
                if (!ref_caps.empty() && !lambda_wiped_caps.count(spec)) {
                    lambda_wiped_caps.emplace(
                        spec, compute_lambda_unconditional_wipes(spec, ref_caps));
                }
            }
        } else {
            analyze_function(call_op);
            if (!ref_caps.empty() && !lambda_wiped_caps.count(call_op)) {
                lambda_wiped_caps.emplace(
                    call_op, compute_lambda_unconditional_wipes(call_op, ref_caps));
            }
        }
        std::set<const VarDecl*> lambda_mutated = std::move(enclosing_dirty_writes);
        std::set<FieldPath> lambda_ptr_mutated = std::move(enclosing_ptr_mutations);
        std::map<FieldPath, std::set<WriteTarget>> lambda_ptr_targets =
            std::move(enclosing_assigned_ptr_targets);
        std::set<FieldPath> lambda_tainted = std::move(enclosing_tainted_writes);
        std::set<FieldPath> lambda_tainted_off = std::move(enclosing_tainted_offset_writes);
        enclosing_dirty_writes = std::move(saved_ext_dirty);
        enclosing_ptr_mutations = std::move(saved_ext_ptr_mut);
        enclosing_assigned_ptr_targets = std::move(saved_ext_ptr_targets);
        enclosing_tainted_writes = std::move(saved_ext_tainted);
        enclosing_tainted_offset_writes = std::move(saved_ext_tainted_off);
        auto should_propagate_path = [&](const FieldPath& fp) {
            for (const FieldPath& rp : ref_binding_paths) {
                if (rp.first == fp.first && CryptoState::is_prefix(rp.second, fp.second))
                    return true;
            }
            for (const FieldPath& cp : copy_binding_paths) {
                if (cp.first == fp.first && CryptoState::is_prefix(cp.second, fp.second) &&
                    ref_caps.count(cp.first) == 0)
                    return false;
            }
            return fp.first == nullptr ? captures_this_by_ptr : (copy_caps.count(fp.first) == 0);
        };
        for (const VarDecl* var : lambda_mutated) {
            if (should_propagate_path({var, {}})) lambda_dirty_caps[closure].insert(var);
        }
        for (const FieldPath& fp : lambda_ptr_mutated) {
            if (should_propagate_path(fp)) lambda_mutated_ptr_caps[closure].insert(fp);
        }
        for (const auto& [fp, targets] : lambda_ptr_targets) {
            if (should_propagate_path(fp) && !targets.empty()) {
                auto& dst = lambda_assigned_ptr_targets[closure][fp];
                dst.insert(targets.begin(), targets.end());
            }
        }
        for (const FieldPath& fp : lambda_tainted) {
            if (should_propagate_path(fp)) lambda_tainted_caps[closure].insert(fp);
        }
        for (const FieldPath& fp : lambda_tainted_off) {
            if (should_propagate_path(fp)) lambda_tainted_offset_caps[closure].insert(fp);
        }
        current_fn = saved_fn;
        unevaluated_builtin_nodes = std::move(saved_unevaluated_builtin_nodes);
        current_fn_is_ct = saved_ct;
        current_fn_is_secure_zero = saved_sz;
        loop_zero_assigns = std::move(saved_loops);
        range_for_conds = std::move(saved_range_conds);
    }

    const VarDecl* unwrap_returned_record_var(const Expr* ret) const {
        if (!current_fn) return nullptr;
        const QualType raw_ret = current_fn->getReturnType();
        if (raw_ret.isNull() || raw_ret->isReferenceType()) return nullptr;
        const QualType fn_ret = raw_ret.getCanonicalType().getUnqualifiedType();
        if (!fn_ret->isRecordType()) return nullptr;
        while (ret) {
            ret = unwrap_value_wrappers(ret);
            if (const auto* ctor = dyn_cast_or_null<CXXConstructExpr>(ret)) {
                const auto* cd = ctor->getConstructor();
                if (!cd || ctor->getNumArgs() < 1 || !cd->isCopyOrMoveConstructor())
                    return nullptr;
                const QualType dst_ty =
                    ctor->getType().getNonReferenceType().getCanonicalType().getUnqualifiedType();
                const QualType arg_ty = ctor->getArg(0)
                                            ->getType()
                                            .getNonReferenceType()
                                            .getCanonicalType()
                                            .getUnqualifiedType();
                if (dst_ty != fn_ret || arg_ty != fn_ret) return nullptr;
                ret = ctor->getArg(0);
                continue;
            }
            if (const auto* ref = dyn_cast_or_null<DeclRefExpr>(ret)) {
                const auto* var = dyn_cast<VarDecl>(ref->getDecl());
                if (!var || var->getType()->isReferenceType()) return nullptr;
                const QualType var_ty = var->getType().getCanonicalType().getUnqualifiedType();
                if (var_ty == fn_ret) return var;
            }
            return nullptr;
        }
        return nullptr;
    }

    void process_lambdas_in_stmt(const Stmt* stmt, const CryptoState& state, unsigned depth = 0) {
        if (!stmt || depth > 24) return;
        if (const auto* lambda = dyn_cast<LambdaExpr>(stmt)) {
            process_lambda(lambda, state);
            return;
        }
        if (isa<UnaryExprOrTypeTraitExpr, CXXNoexceptExpr, RequiresExpr>(stmt)) return;
        if (const auto* typeid_expr = dyn_cast<CXXTypeidExpr>(stmt);
            typeid_expr && !typeid_expr->isTypeOperand() &&
            !typeid_expr->isPotentiallyEvaluated())
            return;
        for (const Stmt* child : stmt->children()) {
            if (child) process_lambdas_in_stmt(child, state, depth + 1);
        }
    }

    void transfer_stmt(const Stmt* stmt, CryptoState& state, bool diagnose) {
        if (!stmt || is_unevaluated_builtin_node(stmt)) return;
        if (diagnose) check_stmt_rules(stmt, state);

        if (const auto* ret = dyn_cast<ReturnStmt>(stmt)) {
            if (!diagnose) process_lambdas_in_stmt(ret, state);
            if (const Expr* rv = ret->getRetValue()) {
                if (const auto* method = dyn_cast_or_null<CXXMethodDecl>(current_fn);
                    method && method->getParent() && method->getParent()->isLambda()) {
                    const CXXRecordDecl* closure = method->getParent();
                    if (expr_is_sensitive(rv, state)) lambda_returns_sensitive.insert(closure);
                    if (expr_has_tainted_pointer_offset(rv, state))
                        lambda_returns_tainted_offset.insert(closure);
                    auto is_lambda_local = [&](const WriteTarget& wt) {
                        const VarDecl* tv = wt.is_field ? wt.field.first : wt.var;
                        return tv && tv->hasLocalStorage() && tv->getDeclContext() == current_fn;
                    };
                    const QualType raw_ret = method->getReturnType();
                    if (raw_ret->isPointerType() && !raw_ret->isFunctionPointerType()) {
                        std::set<WriteTarget> pt;
                        collect_pointer_expr_targets(rv, state, pt);
                        auto& dst = lambda_return_targets[closure];
                        const bool is_const_ptee = raw_ret->getPointeeType().isConstQualified();
                        for (const WriteTarget& wt : pt) {
                            if (is_lambda_local(wt)) continue;
                            dst.ptr_targets.insert(wt);
                            if (!is_const_ptee) dst.mut_ptr_targets.insert(wt);
                        }
                    } else if (raw_ret->isReferenceType()) {
                        llvm::SmallVector<WriteTarget, 4> wt_vec;
                        collect_write_targets(rv, state, wt_vec);
                        auto& dst = lambda_return_targets[closure];
                        const bool is_const_ref = raw_ret.getNonReferenceType().isConstQualified();
                        for (const WriteTarget& wt : wt_vec) {
                            if (is_lambda_local(wt)) continue;
                            dst.ref_targets.insert(wt);
                            if (!is_const_ref) dst.mut_ref_targets.insert(wt);
                        }
                    } else if (const Expr* rvu = unwrap_value_wrappers(rv);
                               rvu && !isa<CallExpr>(rvu)) {
                        llvm::SmallVector<WriteTarget, 4> wt_vec;
                        collect_write_targets(rvu, state, wt_vec);
                        auto& dst = lambda_return_targets[closure];
                        for (const WriteTarget& wt : wt_vec) {
                            if (is_lambda_local(wt)) continue;
                            dst.read_targets.insert(wt);
                        }
                    }
                }
            }
            if (const VarDecl* returned = unwrap_returned_record_var(ret->getRetValue()))
                state.dirty_locals.erase(returned);
            if (ret->getRetValue()) {
                apply_nested_assignments(ret->getRetValue(), state);
                weaken_nested_ptr_inc_dec(ret->getRetValue(), state);
            }
            return;
        }

        if (const auto* decl_stmt = dyn_cast<DeclStmt>(stmt)) {
            for (const Decl* d : decl_stmt->decls()) {
                const auto* var = dyn_cast<VarDecl>(d);
                if (!var) continue;
                const Expr* init = var->getInit();
                if (init) {
                    if (!diagnose) process_lambdas_in_stmt(init, state);
                    if (var->getType()->isReferenceType()) {
                        const auto* base = canonical_local_var(var);
                        if (base && base != var && !state.ref_targets.count(base) &&
                            !state.ref_unknown.count(base)) {
                            state.erase_ref_targets(var);
                            if (is_intrinsically_sensitive_decl(var)) state.vars.insert(base);
                        } else if (local_ref_target_expr(var)) {
                            state.erase_ref_targets(var);
                        } else if (is_non_temp_lvalue_init(init)) {
                            llvm::SmallVector<WriteTarget, 4> snap;
                            bool all_ok = true;
                            collect_write_targets(init, state, snap, 0, &all_ok);
                            std::set<WriteTarget> targets(snap.begin(), snap.end());
                            state.set_ref_targets(var, targets, all_ok && !targets.empty());
                            if (is_intrinsically_sensitive_decl(var)) {
                                taint_write_targets(snap, state);
                                state.vars.insert(var);
                            } else if (all_ok && !targets.empty()) {
                                state.vars.erase(var);
                                state.erase_all_fields_for(var);
                            } else if (expr_is_sensitive(init, state)) {
                                state.vars.insert(var);
                            } else {
                                state.vars.erase(var);
                                state.erase_all_fields_for(var);
                            }
                        } else if (is_intrinsically_sensitive_decl(var) ||
                                   expr_is_sensitive(init, state)) {
                            state.erase_ref_targets(var);
                            state.vars.insert(var);
                        } else {
                            state.erase_ref_targets(var);
                            state.vars.erase(var);
                            state.erase_all_fields_for(var);
                        }
                    } else if (is_intrinsically_sensitive_decl(var) ||
                               expr_is_sensitive(init, state)) {
                        state.vars.insert(var);
                        state.erase_all_fields_for(var);
                    } else {
                        state.vars.erase(var);
                        state.erase_all_fields_for(var);
                    }

                    if (!var->getType()->isReferenceType() && var->getType()->isPointerType()) {
                        std::set<WriteTarget> init_ptr_targets;
                        const bool init_ptr_ok =
                            collect_pointer_expr_targets(init, state, init_ptr_targets);
                        state.set_ptr_targets({var, {}}, init_ptr_targets, init_ptr_ok);
                        if (expr_has_tainted_pointer_offset(init, state))
                            state.tainted_offset_vars.insert(var);
                        else
                            state.tainted_offset_vars.erase(var);
                    } else if (!var->getType()->isReferenceType()) {
                        state.tainted_offset_vars.erase(var);
                        if (var->getType()->isRecordType()) {
                            const CryptoState src_state = state;
                            apply_record_tainted_offset_fields(init, {var, {}}, src_state, state,
                                                               /*strong=*/true);
                            apply_record_ptr_field_targets(init, {var, {}}, src_state, state,
                                                           /*strong=*/true);
                        } else if (var->getType()->isArrayType() &&
                                   context.getBaseElementType(var->getType())->isPointerType()) {
                            state.erase_all_ptr_targets_for(var);
                            state.erase_all_tainted_offset_fields_for(var);
                            const Expr* unwrapped = unwrap_value_wrappers(init);
                            if (unwrapped && (isa<InitListExpr>(unwrapped) ||
                                              isa<CXXParenListInitExpr>(unwrapped))) {
                                std::set<WriteTarget> merged;
                                bool all_ok = true;
                                bool any_tainted_offset = false;
                                unsigned leaf_count = 0;
                                collect_ptr_array_init(unwrapped, state, merged, all_ok,
                                                       any_tainted_offset, leaf_count);
                                if (leaf_count == 0) all_ok = false;
                                bool multi = leaf_count > 1;
                                if (const auto* cat =
                                        context.getAsConstantArrayType(var->getType());
                                    cat && cat->getSize().getLimitedValue() > 1) {
                                    multi = true;
                                }
                                if (multi || !all_ok) {
                                    std::set<WriteTarget> weakened;
                                    for (WriteTarget wt : merged) {
                                        wt.is_weak = true;
                                        wt.via_indirection = true;
                                        weakened.insert(std::move(wt));
                                    }
                                    merged = std::move(weakened);
                                }
                                state.set_ptr_targets({var, {}}, merged, all_ok && !multi);
                                if (any_tainted_offset) state.tainted_offset_vars.insert(var);
                            }
                        } else if (var->getType()->isArrayType() &&
                                   context.getBaseElementType(var->getType())->isRecordType()) {
                            const CryptoState src_state = state;
                            apply_record_tainted_offset_fields(init, {var, {}}, src_state, state,
                                                               /*strong=*/true);
                            apply_record_ptr_field_targets(init, {var, {}}, src_state, state,
                                                           /*strong=*/true);
                        } else {
                            state.erase_all_ptr_targets_for(var);
                            state.erase_all_tainted_offset_fields_for(var);
                        }
                    }

                    if (const auto* decomp = dyn_cast<DecompositionDecl>(var)) {
                        for (const auto* bd : decomp->bindings()) {
                            if (!bd) continue;
                            const auto* holding = bd->getHoldingVar();
                            if (!holding || !holding->getInit()) continue;
                            const Expr* h_init = holding->getInit();
                            if (is_intrinsically_sensitive_decl(holding) ||
                                expr_is_sensitive(h_init, state))
                                state.vars.insert(holding);
                            else
                                state.vars.erase(holding);
                            if (holding->getType()->isPointerType() &&
                                expr_has_tainted_pointer_offset(h_init, state))
                                state.tainted_offset_vars.insert(holding);
                            else
                                state.tainted_offset_vars.erase(holding);
                        }
                    }

                    if (is_rule_d_tracked_local(var) && !is_zero_or_empty_init(init))
                        state.dirty_locals.insert(var);
                    const QualType base_var_ty =
                        context.getBaseElementType(var->getType().getNonReferenceType());
                    if (const auto* rec = base_var_ty->getAsCXXRecordDecl()) {
                        if (rec->getDefinition()) {
                            std::set<WriteTarget> captured;
                            collect_dtor_captured_targets(init, state, captured);
                            if (!captured.empty()) {
                                auto& dst = state.dtor_captured_targets[var];
                                dst.insert(captured.begin(), captured.end());
                            }
                        }
                    }
                    propagate_nested_construct_effects(init, state);
                    apply_nested_assignments(init, state);
                    weaken_nested_ptr_inc_dec(init, state);
                } else {
                    if (is_intrinsically_sensitive_decl(var)) state.vars.insert(var);
                }
            }
            return;
        }

        if (const auto* lambda = dyn_cast<LambdaExpr>(stmt)) {
            process_lambda(lambda, state);
            return;
        }

        if (const auto* op = dyn_cast<BinaryOperator>(stmt)) {
            if (op->isAssignmentOp()) {
                apply_nested_assignments(op->getLHS(), state);
                apply_nested_assignments(op->getRHS(), state);
                apply_assignment(op->getLHS(), op->getRHS(), op->getOpcode() == BO_Assign, state);
                weaken_nested_ptr_inc_dec(op->getLHS(), state);
                weaken_nested_ptr_inc_dec(op->getRHS(), state);
                return;
            }
        }

        if (const auto* uop = dyn_cast<UnaryOperator>(stmt);
            uop && uop->isIncrementDecrementOp()) {
            apply_nested_assignments(uop->getSubExpr(), state);
            weaken_nested_ptr_inc_dec(uop, state);
            llvm::SmallVector<WriteTarget, 4> targets;
            collect_write_targets(uop->getSubExpr(), state, targets);
            dirty_write_targets(targets, state);
            return;
        }

        if (const auto* op_call = dyn_cast<CXXOperatorCallExpr>(stmt)) {
            if (op_call->getOperator() == OO_Equal && op_call->getNumArgs() == 2) {
                const auto* method = dyn_cast_or_null<CXXMethodDecl>(op_call->getDirectCallee());
                const bool is_trivial_copy_or_move =
                    method && (method->isCopyAssignmentOperator() ||
                               method->isMoveAssignmentOperator()) &&
                    method->isTrivial();
                if (is_trivial_copy_or_move) {
                    apply_nested_assignments(op_call->getArg(0), state);
                    apply_nested_assignments(op_call->getArg(1), state);
                    apply_assignment(op_call->getArg(0), op_call->getArg(1), true, state);
                    weaken_nested_ptr_inc_dec(op_call, state);
                    return;
                }
                if (!diagnose) process_lambdas_in_stmt(op_call, state);
                propagate_nested_construct_effects(op_call, state);
                apply_nested_assignments(op_call->getArg(0), state);
                apply_nested_assignments(op_call->getArg(1), state);
                apply_assignment(op_call->getArg(0), op_call->getArg(1), true, state);
                propagate_call_effects(op_call, op_call->getDirectCallee(), state,
                                       /*allow_lambda_refresh=*/!diagnose);
                weaken_nested_ptr_inc_dec(op_call, state);
                return;
            }
        }

        if (const auto* call = dyn_cast<CallExpr>(stmt)) {
            if (!diagnose) process_lambdas_in_stmt(call, state);
            propagate_nested_construct_effects(call, state);
            apply_nested_assignments(call, state);
            propagate_call_effects(call, call->getDirectCallee(), state,
                                   /*allow_lambda_refresh=*/!diagnose);
            weaken_nested_ptr_inc_dec(call, state);
            return;
        }
        if (const auto* ae = dyn_cast<AtomicExpr>(stmt)) {
            apply_nested_assignments(ae, state);
            apply_atomic_expr(ae, state);
            weaken_nested_ptr_inc_dec(ae, state);
            return;
        }
        if (const auto* ne = dyn_cast<CXXNewExpr>(stmt)) {
            if (!diagnose) process_lambdas_in_stmt(ne, state);
            propagate_nested_construct_effects(ne, state);
            for (unsigned i = 0; i < ne->getNumPlacementArgs(); ++i)
                apply_nested_assignments(ne->getPlacementArg(i), state);
            if (const Expr* init = ne->getInitializer()) apply_nested_assignments(init, state);
            apply_placement_new(ne, state);
            weaken_nested_ptr_inc_dec(ne, state);
            return;
        }
        if (const auto* asm_stmt = dyn_cast<AsmStmt>(stmt)) {
            if (!diagnose) process_lambdas_in_stmt(asm_stmt, state);
            propagate_nested_construct_effects(asm_stmt, state);
            apply_nested_assignments(asm_stmt, state);
            bool inputs_sensitive = false;
            bool inputs_offset_tainted = false;
            const bool has_memory_clobber = asm_has_memory_clobber(asm_stmt);
            for (unsigned i = 0; i < asm_stmt->getNumInputs(); ++i) {
                const Expr* input = asm_stmt->getInputExpr(i);
                inputs_sensitive |= expr_is_sensitive(input, state);
                inputs_offset_tainted |= expr_has_tainted_pointer_offset(input, state);
            }
            llvm::SmallVector<WriteTarget, 4> outputs;
            llvm::SmallVector<WriteTarget, 4> pointer_outputs;
            for (unsigned i = 0; i < asm_stmt->getNumOutputs(); ++i) {
                const Expr* output = asm_stmt->getOutputExpr(i);
                // Read/write constraints consume the old output value too.
                if (asm_stmt->getOutputConstraint(i).find('+') != std::string::npos) {
                    inputs_sensitive |= expr_is_sensitive(output, state);
                    inputs_offset_tainted |= expr_has_tainted_pointer_offset(output, state);
                }
                llvm::SmallVector<WriteTarget, 4> targets;
                collect_write_targets(output, state, targets);
                outputs.append(targets.begin(), targets.end());
                if (output && output->getType()->isPointerType())
                    pointer_outputs.append(targets.begin(), targets.end());
            }
            std::set<WriteTarget> transferred;
            bool transfer_unknown = false;
            bool has_pointer_source = false;
            for (unsigned i = 0; i < asm_stmt->getNumInputs(); ++i) {
                const Expr* input = asm_stmt->getInputExpr(i);
                if (!input || !input->getType()->isPointerType()) continue;
                has_pointer_source = true;
                if (!collect_pointer_expr_targets(input, state, transferred))
                    transfer_unknown = true;
            }
            // Read/write outputs also contribute their pre-asm pointees. Gather
            // every source before updating any destination so output/input
            // aliases cannot make the transfer depend on operand order.
            for (unsigned i = 0; i < asm_stmt->getNumOutputs(); ++i) {
                const Expr* output = asm_stmt->getOutputExpr(i);
                if (!output || !output->getType()->isPointerType() ||
                    asm_stmt->getOutputConstraint(i).find('+') == std::string::npos)
                    continue;
                has_pointer_source = true;
                if (!collect_pointer_expr_targets(output, state, transferred))
                    transfer_unknown = true;
            }
            if (has_pointer_source) {
                for (const WriteTarget& destination : pointer_outputs) {
                    const FieldPath key = destination.is_field
                                              ? destination.field
                                              : FieldPath{destination.var, {}};
                    if (!key.first && key.second.empty()) continue;
                    for (WriteTarget target : transferred) {
                        target.is_weak = true;
                        target.via_indirection = true;
                        state.ptr_targets[key].insert(std::move(target));
                    }
                    if (transfer_unknown || destination.is_weak || destination.via_indirection)
                        state.ptr_unknown.insert(key);
                }
            }
            if (has_memory_clobber) {
                for (unsigned i = 0; i < asm_stmt->getNumInputs(); ++i) {
                    const Expr* input = asm_stmt->getInputExpr(i);
                    if (!input || !input->getType()->isPointerType()) continue;
                    std::set<WriteTarget> targets;
                    collect_pointer_expr_targets(input, state, targets);
                    outputs.append(targets.begin(), targets.end());
                }
            }
            dirty_write_targets(outputs, state);
            if (inputs_sensitive) taint_write_targets(outputs, state);
            if (inputs_offset_tainted) {
                for (const WriteTarget& target : pointer_outputs)
                    add_tainted_offset_path(target.is_field ? target.field
                                                            : FieldPath{target.var, {}},
                                            state);
            }
            weaken_ptr_targets_for_write_targets(outputs, state);
            weaken_nested_ptr_inc_dec(asm_stmt, state);
            return;
        }
        propagate_nested_construct_effects(stmt, state);
        apply_nested_assignments(stmt, state);
        weaken_nested_ptr_inc_dec(stmt, state);
        if (!diagnose) process_lambdas_in_stmt(stmt, state);
    }

    void apply_placement_new(const CXXNewExpr* ne, CryptoState& state) {
        if (!ne || !is_reserved_global_placement_new(ne) || ne->getNumPlacementArgs() == 0)
            return;
        const Expr* placement_ptr = ne->getPlacementArg(0);
        if (!placement_ptr || !placement_ptr->getType()->isPointerType()) return;

        std::set<WriteTarget> target_set;
        collect_pointer_expr_targets(placement_ptr, state, target_set);
        if (target_set.empty()) return;
        llvm::SmallVector<WriteTarget, 4> targets(target_set.begin(), target_set.end());

        // Placement new always writes storage and is never a DSE-safe erasure.
        dirty_write_targets(targets, state);
        const Expr* init = ne->getInitializer();
        if (!init) {
            weaken_ptr_targets_for_write_targets(targets, state);
            return;
        }

        const bool init_sensitive = expr_is_sensitive(init, state);
        if (init_sensitive) taint_write_targets(targets, state);

        const QualType alloc_ty = ne->getAllocatedType().getNonReferenceType();
        const bool is_scalar_alloc = !ne->isArray();
        const bool alloc_is_ptr =
            is_scalar_alloc && (alloc_ty->isPointerType() || alloc_ty->isMemberPointerType());
        const bool alloc_is_rec = is_scalar_alloc && alloc_ty->isRecordType();
        const CXXRecordDecl* alloc_rec = alloc_is_rec ? alloc_ty->getAsCXXRecordDecl() : nullptr;
        const CXXRecordDecl* alloc_rec_canon = alloc_rec ? alloc_rec->getCanonicalDecl() : nullptr;
        const bool init_offset =
            alloc_is_ptr ? expr_has_tainted_pointer_offset(init, state)
                         : (alloc_is_rec ? expr_has_tainted_offset_subtree(init, state) : false);
        std::set<WriteTarget> rhs_ptrs;
        const bool ptr_ok =
            alloc_is_ptr ? collect_pointer_expr_targets(init, state, rhs_ptrs) : false;
        const CryptoState src_state = alloc_is_rec ? state : CryptoState{};

        for (const WriteTarget& dt : targets) {
            const FieldPath fp = dt.is_field ? dt.field : FieldPath{dt.var, {}};
            if (!fp.first && fp.second.empty()) continue;
            const QualType target_ty =
                dt.is_field ? (dt.field.second.empty()
                                   ? (dt.field.first ? dt.field.first->getType() : QualType())
                                   : dt.field.second.back()->getType())
                            : (dt.var ? dt.var->getType() : QualType());
            const QualType non_ref =
                target_ty.isNull() ? QualType() : target_ty.getNonReferenceType();
            const bool strong = targets.size() == 1 && !dt.is_weak && !dt.via_indirection;
            const bool is_ptr_match =
                alloc_is_ptr && !non_ref.isNull() &&
                (non_ref->isPointerType() || non_ref->isMemberPointerType());
            const CXXRecordDecl* target_rec =
                (!non_ref.isNull() && non_ref->isRecordType()) ? non_ref->getAsCXXRecordDecl()
                                                               : nullptr;
            const bool is_rec_match =
                alloc_rec_canon && target_rec && target_rec->getCanonicalDecl() == alloc_rec_canon;

            if (is_ptr_match) {
                if (strong) {
                    state.set_ptr_targets(fp, rhs_ptrs, ptr_ok);
                    record_enclosing_ptr_targets(fp, rhs_ptrs);
                    if (init_offset) {
                        add_tainted_offset_path(fp, state);
                    } else if (dt.is_field) {
                        if (!field_path_enters_union(dt.field))
                            state.erase_tainted_offset_fields_subtree(dt.field);
                    } else if (dt.var) {
                        state.tainted_offset_vars.erase(dt.var);
                    }
                } else {
                    weaken_ptr_targets_subtree(fp, state);
                    if (!rhs_ptrs.empty()) {
                        std::set<WriteTarget> weakened_rhs;
                        for (WriteTarget wt : rhs_ptrs) {
                            wt.is_weak = true;
                            wt.via_indirection = true;
                            weakened_rhs.insert(std::move(wt));
                        }
                        auto& dst = state.ptr_targets[fp];
                        dst.insert(weakened_rhs.begin(), weakened_rhs.end());
                        record_enclosing_ptr_targets(fp, rhs_ptrs);
                    }
                    state.ptr_unknown.insert(fp);
                    if (init_offset) add_tainted_offset_path(fp, state);
                }
                continue;
            }
            if (is_rec_match) {
                apply_record_tainted_offset_fields(init, fp, src_state, state, strong);
                apply_record_ptr_field_targets(init, fp, src_state, state, strong);
                for (auto it = state.ptr_targets.lower_bound({fp.first, {}});
                     it != state.ptr_targets.end() && it->first.first == fp.first; ++it) {
                    if (CryptoState::is_prefix(fp.second, it->first.second))
                        record_enclosing_ptr_targets(it->first, it->second);
                }
                continue;
            }

            // Type-punned or mismatched placement new: weaken alias precision and
            // conservatively propagate sensitivity/offset taint to compatible fields.
            weaken_ptr_targets_subtree(fp, state);
            if (!non_ref.isNull() && (init_sensitive || init_offset)) {
                const QualType elem_ty =
                    non_ref->isArrayType() ? context.getBaseElementType(non_ref) : non_ref;
                if (elem_ty->isPointerType() || elem_ty->isMemberPointerType()) {
                    add_tainted_offset_path(fp, state);
                } else if (elem_ty->isRecordType()) {
                    add_record_ptr_field_offsets(fp, elem_ty, state);
                }
            }
        }
    }

    bool is_reserved_global_placement_new(const CXXNewExpr* ne) const {
        const FunctionDecl* op = ne ? ne->getOperatorNew() : nullptr;
        return op && op->isReservedGlobalPlacementOperator();
    }

    void apply_atomic_expr(const AtomicExpr* ae, CryptoState& state) {
        if (!ae) return;
        const StringRef op = ae->getOpAsString();
        const bool is_out_load = op == "__atomic_load" || op == "__scoped_atomic_load";
        const bool is_val_load = op.ends_with("_load_n") || op == "__c11_atomic_load" ||
                                 op == "__opencl_atomic_load" || op == "__hip_atomic_load";
        const bool is_out_exchange = op == "__atomic_exchange" || op == "__scoped_atomic_exchange";
        const bool is_ptr_store = op == "__atomic_store" || op == "__scoped_atomic_store";
        const bool is_ptr_cmpxchg =
            op == "__atomic_compare_exchange" || op == "__scoped_atomic_compare_exchange";
        const bool is_cmpxchg = ae->isCmpXChg();
        const bool is_ptr_val_op = is_ptr_store || is_out_exchange || is_ptr_cmpxchg;
        const bool is_clear = op == "__atomic_clear";
        const bool is_tas = op == "__atomic_test_and_set";

        std::set<WriteTarget> ptr_target_set;
        collect_pointer_expr_targets(ae->getPtr(), state, ptr_target_set);
        llvm::SmallVector<WriteTarget, 4> ptr_targets(ptr_target_set.begin(), ptr_target_set.end());

        bool ptr_has_tainted_target = false;
        bool ptr_has_offset_taint = false;
        for (const WriteTarget& t : ptr_targets) {
            if (target_is_tainted(t, state)) ptr_has_tainted_target = true;
            if (target_has_tainted_offset(t, state)) ptr_has_offset_taint = true;
        }

        auto propagate_offset_to_targets = [&](llvm::ArrayRef<WriteTarget> targets) {
            for (const WriteTarget& dt : targets) {
                const QualType target_ty =
                    dt.is_field ? (dt.field.second.empty()
                                       ? (dt.field.first ? dt.field.first->getType() : QualType())
                                       : dt.field.second.back()->getType())
                                : (dt.var ? dt.var->getType() : QualType());
                if (target_ty.isNull()) continue;
                const QualType non_ref = target_ty.getNonReferenceType();
                const FieldPath fp = dt.is_field ? dt.field : FieldPath{dt.var, {}};
                if (non_ref->isPointerType() || non_ref->isMemberPointerType()) {
                    add_tainted_offset_path(fp, state);
                } else if (non_ref->isRecordType()) {
                    add_record_ptr_field_offsets(fp, non_ref, state);
                }
            }
        };

        auto merge_weak_ptr_targets = [&](llvm::ArrayRef<WriteTarget> dsts,
                                          const std::set<WriteTarget>& rhs_ptrs) {
            if (rhs_ptrs.empty()) return;
            std::set<WriteTarget> weakened;
            for (WriteTarget wt : rhs_ptrs) {
                wt.is_weak = true;
                wt.via_indirection = true;
                weakened.insert(std::move(wt));
            }
            for (const WriteTarget& dt : dsts) {
                const FieldPath key = dt.is_field ? dt.field : FieldPath{dt.var, {}};
                if (!key.first && key.second.empty()) continue;
                auto& dst = state.ptr_targets[key];
                dst.insert(weakened.begin(), weakened.end());
                state.ptr_unknown.insert(key);
                record_enclosing_ptr_targets(key, rhs_ptrs);
            }
        };

        // 1. Out-pointer writes: `__atomic_load`, `__atomic_exchange`, `*_compare_exchange*`.
        if ((is_out_load || is_out_exchange || is_cmpxchg) && ae->hasVal1Operand()) {
            const Expr* out_expr = is_out_exchange ? ae->getVal2() : ae->getVal1();
            std::set<WriteTarget> out_set;
            collect_pointer_expr_targets(out_expr, state, out_set);
            llvm::SmallVector<WriteTarget, 4> out_targets(out_set.begin(), out_set.end());
            dirty_write_targets(out_targets, state);
            weaken_ptr_targets_for_write_targets(out_targets, state);
            if (ptr_has_tainted_target) taint_write_targets(out_targets, state);
            if (ptr_has_offset_taint) propagate_offset_to_targets(out_targets);
            for (const WriteTarget& st : ptr_targets) {
                const FieldPath src_fp = st.is_field ? st.field : FieldPath{st.var, {}};
                if (auto pit = state.ptr_targets.find(src_fp);
                    pit != state.ptr_targets.end() && !pit->second.empty()) {
                    merge_weak_ptr_targets(out_targets, pit->second);
                }
            }
        }

        // 2. Destination writes through `ae->getPtr()` (never treated as a DSE-safe wipe).
        if (!is_val_load && !is_out_load) {
            const Expr* val_expr = nullptr;
            if (is_cmpxchg)
                val_expr = ae->getVal2();
            else if (!is_clear && !is_tas && ae->hasVal1Operand())
                val_expr = ae->getVal1();

            bool src_sensitive = false;
            bool src_has_offset_taint = false;
            std::set<WriteTarget> val_ptr_targets;
            if (val_expr) {
                if (is_ptr_val_op) {
                    std::set<WriteTarget> src_set;
                    collect_pointer_expr_targets(val_expr, state, src_set);
                    for (const WriteTarget& st : src_set) {
                        if (target_is_tainted(st, state)) src_sensitive = true;
                        if (target_has_tainted_offset(st, state)) src_has_offset_taint = true;
                        const FieldPath src_fp = st.is_field ? st.field : FieldPath{st.var, {}};
                        if (auto pit = state.ptr_targets.find(src_fp);
                            pit != state.ptr_targets.end() && !pit->second.empty()) {
                            val_ptr_targets.insert(pit->second.begin(), pit->second.end());
                        }
                    }
                    if (src_set.empty() && expr_is_sensitive(val_expr, state)) src_sensitive = true;
                } else {
                    src_sensitive = expr_is_sensitive(val_expr, state);
                    src_has_offset_taint = expr_has_tainted_pointer_offset(val_expr, state);
                    if (val_expr->getType()->isPointerType())
                        collect_pointer_expr_targets(val_expr, state, val_ptr_targets);
                }
            }

            dirty_write_targets(ptr_targets, state);
            weaken_ptr_targets_for_write_targets(ptr_targets, state);
            if (!val_ptr_targets.empty()) merge_weak_ptr_targets(ptr_targets, val_ptr_targets);
            if (src_sensitive) taint_write_targets(ptr_targets, state);
            if (src_has_offset_taint || src_sensitive) propagate_offset_to_targets(ptr_targets);
        }
    }

    void apply_nested_assignments(const Stmt* stmt, CryptoState& state, unsigned depth = 0,
                                  bool evaluate_control_flow = false) {
        if (!stmt || depth > 24 || is_unevaluated_builtin_node(stmt)) return;
        if (const auto* def_arg = dyn_cast<CXXDefaultArgExpr>(stmt)) {
            apply_nested_assignments(def_arg->getExpr(), state, depth + 1, true);
            return;
        }
        if (const auto* def_init = dyn_cast<CXXDefaultInitExpr>(stmt)) {
            apply_nested_assignments(def_init->getExpr(), state, depth + 1, true);
            return;
        }
        if (isa<LambdaExpr, UnaryExprOrTypeTraitExpr, CXXNoexceptExpr, RequiresExpr>(stmt))
            return;
        if (const auto* typeid_expr = dyn_cast<CXXTypeidExpr>(stmt);
            typeid_expr && !typeid_expr->isTypeOperand() &&
            !typeid_expr->isPotentiallyEvaluated())
            return;
        if (const auto* choose = dyn_cast<ChooseExpr>(stmt)) {
            if (!choose->isConditionDependent())
                apply_nested_assignments(choose->getChosenSubExpr(), state, depth + 1,
                                         evaluate_control_flow);
            return;
        }
        if (const auto* generic = dyn_cast<GenericSelectionExpr>(stmt)) {
            if (!generic->isResultDependent())
                apply_nested_assignments(generic->getResultExpr(), state, depth + 1,
                                         evaluate_control_flow);
            return;
        }
        if (const auto* unary = dyn_cast<UnaryOperator>(stmt);
            unary && unary->isIncrementDecrementOp()) {
            apply_nested_assignments(unary->getSubExpr(), state, depth + 1,
                                     evaluate_control_flow);
            if (evaluate_control_flow) {
                // Keep evaluated default arguments consistent with transfer_stmt's
                // ordinary unary increment/decrement handling.
                weaken_nested_ptr_inc_dec(unary, state);
                llvm::SmallVector<WriteTarget, 4> targets;
                collect_write_targets(unary->getSubExpr(), state, targets);
                dirty_write_targets(targets, state);
            }
            return;
        }
        if (const auto* cond = dyn_cast<ConditionalOperator>(stmt)) {
            apply_nested_assignments(cond->getCond(), state, depth + 1, evaluate_control_flow);
            if (!evaluate_control_flow) return;
            bool value = false;
            const bool constant = constant_boolean_condition(cond->getCond(), value);
            if (constant) {
                apply_nested_assignments(value ? cond->getTrueExpr() : cond->getFalseExpr(),
                                         state, depth + 1, true);
            } else {
                CryptoState yes = state;
                CryptoState no = state;
                apply_nested_assignments(cond->getTrueExpr(), yes, depth + 1, true);
                apply_nested_assignments(cond->getFalseExpr(), no, depth + 1, true);
                state = yes;
                state.merge_all_from(no);
            }
            return;
        }
        if (const auto* bcond = dyn_cast<BinaryConditionalOperator>(stmt)) {
            apply_nested_assignments(evaluate_control_flow ? bcond->getCommon()
                                                            : bcond->getCond(),
                                     state, depth + 1, evaluate_control_flow);
            if (!evaluate_control_flow) return;
            bool value = false;
            const bool constant = constant_boolean_condition(bcond->getCond(), value);
            if (constant) {
                if (!value)
                    apply_nested_assignments(bcond->getFalseExpr(), state, depth + 1, true);
            } else {
                CryptoState no = state;
                apply_nested_assignments(bcond->getFalseExpr(), no, depth + 1, true);
                state.merge_all_from(no);
            }
            return;
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(stmt);
            bin && (bin->getOpcode() == BO_LAnd || bin->getOpcode() == BO_LOr)) {
            apply_nested_assignments(bin->getLHS(), state, depth + 1, evaluate_control_flow);
            if (!evaluate_control_flow) return;
            bool value = false;
            const bool constant = constant_boolean_condition(bin->getLHS(), value);
            const bool rhs_runs = !constant ||
                (bin->getOpcode() == BO_LAnd ? value : !value);
            if (!rhs_runs) return;
            if (constant) {
                apply_nested_assignments(bin->getRHS(), state, depth + 1, true);
            } else {
                const CryptoState skipped = state;
                CryptoState executed = state;
                apply_nested_assignments(bin->getRHS(), executed, depth + 1, true);
                state = executed;
                state.merge_all_from(skipped);
            }
            return;
        }
        for (const Stmt* child : stmt->children()) {
            if (child)
                apply_nested_assignments(child, state, depth + 1, evaluate_control_flow);
        }
        if (evaluate_control_flow) {
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(stmt)) {
                propagate_construct_effects(ctor, state);
                return;
            }
            if (const auto* call = dyn_cast<CallExpr>(stmt)) {
                propagate_call_effects(call, call->getDirectCallee(), state,
                                       /*allow_lambda_refresh=*/false);
                return;
            }
        }
        if (const auto* bin = dyn_cast<BinaryOperator>(stmt); bin && bin->isAssignmentOp()) {
            apply_assignment(bin->getLHS(), bin->getRHS(), bin->getOpcode() == BO_Assign, state);
        } else if (const auto* ae = dyn_cast<AtomicExpr>(stmt)) {
            apply_atomic_expr(ae, state);
        } else if (const auto* ne = dyn_cast<CXXNewExpr>(stmt);
                   is_reserved_global_placement_new(ne)) {
            apply_placement_new(ne, state);
        }
    }

    void weaken_ptr_targets(const Expr* ptr_expr, CryptoState& state) const {
        if (!ptr_expr || !ptr_expr->getType()->isPointerType()) return;
        llvm::SmallVector<WriteTarget, 4> targets;
        collect_write_targets(ptr_expr, state, targets);
        for (const WriteTarget& t : targets) {
            if (t.is_weak || t.via_indirection) continue;
            const FieldPath key = t.is_field ? t.field : FieldPath{t.var, {}};
            weaken_ptr_targets_subtree(key, state);
        }
    }

    void weaken_nested_ptr_inc_dec(const Stmt* stmt, CryptoState& state,
                                   unsigned depth = 0) const {
        if (!stmt || depth > 24 || is_unevaluated_builtin_node(stmt)) return;
        if (isa<LambdaExpr, UnaryExprOrTypeTraitExpr, CXXNoexceptExpr, RequiresExpr>(stmt))
            return;
        if (const auto* typeid_expr = dyn_cast<CXXTypeidExpr>(stmt);
            typeid_expr && !typeid_expr->isTypeOperand() &&
            !typeid_expr->isPotentiallyEvaluated())
            return;
        if (const auto* choose = dyn_cast<ChooseExpr>(stmt)) {
            if (!choose->isConditionDependent())
                weaken_nested_ptr_inc_dec(choose->getChosenSubExpr(), state, depth + 1);
            return;
        }
        if (const auto* generic = dyn_cast<GenericSelectionExpr>(stmt)) {
            if (!generic->isResultDependent())
                weaken_nested_ptr_inc_dec(generic->getResultExpr(), state, depth + 1);
            return;
        }
        if (const auto* uop = dyn_cast<UnaryOperator>(stmt);
            uop && uop->isIncrementDecrementOp()) {
            weaken_ptr_targets(uop->getSubExpr(), state);
        }
        for (const Stmt* child : stmt->children()) {
            if (child) weaken_nested_ptr_inc_dec(child, state, depth + 1);
        }
    }

    static bool block_ends_with_stmt(const CFGBlock* block, const Stmt* target) {
        if (!block || !target) return false;
        auto normalize = [](const Stmt* s) -> const Stmt* {
            if (!s) return nullptr;
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(s)) s = ewc->getSubExpr();
            if (const auto* e = dyn_cast<Expr>(s)) {
                e = e->IgnoreImplicit();
                if (const auto* paren = dyn_cast<ParenExpr>(e))
                    e = paren->getSubExpr()->IgnoreImplicit();
                return e;
            }
            return s;
        };
        const Stmt* norm_target = normalize(target);
        for (auto it = block->rbegin(); it != block->rend(); ++it) {
            if (auto item = it->getAs<CFGStmt>())
                return normalize(item->getStmt()) == norm_target;
        }
        return false;
    }

    static bool is_var_ref(const Expr* expr, const VarDecl* target) {
        if (!expr || !target) return false;
        const auto* ref = dyn_cast<DeclRefExpr>(expr->IgnoreParenImpCasts());
        return ref && ref->getDecl() == target;
    }

    bool is_const_one_expr(const Expr* expr) const {
        if (!expr || expr->isTypeDependent() || expr->isValueDependent()) return false;
        if (const auto val = expr->getIntegerConstantExpr(context))
            return !val->isNegative() && val->getLimitedValue() == 1;
        return false;
    }

    bool match_complete_volatile_zero_loop_shape(const ForStmt* for_s, uint64_t& out_total_bytes,
                                                 const Expr*& out_base, bool& out_is_post_inc,
                                                 const VarDecl* len_param = nullptr,
                                                 bool* out_used_len_param = nullptr) const {
        out_total_bytes = 0;
        out_base = nullptr;
        out_is_post_inc = false;
        if (out_used_len_param) *out_used_len_param = false;
        if (!for_s || !for_s->getInit() || !for_s->getCond() || !for_s->getInc() ||
            !for_s->getBody())
            return false;

        // 1. Loop counter initialized to constant 0.
        const VarDecl* idx_var = nullptr;
        if (const auto* ds = dyn_cast<DeclStmt>(for_s->getInit()); ds && ds->isSingleDecl()) {
            idx_var = dyn_cast<VarDecl>(ds->getSingleDecl());
            if (!idx_var || !idx_var->hasInit() || !is_zero_constant_expr(idx_var->getInit()))
                return false;
        } else if (const auto* init_op = dyn_cast<BinaryOperator>(for_s->getInit());
                   init_op && init_op->getOpcode() == BO_Assign &&
                   is_zero_constant_expr(init_op->getRHS())) {
            if (const auto* ref = dyn_cast<DeclRefExpr>(init_op->getLHS()->IgnoreParenImpCasts()))
                idx_var = dyn_cast<VarDecl>(ref->getDecl());
        }
        if (!idx_var || !idx_var->hasLocalStorage() || idx_var->getType()->isReferenceType() ||
            idx_var->getType().isVolatileQualified() ||
            !idx_var->getType()->isIntegralOrEnumerationType())
            return false;

        // 2. Loop condition bounds `idx_var` from 0 to a compile-time constant count (or `len_param`).
        const auto* cond = dyn_cast<BinaryOperator>(for_s->getCond()->IgnoreParenImpCasts());
        if (!cond) return false;
        auto op = cond->getOpcode();
        const Expr* bound_expr = nullptr;
        if (is_var_ref(cond->getLHS(), idx_var)) {
            bound_expr = cond->getRHS();
        } else if (is_var_ref(cond->getRHS(), idx_var)) {
            op = BinaryOperator::reverseComparisonOp(op);
            bound_expr = cond->getLHS();
        } else {
            return false;
        }
        if (op != BO_LT && op != BO_LE && op != BO_NE) return false;
        if (!bound_expr || bound_expr->isTypeDependent() || bound_expr->isValueDependent())
            return false;
        const QualType idx_ty = idx_var->getType().getCanonicalType().getUnqualifiedType();
        const unsigned idx_bits = context.getIntWidth(idx_ty);
        if (idx_bits == 0) return false;
        const bool idx_unsigned = !idx_ty->isSignedIntegerOrEnumerationType();
        uint64_t elems_wiped = 0;
        if (len_param && (op == BO_LT || op == BO_NE) && is_var_ref(bound_expr, len_param)) {
            const QualType len_ty = len_param->getType().getCanonicalType().getUnqualifiedType();
            const unsigned len_bits = context.getIntWidth(len_ty);
            const bool len_unsigned = !len_ty->isSignedIntegerOrEnumerationType();
            if (len_bits == 0 || idx_bits < len_bits || idx_unsigned != len_unsigned) return false;
            elems_wiped = 1;
            if (out_used_len_param) *out_used_len_param = true;
        } else {
            const auto bound_val = bound_expr->getIntegerConstantExpr(context);
            if (!bound_val || bound_val->isNegative() || bound_val->getActiveBits() > 64)
                return false;
            const unsigned value_bits = idx_unsigned ? idx_bits : (idx_bits - 1);
            const uint64_t idx_max = value_bits >= 64
                                         ? std::numeric_limits<uint64_t>::max()
                                         : ((uint64_t{1} << value_bits) - 1);
            elems_wiped = bound_val->getLimitedValue();
            if (op == BO_LE ? (elems_wiped >= idx_max) : (elems_wiped > idx_max)) return false;
            if (op == BO_LE) {
                if (elems_wiped == std::numeric_limits<uint64_t>::max()) return false;
                ++elems_wiped;
            }
            if (elems_wiped == 0) return false;
        }

        // 3. Increment advances `idx_var` by exactly 1.
        const Stmt* inc = for_s->getInc()->IgnoreImplicit();
        if (const auto* paren = dyn_cast<ParenExpr>(inc)) inc = paren->getSubExpr()->IgnoreImplicit();
        bool unit_step = false;
        if (const auto* uo = dyn_cast<UnaryOperator>(inc)) {
            unit_step = (uo->getOpcode() == UO_PreInc || uo->getOpcode() == UO_PostInc) &&
                        is_var_ref(uo->getSubExpr(), idx_var);
        } else if (const auto* cao = dyn_cast<CompoundAssignOperator>(inc)) {
            unit_step = cao->getOpcode() == BO_AddAssign && is_var_ref(cao->getLHS(), idx_var) &&
                        is_const_one_expr(cao->getRHS());
        } else if (const auto* bo = dyn_cast<BinaryOperator>(inc);
                   bo && bo->getOpcode() == BO_Assign && is_var_ref(bo->getLHS(), idx_var)) {
            if (const auto* add = dyn_cast<BinaryOperator>(bo->getRHS()->IgnoreParenImpCasts());
                add && add->getOpcode() == BO_Add) {
                unit_step = (is_var_ref(add->getLHS(), idx_var) && is_const_one_expr(add->getRHS())) ||
                            (is_var_ref(add->getRHS(), idx_var) && is_const_one_expr(add->getLHS()));
            }
        }
        if (!unit_step) return false;

        // 4. Body must be a single unconditional volatile store of constant 0.
        const Stmt* body = for_s->getBody();
        if (const auto* cs = dyn_cast<CompoundStmt>(body)) {
            if (cs->size() != 1) return false;
            body = cs->body_front();
        }
        const auto* assign = dyn_cast_or_null<BinaryOperator>(body);
        if (!assign || assign->getOpcode() != BO_Assign ||
            !is_zero_constant_expr(assign->getRHS()))
            return false;
        const Expr* lhs = assign->getLHS()->IgnoreParens();
        const QualType lhs_type = lhs->getType();
        if (lhs_type.isNull() || !lhs_type.isVolatileQualified() ||
            lhs_type->isIncompleteType() || lhs_type->isDependentType())
            return false;

        const Expr* base = nullptr;
        bool is_post_inc = false;
        if (const auto* sub = dyn_cast<ArraySubscriptExpr>(lhs)) {
            if (is_var_ref(sub->getIdx(), idx_var))
                base = sub->getBase();
            else if (is_var_ref(sub->getBase(), idx_var))
                base = sub->getIdx();
        } else if (const auto* deref = dyn_cast<UnaryOperator>(lhs);
                   deref && deref->getOpcode() == UO_Deref) {
            const Expr* inner = deref->getSubExpr()->IgnoreParenImpCasts();
            if (const auto* add = dyn_cast<BinaryOperator>(inner);
                add && add->getOpcode() == BO_Add) {
                if (add->getLHS()->getType()->isPointerType() &&
                    is_var_ref(add->getRHS(), idx_var))
                    base = add->getLHS();
                else if (add->getRHS()->getType()->isPointerType() &&
                         is_var_ref(add->getLHS(), idx_var))
                    base = add->getRHS();
            } else if (const auto* pinc = dyn_cast<UnaryOperator>(inner);
                       pinc && pinc->getOpcode() == UO_PostInc) {
                const Expr* ptr_e = pinc->getSubExpr()->IgnoreParenImpCasts();
                if (!ptr_e->getType().isVolatileQualified()) {
                    base = ptr_e;
                    is_post_inc = true;
                }
            }
        }
        if (!base) return false;
        if (const auto* bref = dyn_cast<DeclRefExpr>(base->IgnoreParenImpCasts())) {
            if (const auto* bv = dyn_cast<VarDecl>(bref->getDecl());
                bv && bv->getType()->isPointerType() && bv->getType().isVolatileQualified())
                return false;
        }

        const int64_t elem_bytes_signed = context.getTypeSizeInChars(lhs_type).getQuantity();
        if (elem_bytes_signed <= 0) return false;
        const uint64_t elem_bytes = static_cast<uint64_t>(elem_bytes_signed);
        const uint64_t max_u64 = std::numeric_limits<uint64_t>::max();
        out_total_bytes =
            (elems_wiped > max_u64 / elem_bytes) ? max_u64 : (elems_wiped * elem_bytes);
        out_base = base;
        out_is_post_inc = is_post_inc;
        return true;
    }

    // Detects a provably complete volatile zeroing ForStmt (e.g.
    // `for (size_t i = 0; i < sizeof(key); ++i) p[i] = 0;`) and returns the
    // uniquely targeted Rule D local variable, or nullptr if incomplete/ambiguous.
    const VarDecl* get_complete_volatile_zero_target(const ForStmt* for_s,
                                                     const CryptoState& state,
                                                     const CryptoState* loop_entry) const {
        uint64_t total_bytes = 0;
        const Expr* base = nullptr;
        bool is_post_inc = false;
        if (!match_complete_volatile_zero_loop_shape(for_s, total_bytes, base, is_post_inc))
            return nullptr;

        const CryptoState* ptr_state = is_post_inc ? loop_entry : &state;
        if (!ptr_state) return nullptr;
        std::set<WriteTarget> ptr_targets;
        if (!collect_pointer_expr_targets(base, *ptr_state, ptr_targets) || ptr_targets.size() != 1)
            return nullptr;
        const WriteTarget& t = *ptr_targets.begin();
        if (t.is_weak || t.via_indirection || t.is_field || !t.var ||
            !is_rule_d_tracked_local(t.var))
            return nullptr;
        const QualType var_type = t.var->getType();
        if (var_type->isIncompleteType() || var_type->isDependentType()) return nullptr;
        const int64_t var_bytes = context.getTypeSizeInChars(var_type).getQuantity();
        if (var_bytes < 0 || total_bytes < static_cast<uint64_t>(var_bytes)) return nullptr;
        return t.var;
    }

    void collect_loop_zero_assigns(Stmt* body) {
        struct LoopZeroFinder : RecursiveASTVisitor<LoopZeroFinder> {
            unsigned loop_depth = 0;
            const CryptoSafetyVisitor& owner;
            llvm::SmallPtrSetImpl<const Stmt*>& out;
            llvm::SmallPtrSetImpl<const Stmt*>& range_conds;

            LoopZeroFinder(const CryptoSafetyVisitor& owner, llvm::SmallPtrSetImpl<const Stmt*>& out,
                           llvm::SmallPtrSetImpl<const Stmt*>& range_conds)
                : owner(owner), out(out), range_conds(range_conds) {}

            bool TraverseLambdaExpr(LambdaExpr*) { return true; }

            bool TraverseForStmt(ForStmt* s) {
                ++loop_depth;
                const bool ok = RecursiveASTVisitor::TraverseForStmt(s);
                --loop_depth;
                return ok;
            }
            bool TraverseWhileStmt(WhileStmt* s) {
                ++loop_depth;
                const bool ok = RecursiveASTVisitor::TraverseWhileStmt(s);
                --loop_depth;
                return ok;
            }
            bool TraverseDoStmt(DoStmt* s) {
                ++loop_depth;
                const bool ok = RecursiveASTVisitor::TraverseDoStmt(s);
                --loop_depth;
                return ok;
            }
            bool TraverseCXXForRangeStmt(CXXForRangeStmt* s) {
                if (s->getCond()) range_conds.insert(s->getCond()->IgnoreParenImpCasts());
                ++loop_depth;
                const bool ok = RecursiveASTVisitor::TraverseCXXForRangeStmt(s);
                --loop_depth;
                return ok;
            }

            bool VisitBinaryOperator(BinaryOperator* bin) {
                if (loop_depth > 0 && bin->getOpcode() == BO_Assign &&
                    owner.is_zero_constant_expr(bin->getRHS())) {
                    out.insert(bin);
                }
                return true;
            }

            bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr* op) {
                if (loop_depth > 0 && op->getOperator() == OO_Equal && op->getNumArgs() == 2 &&
                    owner.is_zero_constant_expr(op->getArg(1))) {
                    out.insert(op);
                }
                return true;
            }
        };
        loop_zero_assigns.clear();
        range_for_conds.clear();
        if (body) LoopZeroFinder(*this, loop_zero_assigns, range_for_conds).TraverseStmt(body);
    }

    void add_record_sensitive_fields(const FieldPath& root, QualType rec_type,
                                     CryptoState& state, unsigned depth = 0) const {
        if (depth > 8 || rec_type.isNull()) return;
        const auto* rec = rec_type->getAsCXXRecordDecl();
        const auto* def = rec ? rec->getDefinition() : nullptr;
        if (!def) return;
        for (const auto& base : def->bases()) {
            add_record_sensitive_fields(root, base.getType(), state, depth + 1);
        }
        for (const auto* field : def->fields()) {
            if (field->isUnnamedBitField() || is_sensitive_metadata_field(field)) continue;
            FieldPath child = root;
            child.second.push_back(field->getCanonicalDecl());
            state.fields.insert(truncate_at_union_boundary(child));
            const QualType fty = field->getType().getNonReferenceType();
            const QualType elem_ty =
                fty->isArrayType() ? context.getBaseElementType(fty) : fty;
            if (elem_ty->isRecordType()) {
                add_record_sensitive_fields(child, elem_ty, state, depth + 1);
            }
        }
    }

    void transfer_ctor_initializer(const CXXCtorInitializer* init, CryptoState& state,
                                   bool diagnose) {
        if (!init) return;
        const Expr* init_expr = init->getInit();
        if (!init_expr) return;
        if (!diagnose && !isa<CallExpr, LambdaExpr>(init_expr))
            process_lambdas_in_stmt(init_expr, state);
        transfer_stmt(init_expr, state, diagnose);

        if (init->isBaseInitializer() || init->isDelegatingInitializer()) {
            const QualType target_ty =
                init->isBaseInitializer() && init->getBaseClass()
                    ? QualType(init->getBaseClass(), 0)
                    : (init->getTypeSourceInfo() ? init->getTypeSourceInfo()->getType()
                                                 : QualType());
            if (!target_ty.isNull()) {
                const CryptoState src_state = state;
                if (expr_is_sensitive(init_expr, src_state))
                    add_record_sensitive_fields({nullptr, {}}, target_ty, state);
                apply_record_tainted_offset_fields(init_expr, {nullptr, {}}, src_state, state,
                                                   /*strong=*/false);
                apply_record_ptr_field_targets(init_expr, {nullptr, {}}, src_state, state,
                                               /*strong=*/false);
            }
            return;
        }

        FieldPath dst_path{nullptr, {}};
        if (init->isIndirectMemberInitializer()) {
            for (const NamedDecl* nd : init->getIndirectMember()->chain()) {
                if (const auto* fd = dyn_cast<FieldDecl>(nd))
                    dst_path.second.push_back(fd->getCanonicalDecl());
            }
        } else if (const FieldDecl* field = init->getAnyMember()) {
            dst_path.second.push_back(field->getCanonicalDecl());
        }
        if (dst_path.second.empty()) return;
        const FieldDecl* field = dst_path.second.back();
        const QualType field_ty = field->getType().getNonReferenceType();

        if (is_intrinsically_sensitive_decl(field) || expr_is_sensitive(init_expr, state))
            state.fields.insert(truncate_at_union_boundary(dst_path));
        else if (!field_path_enters_union(dst_path))
            state.erase_field_subtree(dst_path);

        if (field->getType()->isReferenceType()) {
            llvm::SmallVector<WriteTarget, 4> wt;
            bool ok = true;
            collect_write_targets(init_expr, state, wt, 0, &ok);
            std::set<WriteTarget> rt(wt.begin(), wt.end());
            state.set_ref_field_targets(dst_path, rt, ok && !rt.empty());
        } else if (field_ty->isPointerType()) {
            std::set<WriteTarget> ptr_targets;
            const bool ptr_ok = collect_pointer_expr_targets(init_expr, state, ptr_targets);
            state.set_ptr_targets(dst_path, ptr_targets, ptr_ok);
            if (expr_has_tainted_pointer_offset(init_expr, state))
                add_tainted_offset_path(dst_path, state);
            else if (!field_path_enters_union(dst_path))
                state.erase_tainted_offset_fields_subtree(dst_path);
        } else if (field_ty->isArrayType() &&
                   context.getBaseElementType(field_ty)->isPointerType()) {
            std::set<WriteTarget> pt;
            bool all_ok = true;
            bool any_offset = false;
            unsigned leaf_count = 0;
            collect_ptr_array_init(init_expr, state, pt, all_ok, any_offset, leaf_count);
            state.erase_ptr_targets_subtree(dst_path);
            auto& out_set = state.ptr_targets[dst_path];
            for (WriteTarget wt : pt) {
                wt.is_weak = true;
                wt.via_indirection = true;
                out_set.insert(std::move(wt));
            }
            (void)all_ok;
            state.ptr_unknown.insert(dst_path);
            if (any_offset)
                add_tainted_offset_path(dst_path, state);
            else if (!field_path_enters_union(dst_path))
                state.erase_tainted_offset_fields_subtree(dst_path);
        } else if (field_ty->isRecordType() ||
                   (field_ty->isArrayType() &&
                    context.getBaseElementType(field_ty)->isRecordType())) {
            const CryptoState src_state = state;
            apply_record_tainted_offset_fields(init_expr, dst_path, src_state, state,
                                               /*strong=*/true);
            apply_record_ptr_field_targets(init_expr, dst_path, src_state, state, /*strong=*/true);
        }
    }

    void collect_dtor_captured_targets(const Expr* init, const CryptoState& state,
                                       std::set<WriteTarget>& out, unsigned depth = 0) const {
        if (!init || depth > 16) return;
        const Expr* expr = unwrap_value_wrappers(init);
        while (expr) {
            if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr);
                cast && cast->getCastKind() == CK_NoOp) {
                expr = unwrap_value_wrappers(cast->getSubExpr());
            } else if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
                expr = unwrap_value_wrappers(bte->getSubExpr());
            } else if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(expr)) {
                expr = unwrap_value_wrappers(fce->getSubExpr());
            } else {
                break;
            }
        }
        if (!expr) return;
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(expr)) {
            const auto* cd = ctor->getConstructor();
            if (cd && ctor->getNumArgs() == 1 &&
                (cd->isCopyConstructor() || cd->isMoveConstructor())) {
                collect_dtor_captured_targets(ctor->getArg(0), state, out, depth + 1);
                return;
            }
            const unsigned num_params = cd ? cd->getNumParams() : 0;
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const Expr* arg = ctor->getArg(i);
                if (!arg) continue;
                if (cd && i < num_params) {
                    const QualType pt = cd->getParamDecl(i)->getType();
                    const QualType non_ref = pt.getNonReferenceType();
                    const bool is_mut_ptr = pt->isPointerType() &&
                                            !pt->getPointeeType().isConstQualified() &&
                                            !pt->isFunctionPointerType();
                    const bool is_mut_ref = pt->isReferenceType() && !non_ref.isConstQualified();
                    if (is_mut_ptr || is_const_ref_to_mut_ptr(pt)) {
                        collect_pointer_expr_targets(arg, state, out);
                    } else if (is_mut_ref) {
                        llvm::SmallVector<WriteTarget, 4> wt;
                        collect_write_targets(arg, state, wt);
                        out.insert(wt.begin(), wt.end());
                        if (non_ref->isPointerType())
                            collect_pointer_expr_targets(arg, state, out);
                        else if (non_ref->isRecordType())
                            collect_dtor_captured_targets(arg, state, out, depth + 1);
                    } else if (non_ref->isRecordType()) {
                        collect_dtor_captured_targets(arg, state, out, depth + 1);
                    }
                } else {
                    const QualType at = arg->getType().getNonReferenceType();
                    if (at->isPointerType() && !at->getPointeeType().isConstQualified() &&
                        !at->isFunctionPointerType())
                        collect_pointer_expr_targets(arg, state, out);
                }
            }
            return;
        }
        auto absorb_init_elem = [&](QualType fty, const Expr* elem) {
            if (!elem) return;
            const QualType non_ref = fty.getNonReferenceType();
            const bool is_mut_ptr = fty->isPointerType() &&
                                    !fty->getPointeeType().isConstQualified() &&
                                    !fty->isFunctionPointerType();
            const bool is_mut_ref = fty->isReferenceType() && !non_ref.isConstQualified();
            if (is_mut_ptr || is_const_ref_to_mut_ptr(fty)) {
                collect_pointer_expr_targets(elem, state, out);
            } else if (is_mut_ref) {
                llvm::SmallVector<WriteTarget, 4> wt;
                collect_write_targets(elem, state, wt);
                out.insert(wt.begin(), wt.end());
                if (non_ref->isPointerType())
                    collect_pointer_expr_targets(elem, state, out);
                else if (non_ref->isRecordType())
                    collect_dtor_captured_targets(elem, state, out, depth + 1);
            } else if (non_ref->isRecordType()) {
                collect_dtor_captured_targets(elem, state, out, depth + 1);
            }
        };
        if (const auto* list = dyn_cast<InitListExpr>(expr)) {
            const InitListExpr* sem = list->isSemanticForm() ? list : list->getSemanticForm();
            const InitListExpr* target = sem ? sem : list;
            if (const auto* rec = target->getType()->getAsCXXRecordDecl()) {
                if (const auto* def = rec->getDefinition()) {
                    unsigned idx = 0;
                    for (unsigned b = 0; b < def->getNumBases() && idx < target->getNumInits();
                         ++b) {
                        collect_dtor_captured_targets(target->getInit(idx++), state, out,
                                                      depth + 1);
                    }
                    for (const auto* field : def->fields()) {
                        if (field->isUnnamedBitField() || idx >= target->getNumInits()) continue;
                        absorb_init_elem(field->getType(), target->getInit(idx++));
                    }
                    return;
                }
            }
            for (const Expr* elem : target->inits()) {
                if (!elem) continue;
                absorb_init_elem(elem->getType(), elem);
            }
            return;
        }
        if (const auto* paren = dyn_cast<CXXParenListInitExpr>(expr)) {
            const auto inits = paren->getInitExprs();
            if (const auto* rec = paren->getType()->getAsCXXRecordDecl()) {
                if (const auto* def = rec->getDefinition()) {
                    unsigned idx = 0;
                    for (unsigned b = 0; b < def->getNumBases() && idx < inits.size(); ++b)
                        collect_dtor_captured_targets(inits[idx++], state, out, depth + 1);
                    for (const auto* field : def->fields()) {
                        if (field->isUnnamedBitField() || idx >= inits.size()) continue;
                        absorb_init_elem(field->getType(), inits[idx++]);
                    }
                    return;
                }
            }
            for (const Expr* elem : inits) {
                if (!elem) continue;
                absorb_init_elem(elem->getType(), elem);
            }
            return;
        }
        if (const VarDecl* src_var = direct_var(expr)) {
            if (auto it = state.dtor_captured_targets.find(src_var);
                it != state.dtor_captured_targets.end()) {
                out.insert(it->second.begin(), it->second.end());
            }
        }
    }

    void apply_implicit_dtor_effects(const CFGImplicitDtor& dtor_item, CryptoState& state) {
        const CXXDestructorDecl* dtor = dtor_item.getDestructorDecl(context);
        if (!dtor || dtor->isTrivial()) return;
        std::set<WriteTarget> targets;
        bool obj_sensitive = false;
        bool obj_offset_tainted = false;
        if (auto auto_dtor = dtor_item.getAs<CFGAutomaticObjDtor>()) {
            const VarDecl* var = auto_dtor->getVarDecl();
            if (!var) return;
            if (is_intrinsically_sensitive_decl(var) || state.vars.count(var) ||
                state.has_any_field_for(var)) {
                obj_sensitive = true;
            }
            if (state.tainted_offset_vars.count(var)) {
                obj_offset_tainted = true;
            } else {
                for (auto it = state.tainted_offset_fields.lower_bound({var, {}});
                     it != state.tainted_offset_fields.end() && it->first == var; ++it) {
                    obj_offset_tainted = true;
                    break;
                }
            }
            collect_root_mutable_targets({var, {}}, state, targets);
        } else if (auto temp_dtor = dtor_item.getAs<CFGTemporaryDtor>()) {
            const CXXBindTemporaryExpr* bte = temp_dtor->getBindTemporaryExpr();
            if (!bte) return;
            const Expr* sub = unwrap_value_wrappers(bte->getSubExpr());
            while (const auto* fce = dyn_cast_or_null<CXXFunctionalCastExpr>(sub))
                sub = unwrap_value_wrappers(fce->getSubExpr());
            collect_dtor_captured_targets(bte->getSubExpr(), state, targets);
            if (sub) {
                obj_sensitive = expr_is_sensitive(sub, state);
                obj_offset_tainted = expr_has_tainted_offset_subtree(sub, state);
            }
        }
        if (targets.empty()) return;
        llvm::SmallVector<WriteTarget, 4> vec(targets.begin(), targets.end());
        dirty_write_targets(vec, state);
        weaken_ptr_targets_for_write_targets(vec, state);
        if (obj_sensitive || obj_offset_tainted) taint_write_targets(vec, state);
        if (obj_offset_tainted) {
            for (const WriteTarget& t : vec) {
                const QualType target_ty =
                    t.is_field ? (t.field.second.empty()
                                      ? (t.field.first ? t.field.first->getType() : QualType())
                                      : t.field.second.back()->getType())
                               : (t.var ? t.var->getType() : QualType());
                const QualType non_ref =
                    target_ty.isNull() ? QualType() : target_ty.getNonReferenceType();
                const FieldPath fp = t.is_field ? t.field : FieldPath{t.var, {}};
                if (!non_ref.isNull() && non_ref->isPointerType()) {
                    add_tainted_offset_path(fp, state);
                } else if (!non_ref.isNull() && non_ref->isRecordType()) {
                    add_record_ptr_field_offsets(fp, non_ref, state);
                }
            }
        }
    }

    void analyze_function(const FunctionDecl* fn) {
        if (!fn || !fn->doesThisDeclarationHaveABody() || fn->isDependentContext()) return;
        if (!in_scope(fn->getLocation())) return;

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.AddInitializers = true;
        opts.AddEHEdges = true;
        auto graph = CFG::buildCFG(fn, fn->getBody(), &context, opts);
        if (!graph) return;
        if (graph->getNumBlockIDs() > 4096) {
            report(fn->getSourceRange(),
                   "incomplete crypto safety analysis: function exceeds CFG block limit");
            return;
        }

        CryptoState entry_state;
        if (const auto* method = dyn_cast<CXXMethodDecl>(fn)) {
            if (const auto* parent = method->getParent(); parent && parent->isLambda()) {
                if (auto it = lambda_captured_state.find(parent);
                    it != lambda_captured_state.end()) {
                    entry_state = it->second;
                }
            }
        }
        for (const auto* param : fn->parameters()) {
            if (is_intrinsically_sensitive_decl(param)) entry_state.vars.insert(param);
        }

        auto [entry_it, fresh_fn] = analyzed_entry_state.try_emplace(fn, entry_state);
        if (!fresh_fn) {
            if (!entry_it->second.merge_taint_from(entry_state)) return;
            entry_state = entry_it->second;
        }

        current_fn = fn;
        unevaluated_builtin_nodes.clear();
        std::vector<const Stmt*> pending{fn->getBody()};
        while (!pending.empty()) {
            const Stmt* node = pending.back();
            pending.pop_back();
            if (!node) continue;
            if (const auto* call = dyn_cast<CallExpr>(node);
                call && call->isUnevaluatedBuiltinCall(context)) {
                std::vector<const Stmt*> unevaluated{call};
                while (!unevaluated.empty()) {
                    const Stmt* child_node = unevaluated.back();
                    unevaluated.pop_back();
                    if (!child_node || !unevaluated_builtin_nodes.insert(child_node).second)
                        continue;
                    for (const Stmt* child : child_node->children())
                        unevaluated.push_back(child);
                }
                continue;
            }
            for (const Stmt* child : node->children()) pending.push_back(child);
        }
        current_fn_is_ct = has_annot(fn, "safecpp.constant_time");
        current_fn_is_secure_zero = is_secure_zero_callee(fn);
        collect_loop_zero_assigns(fn->getBody());

        std::map<const CFGBlock*, CryptoState> incoming;
        std::map<const CFGBlock*, CryptoState> loop_entry_state;
        incoming.emplace(&graph->getEntry(), entry_state);
        std::deque<const CFGBlock*> work{&graph->getEntry()};
        unsigned steps = 0;
        const unsigned max_steps = graph->getNumBlockIDs() * 16 + 64;

        while (!work.empty() && steps++ < max_steps) {
            const auto* block = work.front();
            work.pop_front();
            CryptoState out = incoming.at(block);
            const Stmt* term = block->getTerminatorStmt();
            const bool last_is_throw = !block->empty() && block->back().getAs<CFGStmt>() &&
                                       isa<CXXThrowExpr>(block->back().getAs<CFGStmt>()->getStmt());
            const bool is_throw_term = (term && isa<CXXThrowExpr>(term)) || last_is_throw;
            const bool has_eh_edges =
                !block->getTerminator().isValid() && block->succ_size() > 1 && !block->empty();
            CryptoState eh_state = out;
            const size_t n = block->size();
            for (size_t i = 0; i < n; ++i) {
                const bool is_tail = has_eh_edges && i + 1 == n;
                if (is_tail) eh_state = out;
                if (auto item = (*block)[i].getAs<CFGStmt>())
                    transfer_stmt(item->getStmt(), out, /*diagnose=*/false);
                else if (auto init_item = (*block)[i].getAs<CFGInitializer>())
                    transfer_ctor_initializer(init_item->getInitializer(), out, /*diagnose=*/false);
                else if (auto dtor_item = (*block)[i].getAs<CFGImplicitDtor>())
                    apply_implicit_dtor_effects(*dtor_item, out);
                if (is_tail) {
                    eh_state.merge_taint_from(out);
                    eh_state.merge_dirty_from(out);
                }
            }
            if (!has_eh_edges) eh_state = out;
            size_t succ_idx = 0;
            for (const auto& edge : block->succs()) {
                const auto* next = edge.getReachableBlock();
                const size_t idx = succ_idx++;
                if (!next) continue;
                const bool is_eh_edge = (has_eh_edges && idx > 0) || is_throw_term;
                if (is_eh_edge) {
                    if (next == &graph->getExit()) {
                        // Uncaught unwind leaves abnormally; do not warn on Rule D for this edge.
                        auto [it, fresh] = incoming.try_emplace(next, eh_state);
                        if (fresh) {
                            it->second.dirty_locals.clear();
                            work.push_back(next);
                        } else if (it->second.merge_taint_from(eh_state)) {
                            work.push_back(next);
                        }
                    } else {
                        // Entering a catch block may subsequently return normally, so keep dirty.
                        auto [it, fresh] = incoming.try_emplace(next, eh_state);
                        if (fresh || it->second.merge_all_from(eh_state)) work.push_back(next);
                    }
                } else {
                    bool loop_entry_changed = false;
                    if (const auto* next_for =
                            dyn_cast_or_null<ForStmt>(next->getTerminatorStmt())) {
                        if (!block_ends_with_stmt(block, next_for->getInc())) {
                            auto [lit, lfresh] = loop_entry_state.try_emplace(next, out);
                            loop_entry_changed = lfresh || lit->second.merge_all_from(out);
                        }
                    }
                    CryptoState edge_out = out;
                    if (const auto* for_s = dyn_cast_or_null<ForStmt>(term);
                        for_s && idx == 1) {
                        const auto lit = loop_entry_state.find(block);
                        const CryptoState* entry_ptr =
                            lit != loop_entry_state.end() ? &lit->second : nullptr;
                        if (const VarDecl* wiped =
                                get_complete_volatile_zero_target(for_s, out, entry_ptr))
                            edge_out.dirty_locals.erase(wiped);
                    }
                    auto [it, fresh] = incoming.try_emplace(next, edge_out);
                    if (fresh || it->second.merge_all_from(edge_out) || loop_entry_changed)
                        work.push_back(next);
                }
            }
        }
        if (!work.empty()) {
            report(fn->getSourceRange(),
                   "incomplete crypto safety analysis: worklist iteration limit exceeded");
            return;
        }

        // Diagnostic pass over all reachable CFG blocks.
        for (const auto& [block, start] : incoming) {
            CryptoState state = start;
            for (const auto& elem : *block) {
                if (auto item = elem.getAs<CFGStmt>())
                    transfer_stmt(item->getStmt(), state, /*diagnose=*/true);
                else if (auto init_item = elem.getAs<CFGInitializer>())
                    transfer_ctor_initializer(init_item->getInitializer(), state, /*diagnose=*/true);
                else if (auto dtor_item = elem.getAs<CFGImplicitDtor>())
                    apply_implicit_dtor_effects(*dtor_item, state);
            }
            if (const Stmt* term = block->getTerminatorStmt()) {
                if (const auto* if_s = dyn_cast<IfStmt>(term))
                    check_branch_cond(if_s->getCond(), state);
                else if (const auto* while_s = dyn_cast<WhileStmt>(term))
                    check_branch_cond(while_s->getCond(), state);
                else if (const auto* do_s = dyn_cast<DoStmt>(term))
                    check_branch_cond(do_s->getCond(), state);
                else if (const auto* for_s = dyn_cast<ForStmt>(term))
                    check_branch_cond(for_s->getCond(), state);
                else if (const auto* sw_s = dyn_cast<SwitchStmt>(term))
                    check_branch_cond(sw_s->getCond(), state);
                else if (const auto* cond_op = dyn_cast<ConditionalOperator>(term))
                    check_branch_cond(cond_op->getCond(), state);
                else if (const auto* bcond_op = dyn_cast<BinaryConditionalOperator>(term))
                    check_branch_cond(bcond_op->getCond(), state);
                else if (const auto* bin = dyn_cast<BinaryOperator>(term);
                         bin && (bin->getOpcode() == BO_LAnd || bin->getOpcode() == BO_LOr)) {
                    check_branch_cond(bin, state);
                }
            }
        }

        // Rule D: check dirty local raw sensitive buffers at normal function exit.
        if (auto exit_it = incoming.find(&graph->getExit()); exit_it != incoming.end()) {
            for (const VarDecl* var : exit_it->second.dirty_locals) {
                report(var->getSourceRange(),
                       "sensitive local buffer exits scope without secure erasure ('" +
                           var->getNameAsString() + "')");
            }
        }
    }

public:
    static constexpr llvm::StringLiteral gate_name = "crypto";
    UafWarnings warnings;

    CryptoSafetyVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    bool VisitFunctionDecl(const FunctionDecl* fn) {
        if (const auto* m = dyn_cast<CXXMethodDecl>(fn); m && m->getParent()->isLambda()) {
            // Defer non-generic lambdas until process_lambda populates captures;
            // analyze generic lambda specializations so they are never skipped.
            if (!m->isFunctionTemplateSpecialization() || m->isDependentContext()) return true;
        }
        analyze_function(fn);
        return true;
    }
};
