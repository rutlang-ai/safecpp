// Type confusion safety gate (CWE-843 / CWE-704):
//
// Part A — Untagged `union` active-member tracking (path-sensitive CFG dataflow):
//   - Tracks active member state of local, struct-member, anonymous, and pointer-
//     rooted union objects across CFG paths:
//       * Uninitialized: local union never written (or explicitly destroyed).
//       * Active(FieldDecl*): single proven active union member on all paths.
//       * Unknown: conflicting branches at CFG join, external/parameter/global
//         union, or union escaped via non-const address-of / reference / call.
//   - Writing a union field directly (`u.a = ...`), aggregate/designated init
//     (`{.a = ...}`), value-init (`U u{}` -> first member or in-class init), or
//     placement new (`new (&u.a) T(...)`) sets active member to `a`.
//   - Explicit destructor call (`u.a.~T()`) verifies `a` is active and resets to
//     Uninitialized.
//   - Reading an inactive member is diagnosed unless it accesses a member of the
//     standard-layout common initial sequence (C++ [class.mem.general]).
//
// Part B — Unsafe downcast & unrelated pointer-cast detection:
//   - Flags `static_cast<Derived*>(base)`, `static_cast<Derived&>(base)`,
//     `static_cast<Derived&&>(base)`, C-style `(Derived*)base` / `(Derived&)base`,
//     and `reinterpret_cast<Derived*>(base)` / `(Derived&)base` unless:
//       * it uses `dynamic_cast`,
//       * it is a standard CRTP `static_cast<Derived*>(this)` / `Derived&(*this)`
//         inside a member function of `Base<Derived>`,
//       * it is inside a `SAFECPP_CHECKED_DOWNCAST`-annotated helper function, or
//       * all reaching CFG paths prove a matching type-tag guard:
//           - `if (base->kind == Kind::Derived)` / `switch (base->kind)` (where
//             `kind` is annotated `SAFECPP_TYPE_TAG` or is a recognized enum tag
//             field/getter matching `Derived`),
//           - `dynamic_cast<Derived*>(base) != nullptr` / `if (auto* d = dynamic_cast<Derived*>(base))`,
//           - `SAFECPP_TYPE_GUARD(Derived)` predicate check.
//     (`reinterpret_cast` downcast at a non-zero base offset still warns even
//     when guarded because `reinterpret_cast` skips base-subobject adjustment.)
//   - Flags `reinterpret_cast` / C-style bitcast between unrelated non-char,
//     non-byte, non-void record pointer/reference types, and direct round-trips
//     `static_cast<Bar*>(static_cast<void*>(foo))`.
class TypeConfusionVisitor : public RecursiveASTVisitor<TypeConfusionVisitor> {
    ASTContext& context;
    std::string checkout;
    std::set<std::pair<unsigned, std::string>> reported;
    llvm::DenseSet<const FunctionDecl*> analyzed_fns;
    const CXXMethodDecl* current_method = nullptr;
    bool skip_this_root = false;

    struct PathKey {
        // nullptr represents `this` inside a member function.
        const VarDecl* root = nullptr;
        // nullptr entry represents a pointer dereference step (`->` / `*`).
        // FieldDecl* represents a field step; CXXRecordDecl* represents a non-virtual base step.
        llvm::SmallVector<const Decl*, 4> fields;

        bool operator<(const PathKey& o) const {
            if (root != o.root) return root < o.root;
            if (fields.size() != o.fields.size()) return fields.size() < o.fields.size();
            for (size_t i = 0; i < fields.size(); ++i) {
                if (fields[i] != o.fields[i]) return fields[i] < o.fields[i];
            }
            return false;
        }

        bool operator==(const PathKey& o) const {
            return root == o.root && fields == o.fields;
        }

        bool has_prefix(const PathKey& prefix) const {
            if (root != prefix.root || fields.size() < prefix.fields.size()) return false;
            for (size_t i = 0; i < prefix.fields.size(); ++i) {
                if (fields[i] != prefix.fields[i]) return false;
            }
            return true;
        }

        bool has_deref() const {
            for (const Decl* d : fields) {
                if (d == nullptr) return true;
            }
            return false;
        }

        bool has_ptr_or_ref_field() const {
            for (const Decl* d : fields) {
                if (const auto* f = dyn_cast_or_null<FieldDecl>(d)) {
                    if (f->getType()->isPointerType() || f->getType()->isReferenceType()) {
                        return true;
                    }
                }
            }
            return false;
        }

        bool is_local_object() const {
            return root != nullptr && root->hasLocalStorage() && !isa<ParmVarDecl>(root) &&
                   !root->getType()->isReferenceType() && !has_deref();
        }
    };

    struct UnionState {
        enum class Kind { Uninitialized, Active, PossiblyUninitialized, Unknown };
        Kind kind = Kind::Uninitialized;
        const FieldDecl* active_field = nullptr;

        static UnionState uninitialized() { return {Kind::Uninitialized, nullptr}; }
        static UnionState active(const FieldDecl* fd) {
            return {Kind::Active, fd ? fd->getCanonicalDecl() : nullptr};
        }
        static UnionState possibly_uninitialized() { return {Kind::PossiblyUninitialized, nullptr}; }
        static UnionState unknown() { return {Kind::Unknown, nullptr}; }

        bool operator==(const UnionState& o) const {
            return kind == o.kind && active_field == o.active_field;
        }
        bool operator!=(const UnionState& o) const { return !(*this == o); }
    };

    static UnionState join_union(const UnionState& a, const UnionState& b) {
        if (a == b) return a;
        if (a.kind == UnionState::Kind::PossiblyUninitialized ||
            b.kind == UnionState::Kind::PossiblyUninitialized ||
            a.kind == UnionState::Kind::Uninitialized ||
            b.kind == UnionState::Kind::Uninitialized) {
            return UnionState::possibly_uninitialized();
        }
        return UnionState::unknown();
    }

    struct FlowState {
        std::map<PathKey, UnionState> unions;
        std::set<PathKey> local_union_keys;
        // MUST-sets (intersected at CFG joins):
        std::map<PathKey, std::set<const CXXRecordDecl*>> proven_derived;
        std::map<PathKey, std::set<const EnumConstantDecl*>> proven_tags;
        std::map<PathKey, std::set<std::string>> proven_guard_names;
        // MUST-aliases (kept only when identical across all incoming paths):
        std::map<const VarDecl*, std::pair<PathKey, const CXXRecordDecl*>> dyn_cast_aliases;
        std::map<const VarDecl*, PathKey> tag_aliases;
        // MAY-set (unioned across CFG joins): local/param VarDecls whose address or
        // non-const reference has escaped and may be mutated through another alias.
        std::set<const VarDecl*> escaped_roots;
        // MAY-set (unioned across CFG joins): local/param VarDecls that have a const
        // reference or pointer alias (promoted into escaped_roots on const-removing casts).
        std::set<const VarDecl*> const_aliased_roots;
        // Transient monotonic counters tracking broad/deref invalidations (not part
        // of the lattice equality/join).
        uint64_t deref_union_inval_epoch = 0;
        uint64_t deref_guard_inval_epoch = 0;

        UnionState lookup_union(const PathKey& key, bool is_known_local) const {
            auto it = unions.find(key);
            if (it != unions.end()) return it->second;
            if (is_known_local || local_union_keys.count(key) != 0) {
                return UnionState::uninitialized();
            }
            return UnionState::unknown();
        }

        void set_union(const PathKey& key, UnionState st) {
            if (key.is_local_object()) local_union_keys.insert(key);
            unions[key] = st;
        }

        static UnionState invalidated_union_state(const UnionState& st) {
            if (st.kind == UnionState::Kind::Uninitialized ||
                st.kind == UnionState::Kind::PossiblyUninitialized) {
                return UnionState::possibly_uninitialized();
            }
            return UnionState::unknown();
        }

        void invalidate_union_prefix(const PathKey& prefix) {
            for (auto& kv : unions) {
                if (kv.first.has_prefix(prefix)) {
                    kv.second = invalidated_union_state(kv.second);
                }
            }
            for (const PathKey& k : local_union_keys) {
                if (k.has_prefix(prefix)) {
                    unions[k] = invalidated_union_state(unions[k]);
                }
            }
        }

        bool is_aliased_key(const PathKey& k) const {
            return k.root == nullptr || k.has_deref() || k.root->getType()->isReferenceType() ||
                   k.has_ptr_or_ref_field() || k.root->hasGlobalStorage() ||
                   escaped_roots.count(k.root) != 0;
        }

        void invalidate_all_deref_unions() {
            ++deref_union_inval_epoch;
            for (auto& kv : unions) {
                if (is_aliased_key(kv.first)) {
                    kv.second = invalidated_union_state(kv.second);
                }
            }
        }

        void invalidate_guards_prefix(const PathKey& prefix) {
            auto erase_matching = [&](auto& map) {
                for (auto it = map.begin(); it != map.end();) {
                    if (it->first.has_prefix(prefix) || prefix.has_prefix(it->first)) {
                        it = map.erase(it);
                    } else {
                        ++it;
                    }
                }
            };
            erase_matching(proven_derived);
            erase_matching(proven_tags);
            erase_matching(proven_guard_names);
            for (auto it = dyn_cast_aliases.begin(); it != dyn_cast_aliases.end();) {
                if (it->second.first.has_prefix(prefix) || prefix.has_prefix(it->second.first)) {
                    it = dyn_cast_aliases.erase(it);
                } else {
                    ++it;
                }
            }
            for (auto it = tag_aliases.begin(); it != tag_aliases.end();) {
                if (it->second.has_prefix(prefix) || prefix.has_prefix(it->second)) {
                    it = tag_aliases.erase(it);
                } else {
                    ++it;
                }
            }
        }

        void invalidate_all_deref_guards() {
            ++deref_guard_inval_epoch;
            auto is_pointee_key = [&](const PathKey& k) {
                return k.root == nullptr || k.has_deref() || k.root->getType()->isPointerType() ||
                       k.root->getType()->isReferenceType() || k.has_ptr_or_ref_field() ||
                       k.root->hasGlobalStorage() || escaped_roots.count(k.root) != 0;
            };
            auto erase_deref = [&](auto& map) {
                for (auto it = map.begin(); it != map.end();) {
                    if (is_pointee_key(it->first)) {
                        it = map.erase(it);
                    } else {
                        ++it;
                    }
                }
            };
            erase_deref(proven_derived);
            erase_deref(proven_tags);
            erase_deref(proven_guard_names);
            for (auto it = dyn_cast_aliases.begin(); it != dyn_cast_aliases.end();) {
                if (is_pointee_key(it->second.first)) {
                    it = dyn_cast_aliases.erase(it);
                } else {
                    ++it;
                }
            }
            for (auto it = tag_aliases.begin(); it != tag_aliases.end();) {
                if (is_pointee_key(it->second)) {
                    it = tag_aliases.erase(it);
                } else {
                    ++it;
                }
            }
        }

        void widen_all() {
            ++deref_union_inval_epoch;
            ++deref_guard_inval_epoch;
            for (auto& kv : unions) {
                kv.second = UnionState::unknown();
            }
            for (const PathKey& k : local_union_keys) {
                unions[k] = UnionState::unknown();
            }
            proven_derived.clear();
            proven_tags.clear();
            proven_guard_names.clear();
            dyn_cast_aliases.clear();
            tag_aliases.clear();
        }

        void invalidate_var_aliases(const VarDecl* vd) {
            if (!vd) return;
            vd = vd->getCanonicalDecl();
            dyn_cast_aliases.erase(vd);
            tag_aliases.erase(vd);
        }

        bool has_guard_for(const PathKey& obj, const CXXRecordDecl* derived) const {
            if (!derived) return false;
            const CXXRecordDecl* target = derived->getCanonicalDecl();
            if (auto it = proven_derived.find(obj); it != proven_derived.end()) {
                for (const CXXRecordDecl* proven : it->second) {
                    if (proven == target ||
                        (proven->hasDefinition() && target->hasDefinition() &&
                         proven->isDerivedFrom(target))) {
                        return true;
                    }
                }
            }
            if (auto it = proven_tags.find(obj); it != proven_tags.end()) {
                for (const EnumConstantDecl* ecd : it->second) {
                    if (enum_matches_class(ecd, target)) return true;
                }
            }
            if (auto it = proven_guard_names.find(obj); it != proven_guard_names.end()) {
                for (const std::string& gname : it->second) {
                    if (guard_name_matches_class(gname, target)) return true;
                }
            }
            return false;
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
        if (name.ends_with("/safecpp/trap.h") || real.ends_with("/safecpp/trap.h")) return false;
        if (checkout.empty()) return true;
        auto runtime = [&](llvm::StringRef path) {
            return path.consume_front(checkout) && path.consume_front("/") &&
                   (path.starts_with("src/runtime/") || path.starts_with("include/rut/runtime/"));
        };
        return runtime(name) || runtime(real);
    }

    void report(SourceRange range, const std::string& reason) {
        const auto& sm = context.getSourceManager();
        const SourceLocation loc = sm.getExpansionLoc(range.getBegin());
        if (!in_scope(loc)) return;
        if (!reported.emplace(loc.getRawEncoding(), reason).second) return;
        warnings.report(context, loc, ("[type] " + reason).c_str(), sm.getExpansionRange(range));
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

    static void collect_type_guards(const Decl* decl, llvm::SmallVectorImpl<std::string>& out) {
        if (!decl) return;
        const llvm::StringRef prefix = "safecpp.type_guard.";
        for (const auto* r : decl->redecls()) {
            for (const auto* attr : r->specific_attrs<AnnotateAttr>()) {
                llvm::StringRef ann = attr->getAnnotation();
                if (ann.consume_front(prefix) && !ann.empty()) {
                    out.push_back(ann.trim().str());
                }
            }
        }
    }

    static bool is_tcb_decl(const Decl* decl) {
        if (!decl) return false;
        if (decl_has_annot_any_redecl(decl, "safecpp.type_confusion_tcb")) return true;
        if (const auto* dc = decl->getDeclContext()) {
            if (const auto* rd = dyn_cast<RecordDecl>(dc)) {
                if (decl_has_annot_any_redecl(rd, "safecpp.type_confusion_tcb")) return true;
            }
        }
        return false;
    }

    static bool is_raw_byte_or_void(QualType type) {
        type = type.getCanonicalType().getUnqualifiedType();
        if (type->isVoidType()) return true;
        if (const auto* bt = type->getAs<BuiltinType>()) {
            switch (bt->getKind()) {
                case BuiltinType::Char_S:
                case BuiltinType::Char_U:
                case BuiltinType::SChar:
                case BuiltinType::UChar:
                    return true;
                default:
                    return false;
            }
        }
        if (const auto* ed = type->getAs<EnumType>()) {
            const auto* decl = ed->getDecl();
            return decl && decl->isInStdNamespace() && decl->getIdentifier() &&
                   decl->getName() == "byte";
        }
        return false;
    }

    static std::string normalize_ident(llvm::StringRef s) {
        std::string out;
        out.reserve(s.size());
        for (char ch : s) {
            if (ch == '_') continue;
            if (ch >= 'A' && ch <= 'Z') {
                out.push_back(static_cast<char>(ch - 'A' + 'a'));
            } else {
                out.push_back(ch);
            }
        }
        return out;
    }

    static bool is_allowed_enum_prefix(llvm::StringRef prefix, const EnumConstantDecl* ecd) {
        const std::string pnorm = normalize_ident(prefix);
        if (pnorm.empty()) return false;
        if (pnorm == "k" || pnorm == "e" || pnorm == "kind" || pnorm == "type" || pnorm == "tag") {
            return true;
        }
        if (const auto* ed = dyn_cast_or_null<EnumDecl>(ecd->getDeclContext())) {
            if (ed->getIdentifier()) {
                const llvm::StringRef ed_name = ed->getName();
                if (pnorm == normalize_ident(ed_name)) return true;
                // Compute camel/snake initials of enum name (e.g. `NodeKind` -> `nk`).
                std::string initials;
                bool take_next = true;
                for (char ch : ed_name) {
                    if (ch == '_') {
                        take_next = true;
                        continue;
                    }
                    if (take_next || (ch >= 'A' && ch <= 'Z')) {
                        const char low =
                            (ch >= 'A' && ch <= 'Z') ? static_cast<char>(ch - 'A' + 'a') : ch;
                        initials.push_back(low);
                        take_next = false;
                    }
                }
                if (!initials.empty() && pnorm == initials) return true;
            }
        }
        return false;
    }

    static bool enum_matches_class(const EnumConstantDecl* ecd, const CXXRecordDecl* cls) {
        if (!ecd || !cls || !ecd->getIdentifier() || !cls->getIdentifier()) return false;
        llvm::StringRef ename = ecd->getName();
        const std::string target = normalize_ident(cls->getName());
        if (target.empty()) return false;
        if (normalize_ident(ename) == target) return true;
        // Strip leading `k` or `e` in conventional enumerators like `kDerived` / `eDerived`.
        if (ename.size() >= 2 && (ename[0] == 'k' || ename[0] == 'e') && ename[1] >= 'A' &&
            ename[1] <= 'Z') {
            if (normalize_ident(ename.drop_front(1)) == target) return true;
        }
        // Only strip conventional prefixes or the owning EnumDecl's name/initials
        // at '_' boundaries (rejects arbitrary prefixes like `OTHER_DERIVED`).
        for (size_t us = ename.find('_'); us != llvm::StringRef::npos; us = ename.find('_', us + 1)) {
            if (us + 1 >= ename.size()) break;
            const llvm::StringRef prefix = ename.take_front(us);
            const llvm::StringRef rest = ename.drop_front(us + 1);
            if (is_allowed_enum_prefix(prefix, ecd) && normalize_ident(rest) == target) {
                return true;
            }
        }
        return false;
    }

    static bool guard_name_matches_class(const std::string& guard, const CXXRecordDecl* cls) {
        if (!cls || guard.empty()) return false;
        llvm::StringRef g(guard);
        if (g.contains("::")) {
            const std::string qname = cls->getQualifiedNameAsString();
            return g == qname || llvm::StringRef(qname).ends_with(("::" + g).str());
        }
        return cls->getIdentifier() && cls->getName() == g;
    }

    static bool is_recognized_tag_name(llvm::StringRef name) {
        std::string low = name.lower();
        if (low.size() > 1 && low.back() == '_') low.pop_back();
        if (low == "kind" || low == "type" || low == "tag" || low == "type_id" ||
            low == "kind_id" || low == "get_kind" || low == "get_type" || low == "get_tag" ||
            low == "getkind" || low == "gettype" || low == "gettag") {
            return true;
        }
        llvm::StringRef r(low);
        return r.ends_with("_kind") || r.ends_with("_type") || r.ends_with("_tag") ||
               r.ends_with("kind") || r.ends_with("tag");
    }

    static bool is_tag_field_or_getter(const ValueDecl* decl, QualType val_type) {
        if (!decl) return false;
        if (decl_has_annot_any_redecl(decl, "safecpp.type_tag")) return true;
        if (!val_type.getCanonicalType()->isEnumeralType()) return false;
        return decl->getIdentifier() && is_recognized_tag_name(decl->getName());
    }

    static const Expr* strip_trivial(const Expr* e) {
        while (e) {
            e = e->IgnoreParens();
            if (const auto* ec = dyn_cast<ExprWithCleanups>(e)) {
                e = ec->getSubExpr();
                continue;
            }
            if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
                continue;
            }
            if (const auto* ce = dyn_cast<ConstantExpr>(e)) {
                e = ce->getSubExpr();
                continue;
            }
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
                const auto ck = ice->getCastKind();
                if (ck == CK_NoOp || ck == CK_LValueToRValue || ck == CK_DerivedToBase ||
                    ck == CK_UncheckedDerivedToBase || ck == CK_IntegralCast ||
                    ck == CK_IntegralToBoolean || ck == CK_PointerToBoolean ||
                    ck == CK_NullToPointer || ck == CK_UserDefinedConversion ||
                    ck == CK_ConstructorConversion) {
                    e = ice->getSubExpr();
                    continue;
                }
            }
            break;
        }
        return e;
    }

    static bool is_null_ptr_literal(const Expr* e) {
        if (!e) return false;
        e = strip_trivial(e);
        if (isa<CXXNullPtrLiteralExpr>(e) || isa<GNUNullExpr>(e)) return true;
        if (const auto* il = dyn_cast<IntegerLiteral>(e)) {
            return il->getValue() == 0;
        }
        return false;
    }

    static bool eval_bool_literal(const Expr* e, bool& out) {
        if (!e) return false;
        e = e->IgnoreParenImpCasts();
        if (const auto* bl = dyn_cast<CXXBoolLiteralExpr>(e)) {
            out = bl->getValue();
            return true;
        }
        return false;
    }

    static bool extract_enum_const(const Expr* e, const EnumConstantDecl*& out) {
        if (!e) return false;
        e = strip_trivial(e);
        if (const auto* dre = dyn_cast<DeclRefExpr>(e)) {
            if (const auto* ecd = dyn_cast<EnumConstantDecl>(dre->getDecl())) {
                out = ecd->getCanonicalDecl();
                return true;
            }
        }
        return false;
    }

    // Extracts a PathKey for a variable, `this`, or member path (including `->` derefs).
    static const FieldDecl* resolve_data_member_ptr_field(const Expr* e) {
        for (unsigned depth = 0; e && depth < 16; ++depth) {
            e = strip_trivial(e);
            if (const auto* ice = dyn_cast_or_null<ImplicitCastExpr>(e)) {
                const auto ck = ice->getCastKind();
                if (ck == CK_NoOp || ck == CK_LValueToRValue ||
                    ck == CK_DerivedToBaseMemberPointer || ck == CK_BaseToDerivedMemberPointer) {
                    e = ice->getSubExpr();
                    continue;
                }
            }
            if (const auto* ec = dyn_cast_or_null<ExplicitCastExpr>(e)) {
                const auto ck = ec->getCastKind();
                if (ck == CK_NoOp || ck == CK_DerivedToBaseMemberPointer ||
                    ck == CK_BaseToDerivedMemberPointer) {
                    e = ec->getSubExpr();
                    continue;
                }
            }
            if (const auto* uo = dyn_cast_or_null<UnaryOperator>(e);
                uo && uo->getOpcode() == UO_AddrOf) {
                if (const auto* dre =
                        dyn_cast_or_null<DeclRefExpr>(strip_trivial(uo->getSubExpr()))) {
                    if (const auto* fd = dyn_cast<FieldDecl>(dre->getDecl())) {
                        return fd->getCanonicalDecl();
                    }
                }
                return nullptr;
            }
            if (const auto* dre = dyn_cast_or_null<DeclRefExpr>(e)) {
                if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                    const QualType vt = vd->getType().getNonReferenceType();
                    if (vt.isConstQualified() && vd->hasInit() &&
                        (vt->isMemberPointerType() || vd->getType()->isReferenceType())) {
                        e = vd->getInit();
                        continue;
                    }
                }
            }
            break;
        }
        return nullptr;
    }

    static bool extract_path_key(const Expr* expr, PathKey& out) {
        out = PathKey{};
        llvm::SmallVector<const Decl*, 6> rev;
        const Expr* cur = expr;
        unsigned binding_depth = 0;
        while (cur) {
            cur = cur->IgnoreParens();
            if (const auto* ec = dyn_cast<ExprWithCleanups>(cur)) {
                cur = ec->getSubExpr();
                continue;
            }
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(cur)) {
                const auto ck = ice->getCastKind();
                if (ck == CK_NoOp || ck == CK_LValueToRValue) {
                    cur = ice->getSubExpr();
                    continue;
                }
                if (ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase) {
                    llvm::SmallVector<const CXXRecordDecl*, 4> path_rds;
                    for (const CXXBaseSpecifier* bs : ice->path()) {
                        if (!bs || bs->isVirtual()) return false;
                        const auto* brd = bs->getType().getCanonicalType()->getAsCXXRecordDecl();
                        if (!brd) return false;
                        path_rds.push_back(brd->getCanonicalDecl());
                    }
                    for (auto it = path_rds.rbegin(); it != path_rds.rend(); ++it) {
                        rev.push_back(*it);
                    }
                    cur = ice->getSubExpr();
                    continue;
                }
            }
            if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
                if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl())) {
                    if (bd->getBinding() && binding_depth++ < 8) {
                        cur = bd->getBinding();
                        continue;
                    }
                    return false;
                }
                if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                    out.root = vd->getCanonicalDecl();
                    out.fields.assign(rev.rbegin(), rev.rend());
                    return true;
                }
                return false;
            }
            if (isa<CXXThisExpr>(cur)) {
                out.root = nullptr;
                out.fields.assign(rev.rbegin(), rev.rend());
                return true;
            }
            if (const auto* me = dyn_cast<MemberExpr>(cur)) {
                const ValueDecl* md = me->getMemberDecl();
                if (const auto* ifd = dyn_cast<IndirectFieldDecl>(md)) {
                    llvm::SmallVector<const FieldDecl*, 4> chain;
                    for (const NamedDecl* nd : ifd->chain()) {
                        if (const auto* fd = dyn_cast<FieldDecl>(nd)) {
                            chain.push_back(fd->getCanonicalDecl());
                        } else {
                            return false;
                        }
                    }
                    for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
                        rev.push_back(*it);
                    }
                } else if (const auto* fd = dyn_cast<FieldDecl>(md)) {
                    rev.push_back(fd->getCanonicalDecl());
                } else {
                    return false;
                }
                if (me->isArrow() && !isa<CXXThisExpr>(me->getBase()->IgnoreParenImpCasts())) {
                    rev.push_back(nullptr);
                }
                cur = me->getBase();
                continue;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(cur);
                bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
                if (bo->getType()->isSpecificBuiltinType(BuiltinType::BoundMember)) return false;
                const FieldDecl* fd = resolve_data_member_ptr_field(bo->getRHS());
                if (!fd) return false;
                rev.push_back(fd);
                if (bo->getOpcode() == BO_PtrMemI &&
                    !isa<CXXThisExpr>(bo->getLHS()->IgnoreParenImpCasts())) {
                    rev.push_back(nullptr);
                }
                cur = bo->getLHS();
                continue;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(cur); uo && uo->getOpcode() == UO_Deref) {
                if (const auto* address = dyn_cast<UnaryOperator>(strip_trivial(uo->getSubExpr()));
                    address && address->getOpcode() == UO_AddrOf) {
                    cur = address->getSubExpr();
                    continue;
                }
                if (!isa<CXXThisExpr>(uo->getSubExpr()->IgnoreParenImpCasts())) {
                    rev.push_back(nullptr);
                }
                cur = uo->getSubExpr();
                continue;
            }
            return false;
        }
        return false;
    }

    static const Expr* strip_derived_to_base(const Expr* expr) {
        while (expr) {
            expr = strip_trivial(expr);
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(expr)) {
                const auto ck = ice->getCastKind();
                if (ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase) {
                    expr = ice->getSubExpr();
                    continue;
                }
            }
            break;
        }
        return expr;
    }

    static QualType resolve_underlying_integral(QualType ty) {
        if (ty.isNull()) return QualType{};
        ty = ty.getCanonicalType().getUnqualifiedType();
        if (const auto* et = ty->getAs<EnumType>()) {
            const EnumDecl* ed = et->getDecl();
            if (!ed || !ed->isComplete()) return QualType{};
            ty = ed->getIntegerType();
            if (ty.isNull()) return QualType{};
            ty = ty.getCanonicalType().getUnqualifiedType();
        }
        return ty;
    }

    static bool is_value_preserving_integral_cast(const ASTContext& ctx,
                                                  QualType src_ty,
                                                  QualType dst_ty) {
        src_ty = resolve_underlying_integral(src_ty);
        dst_ty = resolve_underlying_integral(dst_ty);
        if (src_ty.isNull() || dst_ty.isNull()) return false;
        if (ctx.hasSameUnqualifiedType(src_ty, dst_ty)) return true;
        if (!src_ty->isIntegralType(ctx) || !dst_ty->isIntegralType(ctx)) return false;
        if (dst_ty->isBooleanType()) return false;
        const uint64_t src_bits = ctx.getTypeSize(src_ty);
        const uint64_t dst_bits = ctx.getTypeSize(dst_ty);
        const bool src_signed = src_ty->isSignedIntegerType();
        const bool dst_signed = dst_ty->isSignedIntegerType();
        if (src_signed == dst_signed) return dst_bits >= src_bits;
        return !src_signed && dst_signed && dst_bits > src_bits;
    }

    static bool fits_in_integral_type(const ASTContext& ctx,
                                      const llvm::APSInt& val,
                                      QualType ty) {
        ty = resolve_underlying_integral(ty);
        if (ty.isNull() || !ty->isIntegralType(ctx)) return false;
        const uint64_t bits = ctx.getTypeSize(ty);
        if (ty->isBooleanType()) return val == 0 || val == 1;
        if (ty->isSignedIntegerType()) {
            return val.isNegative() ? (val.getSignificantBits() <= bits)
                                    : (val.getActiveBits() < bits);
        }
        return !val.isNegative() && val.getActiveBits() <= bits;
    }

    static const Expr* strip_tag_expr(const Expr* e,
                                      const ASTContext& ctx,
                                      const EnumConstantDecl* cmp_enum = nullptr) {
        while (e) {
            e = e->IgnoreParens();
            if (const auto* ec = dyn_cast<ExprWithCleanups>(e)) {
                e = ec->getSubExpr();
                continue;
            }
            if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(e)) {
                e = mte->getSubExpr();
                continue;
            }
            if (const auto* ce = dyn_cast<ConstantExpr>(e)) {
                e = ce->getSubExpr();
                continue;
            }
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
                const auto ck = ice->getCastKind();
                if (ck == CK_NoOp || ck == CK_LValueToRValue || ck == CK_DerivedToBase ||
                    ck == CK_UncheckedDerivedToBase) {
                    e = ice->getSubExpr();
                    continue;
                }
                if (ck == CK_IntegralCast && ice->getSubExpr()) {
                    const QualType src_ty = ice->getSubExpr()->getType();
                    const QualType dst_ty = ice->getType();
                    if (is_value_preserving_integral_cast(ctx, src_ty, dst_ty)) {
                        e = ice->getSubExpr();
                        continue;
                    }
                    if (cmp_enum) {
                        const QualType sr = resolve_underlying_integral(src_ty);
                        const QualType dr = resolve_underlying_integral(dst_ty);
                        if (!sr.isNull() && !dr.isNull() && sr->isIntegralType(ctx) &&
                            dr->isIntegralType(ctx) && !sr->isBooleanType() &&
                            !dr->isBooleanType() &&
                            ctx.getTypeSize(sr) == ctx.getTypeSize(dr) &&
                            fits_in_integral_type(ctx, cmp_enum->getInitVal(), sr)) {
                            e = ice->getSubExpr();
                            continue;
                        }
                    }
                }
            }
            break;
        }
        return e;
    }

    // Extracts the guard object PathKey from a tag expression like `base->kind`,
    // `base.kind`, `base->get_kind()`, or a local tag alias `k` initialized from `base->kind`.
    static bool extract_tag_object(const Expr* expr,
                                   const FlowState& state,
                                   const ASTContext& ctx,
                                   PathKey& out,
                                   const EnumConstantDecl* cmp_enum = nullptr) {
        if (!expr) return false;
        expr = strip_tag_expr(expr, ctx, cmp_enum);
        for (unsigned bd_depth = 0; expr && bd_depth < 8; ++bd_depth) {
            if (const auto* dre = dyn_cast<DeclRefExpr>(expr)) {
                if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl());
                    bd && bd->getBinding()) {
                    expr = strip_tag_expr(bd->getBinding(), ctx, cmp_enum);
                    continue;
                }
            }
            break;
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(expr)) {
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                auto it = state.tag_aliases.find(vd->getCanonicalDecl());
                if (it != state.tag_aliases.end()) {
                    out = it->second;
                    return true;
                }
            }
            return false;
        }
        if (const auto* mcall = dyn_cast<CXXMemberCallExpr>(expr)) {
            const CXXMethodDecl* md = mcall->getMethodDecl();
            if (!md || mcall->getNumArgs() != 0) return false;
            if (!is_tag_field_or_getter(md, mcall->getType())) return false;
            return extract_path_key(strip_derived_to_base(mcall->getImplicitObjectArgument()), out);
        }
        if (const auto* me = dyn_cast<MemberExpr>(expr)) {
            const ValueDecl* md = me->getMemberDecl();
            if (!is_tag_field_or_getter(md, me->getType())) return false;
            return extract_path_key(strip_derived_to_base(me->getBase()), out);
        }
        return false;
    }

    struct AccessStep {
        const FieldDecl* field = nullptr;
        bool is_deref = false;
        bool is_array_elem = false;
        const CXXRecordDecl* base_cls = nullptr;

        const Decl* as_key_decl() const {
            if (is_deref) return nullptr;
            if (base_cls) return base_cls;
            return field;
        }
    };

    struct UnionAccessChain {
        bool has_root = false;
        const VarDecl* root = nullptr;  // nullptr if rooted at `this`
        bool is_this_root = false;
        const MaterializeTemporaryExpr* temporary = nullptr;
        llvm::SmallVector<AccessStep, 6> steps;
    };

    static UnionAccessChain extract_union_chain(const Expr* expr) {
        UnionAccessChain result;
        llvm::SmallVector<AccessStep, 6> rev;
        const Expr* cur = expr;
        unsigned binding_depth = 0;
        while (cur) {
            cur = cur->IgnoreParens();
            if (const auto* ec = dyn_cast<ExprWithCleanups>(cur)) {
                cur = ec->getSubExpr();
                continue;
            }
            if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(cur)) {
                result.temporary = mte;
                break;
            }
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(cur)) {
                const auto ck = ice->getCastKind();
                if (ck == CK_NoOp || ck == CK_LValueToRValue || ck == CK_ArrayToPointerDecay) {
                    cur = ice->getSubExpr();
                    continue;
                }
                if (ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase) {
                    llvm::SmallVector<const CXXRecordDecl*, 4> path_rds;
                    bool has_virtual = false;
                    for (const CXXBaseSpecifier* bs : ice->path()) {
                        if (!bs || bs->isVirtual()) {
                            has_virtual = true;
                            break;
                        }
                        const auto* brd = bs->getType().getCanonicalType()->getAsCXXRecordDecl();
                        if (!brd) {
                            has_virtual = true;
                            break;
                        }
                        path_rds.push_back(brd->getCanonicalDecl());
                    }
                    if (has_virtual) break;
                    for (auto it = path_rds.rbegin(); it != path_rds.rend(); ++it) {
                        rev.push_back({nullptr, false, false, *it});
                    }
                    cur = ice->getSubExpr();
                    continue;
                }
            }
            if (const auto* ec = dyn_cast<ExplicitCastExpr>(cur)) {
                const QualType dst_w = ec->getTypeAsWritten().getCanonicalType();
                if (dst_w->isReferenceType()) {
                    const QualType dst_pt =
                        dst_w->getPointeeType().getCanonicalType().getUnqualifiedType();
                    const QualType src_pt =
                        ec->getSubExpr()->getType().getNonReferenceType().getCanonicalType()
                            .getUnqualifiedType();
                    if (dst_pt == src_pt) {
                        cur = ec->getSubExpr();
                        continue;
                    }
                }
            }
            if (const auto* call = dyn_cast<CallExpr>(cur)) {
                if (is_std_ref_passthrough_call(call)) {
                    cur = call->getArg(0);
                    continue;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(cur);
                bo && bo->getOpcode() == BO_Comma) {
                cur = bo->getRHS();
                continue;
            }
            if (const auto* ase = dyn_cast<ArraySubscriptExpr>(cur)) {
                rev.push_back({nullptr, false, true});
                cur = ase->getBase();
                continue;
            }
            if (const auto* me = dyn_cast<MemberExpr>(cur)) {
                const ValueDecl* md = me->getMemberDecl();
                if (const auto* ifd = dyn_cast<IndirectFieldDecl>(md)) {
                    llvm::SmallVector<const FieldDecl*, 4> chain;
                    for (const NamedDecl* nd : ifd->chain()) {
                        if (const auto* fd = dyn_cast<FieldDecl>(nd)) {
                            chain.push_back(fd->getCanonicalDecl());
                        } else {
                            return UnionAccessChain{};
                        }
                    }
                    for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
                        rev.push_back({*it, false, false});
                    }
                } else if (const auto* fd = dyn_cast<FieldDecl>(md)) {
                    rev.push_back({fd->getCanonicalDecl(), false, false});
                } else {
                    break;
                }
                if (me->isArrow() && !isa<CXXThisExpr>(me->getBase()->IgnoreParenImpCasts())) {
                    rev.push_back({nullptr, true, false});
                }
                cur = me->getBase();
                continue;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(cur);
                bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
                if (bo->getType()->isSpecificBuiltinType(BuiltinType::BoundMember)) break;
                const FieldDecl* fd = resolve_data_member_ptr_field(bo->getRHS());
                if (!fd) break;
                rev.push_back({fd, false, false});
                if (bo->getOpcode() == BO_PtrMemI &&
                    !isa<CXXThisExpr>(bo->getLHS()->IgnoreParenImpCasts())) {
                    rev.push_back({nullptr, true, false});
                }
                cur = bo->getLHS();
                continue;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(cur); uo && uo->getOpcode() == UO_Deref) {
                if (const auto* address = dyn_cast<UnaryOperator>(strip_trivial(uo->getSubExpr()));
                    address && address->getOpcode() == UO_AddrOf) {
                    cur = address->getSubExpr();
                    continue;
                }
                if (!isa<CXXThisExpr>(uo->getSubExpr()->IgnoreParenImpCasts())) {
                    rev.push_back({nullptr, true, false});
                }
                cur = uo->getSubExpr();
                continue;
            }
            if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
                if (const auto* bd = dyn_cast<BindingDecl>(dre->getDecl())) {
                    if (bd->getBinding() && binding_depth++ < 8) {
                        cur = bd->getBinding();
                        continue;
                    }
                    break;
                }
                if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                    result.has_root = true;
                    result.root = vd->getCanonicalDecl();
                }
                break;
            }
            if (isa<CXXThisExpr>(cur)) {
                result.has_root = true;
                result.is_this_root = true;
                break;
            }
            break;
        }
        result.steps.assign(rev.rbegin(), rev.rend());
        return result;
    }

    static bool chain_has_union_member(const UnionAccessChain& chain) {
        for (const AccessStep& st : chain.steps) {
            if (st.field && st.field->getParent() && st.field->getParent()->isUnion()) return true;
        }
        return false;
    }

    static bool record_is_standard_layout_struct(const RecordDecl* rd) {
        if (!rd || rd->isUnion() || !rd->isCompleteDefinition()) return false;
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            return cxx->isStandardLayout();
        }
        return true;
    }

    // Collect non-static data members in layout order (handles standard-layout
    // classes with at most one base class containing data members). Returns
    // false if any record is incomplete, has a virtual base, or exceeds depth.
    static bool collect_layout_fields(const RecordDecl* rd,
                                      llvm::SmallVectorImpl<const FieldDecl*>& out,
                                      unsigned depth = 0) {
        if (!rd || depth > 16) return false;
        rd = rd->getDefinition();
        if (!rd || !rd->isCompleteDefinition()) return false;
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (base.isVirtual()) return false;
                const auto* brd = base.getType().getCanonicalType()->getAsRecordDecl();
                if (!brd || !collect_layout_fields(brd, out, depth + 1)) return false;
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            out.push_back(fd->getCanonicalDecl());
        }
        return true;
    }

    unsigned bit_width(const FieldDecl* fd) const {
#if LLVM_VERSION_MAJOR >= 20
        return fd->getBitWidthValue();
#else
        return fd->getBitWidthValue(context);
#endif
    }

    static bool is_unnamed_bitfield(const FieldDecl* fd) {
        return fd->isBitField() && !fd->getDeclName();
    }

    bool fields_compatible_in_cis(const FieldDecl* fa, const FieldDecl* fb, unsigned depth) const {
        if (!fa || !fb || depth > 16) return false;
        if (fa->isBitField() != fb->isBitField()) return false;
        if (is_unnamed_bitfield(fa) != is_unnamed_bitfield(fb)) return false;
        if (fa->isBitField() && bit_width(fa) != bit_width(fb)) return false;
        if (fa->hasAttr<NoUniqueAddressAttr>() || fb->hasAttr<NoUniqueAddressAttr>()) return false;
        if (context.getFieldOffset(fa) != context.getFieldOffset(fb)) return false;
        if (context.getDeclAlign(fa) != context.getDeclAlign(fb)) return false;
        return types_layout_compatible(fa->getType(), fb->getType(), depth + 1);
    }

    bool types_layout_compatible(QualType ta, QualType tb, unsigned depth) const {
        if (depth > 16) return false;
        ta = ta.getCanonicalType().getUnqualifiedType();
        tb = tb.getCanonicalType().getUnqualifiedType();
        if (context.hasSameUnqualifiedType(ta, tb)) return true;
        if (const auto* ea = ta->getAs<EnumType>()) {
            if (const auto* eb = tb->getAs<EnumType>()) {
                const EnumDecl* da = ea->getDecl();
                const EnumDecl* db = eb->getDecl();
                if (!da || !db) return false;
                if ((!da->isComplete() && !da->isFixed()) ||
                    (!db->isComplete() && !db->isFixed())) {
                    return false;
                }
                const QualType ua = da->getIntegerType();
                const QualType ub = db->getIntegerType();
                return !ua.isNull() && !ub.isNull() && context.hasSameUnqualifiedType(ua, ub);
            }
            return false;
        }
        const RecordDecl* ra = ta->getAsRecordDecl();
        const RecordDecl* rb = tb->getAsRecordDecl();
        if (!ra || !rb) return false;
        if (record_is_standard_layout_union(ra) && record_is_standard_layout_union(rb)) {
            if (context.getTypeAlign(ta) != context.getTypeAlign(tb)) return false;
            llvm::SmallVector<const FieldDecl*, 8> fa, fb;
            if (!collect_layout_fields(ra, fa) || !collect_layout_fields(rb, fb)) {
                return false;
            }
            if (fa.size() != fb.size()) return false;
            llvm::SmallVector<bool, 8> used(fb.size(), false);
            for (const FieldDecl* a : fa) {
                bool matched = false;
                for (size_t j = 0; j < fb.size(); ++j) {
                    if (used[j]) continue;
                    if (fields_compatible_in_cis(a, fb[j], depth + 1)) {
                        used[j] = true;
                        matched = true;
                        break;
                    }
                }
                if (!matched) return false;
            }
            return true;
        }
        if (!record_is_standard_layout_struct(ra) || !record_is_standard_layout_struct(rb)) {
            return false;
        }
        if (context.getTypeAlign(ta) != context.getTypeAlign(tb)) return false;
        llvm::SmallVector<const FieldDecl*, 8> fa, fb;
        if (!collect_layout_fields(ra, fa) || !collect_layout_fields(rb, fb)) {
            return false;
        }
        if (fa.size() != fb.size()) return false;
        for (size_t i = 0; i < fa.size(); ++i) {
            if (!fields_compatible_in_cis(fa[i], fb[i], depth + 1)) return false;
        }
        return true;
    }

    struct CisSubpathInfo {
        llvm::SmallVector<const FieldDecl*, 4> subpath;
        bool subpath_ok = true;
        bool stopped_at_deref = false;
    };

    static CisSubpathInfo analyze_cis_subpath(const UnionAccessChain& chain, size_t union_idx) {
        CisSubpathInfo info;
        QualType cur_ty;
        for (size_t j = union_idx + 1; j < chain.steps.size(); ++j) {
            if (chain.steps[j].is_deref) {
                info.stopped_at_deref = true;
                break;
            }
            if (chain.steps[j].is_array_elem) {
                if (cur_ty.isNull()) {
                    // Bare union array member (`union U { int a[2]; float b[2]; }; u.b[0]`).
                    info.subpath_ok = false;
                    break;
                }
                if (cur_ty->isPointerType()) {
                    info.stopped_at_deref = true;
                    break;
                }
                if (const auto* cat = dyn_cast<ConstantArrayType>(cur_ty.getTypePtr())) {
                    cur_ty = cat->getElementType().getCanonicalType();
                    // Allow remaining subscripts on constant arrays and non-union member
                    // accesses within the compatible element type; stop at a pointer deref
                    // or inner union step (checked separately by the caller's outer loop).
                    for (size_t k = j + 1; k < chain.steps.size(); ++k) {
                        if (chain.steps[k].is_deref) {
                            info.stopped_at_deref = true;
                            break;
                        }
                        if (chain.steps[k].is_array_elem) {
                            if (cur_ty->isPointerType()) {
                                info.stopped_at_deref = true;
                                break;
                            }
                            if (const auto* inner_cat =
                                    dyn_cast<ConstantArrayType>(cur_ty.getTypePtr())) {
                                cur_ty = inner_cat->getElementType().getCanonicalType();
                                continue;
                            }
                            info.subpath_ok = false;
                            break;
                        }
                        if (chain.steps[k].base_cls != nullptr || !chain.steps[k].field) {
                            info.subpath_ok = false;
                            break;
                        }
                        const RecordDecl* parent_rd = chain.steps[k].field->getParent();
                        if (parent_rd && parent_rd->isUnion()) {
                            break;
                        }
                        cur_ty = chain.steps[k].field->getType().getCanonicalType();
                    }
                    break;
                }
                info.subpath_ok = false;
                break;
            }
            if (chain.steps[j].base_cls != nullptr || !chain.steps[j].field) {
                info.subpath_ok = false;
                break;
            }
            info.subpath.push_back(chain.steps[j].field);
            cur_ty = chain.steps[j].field->getType().getCanonicalType();
        }
        return info;
    }

    static bool has_const_indirection(QualType ty, unsigned depth = 0) {
        for (; depth < 16; ++depth) {
            ty = ty.getCanonicalType();
            if (const auto* pt = dyn_cast<PointerType>(ty.getTypePtr())) {
                ty = pt->getPointeeType();
            } else if (const auto* mpt = dyn_cast<MemberPointerType>(ty.getTypePtr())) {
                ty = mpt->getPointeeType();
            } else if (const auto* at = dyn_cast<ArrayType>(ty.getTypePtr())) {
                ty = at->getElementType();
            } else {
                return false;
            }
            if (ty.isConstQualified()) return true;
        }
        return false;
    }

    static bool cast_removes_const(QualType dst_ty, const Expr* sub) {
        if (!sub) return false;
        QualType src_ty = sub->getType().getCanonicalType();
        dst_ty = dst_ty.getCanonicalType();
        if (dst_ty->isReferenceType()) {
            dst_ty = dst_ty.getNonReferenceType().getCanonicalType();
            src_ty = src_ty.getNonReferenceType().getCanonicalType();
            if (src_ty.isConstQualified() && !dst_ty.isConstQualified()) return true;
        } else {
            src_ty = src_ty.getNonReferenceType().getCanonicalType();
        }
        for (unsigned depth = 0; depth < 16; ++depth) {
            const bool dst_is_ptr = dst_ty->isPointerType();
            const bool src_is_ptr = src_ty->isPointerType();
            if (dst_is_ptr && src_is_ptr) {
                dst_ty = dst_ty->getPointeeType().getCanonicalType();
                src_ty = src_ty->getPointeeType().getCanonicalType();
                if (src_ty.isConstQualified() && !dst_ty.isConstQualified()) return true;
                continue;
            }
            const bool dst_is_mptr = dst_ty->isMemberPointerType();
            const bool src_is_mptr = src_ty->isMemberPointerType();
            if (dst_is_mptr && src_is_mptr) {
                dst_ty = dst_ty->getPointeeType().getCanonicalType();
                src_ty = src_ty->getPointeeType().getCanonicalType();
                if (src_ty.isConstQualified() && !dst_ty.isConstQualified()) return true;
                continue;
            }
            const bool dst_is_arr = dst_ty->isArrayType();
            const bool src_is_arr = src_ty->isArrayType();
            if (dst_is_arr && src_is_arr) {
                dst_ty = dst_ty->getAsArrayTypeUnsafe()->getElementType().getCanonicalType();
                src_ty = src_ty->getAsArrayTypeUnsafe()->getElementType().getCanonicalType();
                if (src_ty.isConstQualified() && !dst_ty.isConstQualified()) return true;
                continue;
            }
            if (src_is_arr && dst_is_ptr) {
                dst_ty = dst_ty->getPointeeType().getCanonicalType();
                src_ty = src_ty->getAsArrayTypeUnsafe()->getElementType().getCanonicalType();
                if (src_ty.isConstQualified() && !dst_ty.isConstQualified()) return true;
                continue;
            }
            // Catch depth-collapsing casts (e.g., `(void*)const_u_pp`,
            // `(RawPair*)const_u_pp`, or `(uintptr_t)pp`) while ignoring
            // `(void)p`, `(bool)p`, and `(const void*)const_u_pp`.
            const bool dst_can_drop_const =
                depth > 0
                    ? true
                    : (dst_is_ptr || dst_is_mptr ||
                       (dst_ty->isIntegralOrEnumerationType() && !dst_ty->isBooleanType()));
            if (dst_can_drop_const && !dst_ty.isConstQualified() &&
                has_const_indirection(src_ty, depth)) {
                return true;
            }
            break;
        }
        return false;
    }

    static bool expr_contains_cxx_this(const Stmt* s) {
        if (!s) return false;
        if (isa<CXXThisExpr>(s)) return true;
        if (isa<CXXDefaultInitExpr>(s)) return false;
        for (const Stmt* child : s->children()) {
            if (expr_contains_cxx_this(child)) return true;
        }
        return false;
    }

    static bool expr_may_mutate_this(const Stmt* s) {
        if (!s) return false;
        if (isa<CallExpr>(s) || isa<CXXNewExpr>(s) || isa<CXXDeleteExpr>(s) ||
            isa<CXXThrowExpr>(s) || isa<AsmStmt>(s) || isa<LambdaExpr>(s) ||
            isa<CompoundAssignOperator>(s) || isa<BuiltinBitCastExpr>(s)) {
            return true;
        }
        if (const auto* ec = dyn_cast<ExplicitCastExpr>(s)) {
            if (cast_removes_const(ec->getTypeAsWritten(), ec->getSubExpr())) return true;
            const CastKind ck = ec->getCastKind();
            if ((ck == CK_PointerToIntegral && !ec->getType()->isBooleanType()) ||
                ck == CK_BitCast || ck == CK_LValueBitCast) {
                return true;
            }
        }
        if (const auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (!cd || !cd->isTrivial()) return true;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(s); bo && bo->isAssignmentOp()) {
            return true;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(s)) {
            const auto op = uo->getOpcode();
            if (op == UO_PreInc || op == UO_PostInc || op == UO_PreDec || op == UO_PostDec) {
                return true;
            }
            if (op == UO_AddrOf && uo->getType()->isPointerType()) {
                const QualType pt = uo->getType()->getPointeeType();
                if (!pt.isConstQualified() || type_exposes_mutable_union(pt)) return true;
            }
        }
        if (isa<CXXDefaultInitExpr>(s)) return false;
        for (const Stmt* child : s->children()) {
            if (expr_may_mutate_this(child)) return true;
        }
        return false;
    }

    static bool record_is_standard_layout_union(const RecordDecl* union_rd) {
        if (!union_rd || !union_rd->isUnion() || !union_rd->isCompleteDefinition()) return false;
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(union_rd)) {
            return cxx->isStandardLayout();
        }
        return true;
    }

    // Checks C++ [class.mem.general] standard-layout common initial sequence up to `subpath`.
    bool is_valid_cis_access(const FieldDecl* active_field,
                             const FieldDecl* read_field,
                             llvm::ArrayRef<const FieldDecl*> subpath,
                             unsigned depth = 0) const {
        if (!active_field || !read_field || subpath.empty() || depth > 16) return false;
        const QualType ta = active_field->getType().getCanonicalType();
        const QualType tb = read_field->getType().getCanonicalType();
        const RecordDecl* ra = ta->getAsRecordDecl();
        const RecordDecl* rb = tb->getAsRecordDecl();
        if (!record_is_standard_layout_struct(ra) || !record_is_standard_layout_struct(rb)) {
            return false;
        }
        llvm::SmallVector<const FieldDecl*, 8> fa, fb;
        if (!collect_layout_fields(ra, fa) || !collect_layout_fields(rb, fb)) {
            return false;
        }
        const FieldDecl* target = subpath.front()->getCanonicalDecl();
        const size_t n = std::min(fa.size(), fb.size());
        for (size_t i = 0; i < n; ++i) {
            const bool is_target = !is_unnamed_bitfield(fb[i]) && (fb[i] == target);
            if (!is_target) {
                if (!fields_compatible_in_cis(fa[i], fb[i], depth + 1)) return false;
                continue;
            }
            if (fa[i]->isBitField() != fb[i]->isBitField()) return false;
            if (is_unnamed_bitfield(fa[i]) != is_unnamed_bitfield(fb[i])) return false;
            if (fa[i]->isBitField() && bit_width(fa[i]) != bit_width(fb[i])) return false;
            if (fa[i]->hasAttr<NoUniqueAddressAttr>() || fb[i]->hasAttr<NoUniqueAddressAttr>()) {
                return false;
            }
            if (context.getFieldOffset(fa[i]) != context.getFieldOffset(fb[i])) return false;
            if (context.getDeclAlign(fa[i]) != context.getDeclAlign(fb[i])) return false;
            if (subpath.size() == 1) {
                return types_layout_compatible(fa[i]->getType(), fb[i]->getType(), depth + 1);
            }
            return types_layout_compatible(fa[i]->getType(), fb[i]->getType(), depth + 1);
        }
        return false;
    }

    bool is_universal_cis_access(const RecordDecl* union_rd,
                                 const FieldDecl* read_field,
                                 llvm::ArrayRef<const FieldDecl*> subpath) const {
        if (!record_is_standard_layout_union(union_rd) || subpath.empty()) {
            return false;
        }
        unsigned count = 0;
        for (const FieldDecl* fd : union_rd->fields()) {
            if (is_unnamed_bitfield(fd)) continue;
            ++count;
            if (fd->getCanonicalDecl() == read_field->getCanonicalDecl()) continue;
            if (!is_valid_cis_access(fd, read_field, subpath)) return false;
        }
        return count > 0;
    }

    static const FieldDecl* default_union_active_field(const RecordDecl* union_rd, bool value_init) {
        if (!union_rd || !union_rd->isUnion() || !union_rd->isCompleteDefinition()) return nullptr;
        const FieldDecl* first = nullptr;
        for (const FieldDecl* fd : union_rd->fields()) {
            if (is_unnamed_bitfield(fd)) continue;
            if (!first) first = fd->getCanonicalDecl();
            if (fd->hasInClassInitializer()) return fd->getCanonicalDecl();
        }
        if (value_init) {
            if (const auto* cxx = dyn_cast<CXXRecordDecl>(union_rd)) {
                if (cxx->hasUserProvidedDefaultConstructor()) return nullptr;
            }
            return first;
        }
        return nullptr;
    }

    static bool is_value_init_expr(const Expr* init) {
        if (!init) return false;
        init = init->IgnoreParens();
        if (const auto* ile = dyn_cast<InitListExpr>(init)) {
            return ile->getNumInits() == 0;
        }
        if (const auto* ce = dyn_cast<CXXConstructExpr>(init)) {
            return ce->getNumArgs() == 0 && !ce->getConstructor()->isUserProvided() &&
                   ce->requiresZeroInitialization();
        }
        return false;
    }

    static bool is_identity_ref_cast(const ExplicitCastExpr* ec) {
        if (!ec) return false;
        const QualType dst_w = ec->getTypeAsWritten().getCanonicalType();
        if (!dst_w->isReferenceType()) return false;
        const QualType dst_pt = dst_w->getPointeeType().getCanonicalType().getUnqualifiedType();
        const QualType src_pt =
            ec->getSubExpr()->getType().getNonReferenceType().getCanonicalType()
                .getUnqualifiedType();
        return dst_pt == src_pt;
    }

    static bool is_std_as_const_call(const CallExpr* call) {
        const FunctionDecl* callee = call ? call->getDirectCallee() : nullptr;
        return callee && callee->isInStdNamespace() && callee->getIdentifier() &&
               callee->getName() == "as_const" && call->getNumArgs() == 1 &&
               callee->getNumParams() == 1 &&
               callee->getParamDecl(0)->getType()->isLValueReferenceType() &&
               callee->getReturnType()->isLValueReferenceType() &&
               callee->getReturnType().getNonReferenceType().isConstQualified();
    }

    static bool is_std_ref_passthrough_call(const CallExpr* call) {
        const FunctionDecl* callee = call ? call->getDirectCallee() : nullptr;
        if (!callee || !callee->isInStdNamespace() || !callee->getIdentifier() ||
            call->getNumArgs() != 1) {
            return false;
        }
        const llvm::StringRef nm = callee->getName();
        return nm == "move" || nm == "forward" || is_std_as_const_call(call);
    }

    static const Expr* direct_bitcast_glvalue_source(const BuiltinBitCastExpr* bbce) {
        if (!bbce || bbce->getCastKind() != CK_LValueToRValueBitCast) return nullptr;
        const Expr* sub = bbce->getSubExpr();
        while (sub) {
            sub = sub->IgnoreParens();
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(sub)) {
                sub = ewc->getSubExpr();
                continue;
            }
            break;
        }
        if (!sub || isa<MaterializeTemporaryExpr>(sub)) return nullptr;
        return sub;
    }

    static const Expr* unwrap_move_forward_cast(const Expr* e) {
        e = strip_trivial(e);
        for (unsigned d = 0; e && d < 8; ++d) {
            if (const auto* bo = dyn_cast<BinaryOperator>(e); bo && bo->getOpcode() == BO_Comma) {
                e = strip_trivial(bo->getRHS());
                continue;
            }
            if (const auto* ec = dyn_cast<ExplicitCastExpr>(e); is_identity_ref_cast(ec)) {
                e = strip_trivial(ec->getSubExpr());
                continue;
            }
            if (const auto* call = dyn_cast<CallExpr>(e); is_std_ref_passthrough_call(call)) {
                e = strip_trivial(call->getArg(0));
                continue;
            }
            break;
        }
        return e;
    }

    // Seed union states from an aggregate/value initializer into `prefix`.
    static void seed_union_from_init(FlowState& state,
                                     const PathKey& prefix,
                                     QualType obj_type,
                                     const Expr* init,
                                     bool is_assign = false,
                                     bool is_move_op = false,
                                     unsigned depth = 0,
                                     const FlowState* src_state = nullptr,
                                     const PathKey* implicit_this_prefix = nullptr) {
        if (!init || depth > 8) return;
        obj_type = obj_type.getCanonicalType().getUnqualifiedType();
        const RecordDecl* rd = obj_type->getAsRecordDecl();
        if (!rd || !rd->isCompleteDefinition()) return;

        PathKey default_init_this_prefix;
        const PathKey* source_this_prefix = implicit_this_prefix;

        // Unwrap ExprWithCleanups / bound temporaries / parens / CXXDefaultInitExpr
        // / same-type functional list initialization (e.g. `U u = U{.a = 1};`).
        init = init->IgnoreParens();
        for (unsigned d = 0; init && d < 8; ++d) {
            if (const auto* ec = dyn_cast<ExprWithCleanups>(init)) {
                init = ec->getSubExpr()->IgnoreParens();
                continue;
            }
            if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(init)) {
                init = bind->getSubExpr()->IgnoreParens();
                continue;
            }
            if (const auto* die = dyn_cast<CXXDefaultInitExpr>(init)) {
                // A default member initializer is evaluated relative to the object
                // containing the member, even when reached through an outer aggregate.
                default_init_this_prefix = prefix;
                if (!default_init_this_prefix.fields.empty()) {
                    default_init_this_prefix.fields.pop_back();
                }
                source_this_prefix = &default_init_this_prefix;
                init = die->getExpr();
                if (init) init = init->IgnoreParens();
                continue;
            }
            if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(init);
                fce && fce->getCastKind() == CK_NoOp && fce->getSubExpr()) {
                const QualType dst_ty = fce->getType().getCanonicalType().getUnqualifiedType();
                const QualType src_ty =
                    fce->getSubExpr()->getType().getCanonicalType().getUnqualifiedType();
                if (dst_ty == src_ty) {
                    init = fce->getSubExpr()->IgnoreParens();
                    continue;
                }
            }
            break;
        }
        if (!init) return;
        auto seed_aggregate_inits = [&](llvm::ArrayRef<Expr*> inits) {
            if (inits.empty()) {
                seed_default_nested_unions(state, prefix, rd, true, depth + 1);
                return;
            }
            size_t idx = 0;
            if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
                for (const CXXBaseSpecifier& base : cxx->bases()) {
                    if (idx >= inits.size()) break;
                    const Expr* base_init = inits[idx++];
                    if (base.isVirtual()) continue;
                    const RecordDecl* brd = base.getType().getCanonicalType()->getAsRecordDecl();
                    if (!brd || !record_contains_union(brd)) continue;
                    PathKey base_prefix = prefix;
                    base_prefix.fields.push_back(brd->getCanonicalDecl());
                    seed_union_from_init(state, base_prefix, base.getType(), base_init, false,
                                         false, depth + 1, src_state, source_this_prefix);
                }
            }
            bool any_def_init_escapes = false;
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isBitField() && !fd->getDeclName()) continue;
                if (idx >= inits.size()) break;
                const Expr* field_init = inits[idx++];
                if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(field_init)) {
                    const QualType ftype = fd->getType().getCanonicalType();
                    const bool ref_escapes =
                        ftype->isReferenceType() &&
                        (!is_const_ref_param(ftype) ||
                         type_exposes_mutable_union(ftype.getNonReferenceType()));
                    const bool ptr_escapes_this =
                        ftype->isPointerType() &&
                        (!ftype->getPointeeType().isConstQualified() ||
                         type_exposes_mutable_union(ftype->getPointeeType())) &&
                        expr_contains_cxx_this(die->getExpr());
                    if (ref_escapes || ptr_escapes_this || expr_may_mutate_this(die->getExpr())) {
                        any_def_init_escapes = true;
                    }
                }
                const RecordDecl* frd = fd->getType().getCanonicalType()->getAsRecordDecl();
                if (!frd) continue;
                PathKey child = prefix;
                child.fields.push_back(fd->getCanonicalDecl());
                seed_union_from_init(state, child, fd->getType(), field_init, false, false,
                                     depth + 1, src_state, source_this_prefix);
            }
            if (any_def_init_escapes) {
                if (prefix.root != nullptr) {
                    state.escaped_roots.insert(prefix.root);
                }
                // A default member initializer can end a nested union member's
                // lifetime (for example, by explicitly invoking its destructor).
                // We cannot reconstruct those effects after aggregate reseeding,
                // so do not let the generic Unknown state enable universal CIS.
                set_nested_unions_unknown(state, prefix, rd, depth,
                                          UnionState::possibly_uninitialized());
            }
        };
        if (const auto* ile = dyn_cast<InitListExpr>(init)) {
            if (ile->isSyntacticForm() && ile->getSemanticForm()) {
                ile = ile->getSemanticForm();
            }
            if (rd->isUnion()) {
                if (ile->getNumInits() == 0) {
                    if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd);
                        cxx && cxx->hasUserProvidedDefaultConstructor()) {
                        set_nested_unions_unknown(state, prefix, rd, depth);
                        return;
                    }
                    const FieldDecl* df = ile->getInitializedFieldInUnion();
                    if (!df || is_unnamed_bitfield(df)) {
                        df = default_union_active_field(rd, true);
                    } else {
                        df = df->getCanonicalDecl();
                    }
                    if (df) {
                        state.set_union(prefix, UnionState::active(df));
                        if (const Expr* field_init = df->getInClassInitializer()) {
                            PathKey child = prefix;
                            child.fields.push_back(df->getCanonicalDecl());
                            seed_union_from_init(state, child, df->getType(), field_init, false,
                                                 false, depth + 1, src_state);
                        }
                    } else {
                        state.set_union(prefix, UnionState::unknown());
                    }
                    return;
                }
                if (const FieldDecl* active = ile->getInitializedFieldInUnion()) {
                    state.set_union(prefix, UnionState::active(active));
                    PathKey child = prefix;
                    child.fields.push_back(active->getCanonicalDecl());
                    if (ile->getNumInits() >= 1) {
                        seed_union_from_init(state, child, active->getType(), ile->getInit(0),
                                             false, false, depth + 1, src_state,
                                             source_this_prefix);
                    }
                    return;
                }
                state.set_union(prefix, UnionState::unknown());
                return;
            }
            seed_aggregate_inits(ile->inits());
            return;
        }
        if (const auto* plie = dyn_cast<CXXParenListInitExpr>(init)) {
            const llvm::ArrayRef<Expr*> inits = plie->getInitExprs();
            if (rd->isUnion()) {
                if (inits.empty()) {
                    if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd);
                        cxx && cxx->hasUserProvidedDefaultConstructor()) {
                        set_nested_unions_unknown(state, prefix, rd, depth);
                        return;
                    }
                    if (const FieldDecl* df = default_union_active_field(rd, true)) {
                        state.set_union(prefix, UnionState::active(df));
                        if (const Expr* field_init = df->getInClassInitializer()) {
                            PathKey child = prefix;
                            child.fields.push_back(df->getCanonicalDecl());
                            seed_union_from_init(state, child, df->getType(), field_init, false,
                                                 false, depth + 1);
                        }
                    } else {
                        state.set_union(prefix, UnionState::unknown());
                    }
                    return;
                }
                const FieldDecl* first = nullptr;
                for (const FieldDecl* fd : rd->fields()) {
                    if (!is_unnamed_bitfield(fd)) {
                        first = fd->getCanonicalDecl();
                        break;
                    }
                }
                if (first) {
                    state.set_union(prefix, UnionState::active(first));
                    PathKey child = prefix;
                    child.fields.push_back(first);
                    seed_union_from_init(state, child, first->getType(), inits[0], false, false,
                                         depth + 1, src_state, source_this_prefix);
                } else {
                    state.set_union(prefix, UnionState::unknown());
                }
                return;
            }
            seed_aggregate_inits(inits);
            return;
        }
        if (rd->isUnion()) {
            if (is_value_init_expr(init)) {
                if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd);
                    cxx && cxx->hasUserProvidedDefaultConstructor()) {
                    set_nested_unions_unknown(state, prefix, rd, depth);
                    return;
                }
                if (const FieldDecl* df = default_union_active_field(rd, true)) {
                    state.set_union(prefix, UnionState::active(df));
                    if (const Expr* field_init = df->getInClassInitializer()) {
                        PathKey child = prefix;
                        child.fields.push_back(df->getCanonicalDecl());
                        seed_union_from_init(state, child, df->getType(), field_init, false, false,
                                             depth + 1);
                    } else if (const RecordDecl* member_rd =
                                   df->getType().getCanonicalType()->getAsRecordDecl();
                               member_rd && record_contains_union(member_rd)) {
                        PathKey child = prefix;
                        child.fields.push_back(df->getCanonicalDecl());
                        seed_default_nested_unions(state, child, member_rd, true, depth + 1);
                    }
                } else {
                    state.set_union(prefix, UnionState::uninitialized());
                }
                return;
            }
            if (const auto* ce = dyn_cast<CXXConstructExpr>(init)) {
                if (ce->getNumArgs() == 0 || ce->getConstructor()->isUserProvided()) {
                    if (!ce->getConstructor()->isUserProvided()) {
                        if (const FieldDecl* df =
                                default_union_active_field(rd, ce->requiresZeroInitialization())) {
                            state.set_union(prefix, UnionState::active(df));
                            if (const Expr* field_init = df->getInClassInitializer()) {
                                PathKey child = prefix;
                                child.fields.push_back(df->getCanonicalDecl());
                                seed_union_from_init(state, child, df->getType(), field_init, false,
                                                     false, depth + 1);
                            } else if (const RecordDecl* member_rd =
                                           df->getType().getCanonicalType()->getAsRecordDecl();
                                       member_rd && record_contains_union(member_rd)) {
                                PathKey child = prefix;
                                child.fields.push_back(df->getCanonicalDecl());
                                seed_default_nested_unions(
                                    state, child, member_rd, ce->requiresZeroInitialization(),
                                    depth + 1);
                            }
                        } else {
                            state.set_union(prefix, UnionState::uninitialized());
                        }
                    } else {
                        seed_user_provided_union_constructor(state, prefix,
                                                             ce->getConstructor(), depth);
                    }
                    return;
                }
                if (ce->getNumArgs() == 1 && ce->getConstructor()->isCopyOrMoveConstructor() &&
                    !ce->getConstructor()->isUserProvided()) {
                    const bool ce_is_move = ce->getConstructor()->isMoveConstructor();
                    const Expr* copy_src = unwrap_move_forward_cast(ce->getArg(0));
                    PathKey src_key;
                    if (has_trivial_union_copy_or_move(rd, ce_is_move, is_assign) &&
                        extract_path_key(copy_src, src_key)) {
                        if (source_this_prefix && src_key.root == nullptr) {
                            PathKey rebased = *source_this_prefix;
                            rebased.fields.append(src_key.fields.begin(), src_key.fields.end());
                            src_key = std::move(rebased);
                        }
                        copy_union_and_nested(state, prefix, src_key, src_state);
                        return;
                    }
                }
            }
            // Copy from another tracked union object.
            PathKey src_key;
            if (has_trivial_union_copy_or_move(
                    rd,
                    is_move_op ||
                        (!is_assign && init && init->isXValue() &&
                         !init->getType().isConstQualified()),
                    is_assign) &&
                extract_path_key(unwrap_move_forward_cast(init), src_key)) {
                copy_union_and_nested(state, prefix, src_key, src_state);
                return;
            }
            // External return value or user-provided constructor.
            reset_strict_nested_unions(state, prefix, UnionState::unknown());
            state.set_union(prefix, UnionState::unknown());
            return;
        }
        // Struct containing unions: recursively initialize from default/value-init.
        if (is_value_init_expr(init)) {
            seed_default_nested_unions(state, prefix, rd, true, depth + 1);
            return;
        }
        // Unwrap implicit copy/move construction (`Outer b = a;`, `Outer b = Outer(a);`,
        // `Outer b(static_cast<Outer&&>(a));`).
        bool is_move = is_move_op ||
                       (!is_assign && init && init->isXValue() &&
                        !init->getType().isConstQualified());
        bool saw_copy_or_lref = (is_assign && !is_move_op);
        const Expr* copy_src = strip_trivial(init);
        for (unsigned depth = 0; copy_src && depth < 8; ++depth) {
            if (const auto* ce = dyn_cast<CXXConstructExpr>(copy_src)) {
                if (ce->getConstructor()->isCopyOrMoveConstructor() &&
                    !ce->getConstructor()->isUserProvided() && ce->getNumArgs() == 1) {
                    if (ce->getConstructor()->isMoveConstructor()) {
                        if (!saw_copy_or_lref) is_move = true;
                    } else {
                        saw_copy_or_lref = true;
                    }
                    copy_src = strip_trivial(ce->getArg(0));
                    continue;
                }
            }
            if (const auto* fce = dyn_cast<CXXFunctionalCastExpr>(copy_src)) {
                copy_src = strip_trivial(fce->getSubExpr());
                continue;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(copy_src);
                bo && bo->getOpcode() == BO_Comma) {
                copy_src = strip_trivial(bo->getRHS());
                continue;
            }
            if (const auto* ec = dyn_cast<ExplicitCastExpr>(copy_src); is_identity_ref_cast(ec)) {
                const QualType dst_w = ec->getTypeAsWritten().getCanonicalType();
                if (dst_w->isRValueReferenceType() &&
                    !dst_w.getNonReferenceType().isConstQualified()) {
                    if (!saw_copy_or_lref) is_move = true;
                } else {
                    saw_copy_or_lref = true;
                }
                copy_src = strip_trivial(ec->getSubExpr());
                continue;
            }
            if (const auto* call = dyn_cast<CallExpr>(copy_src)) {
                const FunctionDecl* callee = call->getDirectCallee();
                if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                    call->getNumArgs() == 1) {
                    const llvm::StringRef nm = callee->getName();
                    if (is_std_as_const_call(call)) {
                        saw_copy_or_lref = true;
                        copy_src = strip_trivial(call->getArg(0));
                        continue;
                    }
                    if (nm == "move" || nm == "forward") {
                        if (call->isXValue() && !call->getType().isConstQualified()) {
                            if (!saw_copy_or_lref) is_move = true;
                        } else {
                            saw_copy_or_lref = true;
                        }
                        copy_src = strip_trivial(call->getArg(0));
                        continue;
                    }
                }
            }
            break;
        }
        // Copy from another tracked struct.
        PathKey src_key;
        if (extract_path_key(copy_src, src_key)) {
            if (source_this_prefix && src_key.root == nullptr) {
                PathKey rebased = *source_this_prefix;
                rebased.fields.append(src_key.fields.begin(), src_key.fields.end());
                src_key = std::move(rebased);
            }
            copy_nested_unions(state, prefix, src_key, rd, is_move, is_assign, 0, src_state);
            return;
        }
        if (const auto* ce = dyn_cast<CXXConstructExpr>(init)) {
            if (ce->getNumArgs() == 0 && !ce->getConstructor()->isUserProvided()) {
                seed_default_nested_unions(state, prefix, rd, ce->requiresZeroInitialization(),
                                           depth + 1);
                return;
            }
            if (ce->getConstructor()->isUserProvided()) {
                seed_user_provided_record_constructor(state, prefix, rd,
                                                       ce->getConstructor(), depth);
                return;
            }
        }
        // Unmodeled source expression (e.g. factory call, ternary, subscript, cast):
        // clear any prior nested union facts rather than retaining stale state.
        set_nested_unions_unknown(state, prefix, rd, depth);
    }

    static bool type_exposes_mutable_union(QualType ty,
                                           bool under_mutable = false,
                                           unsigned depth = 0) {
        if (depth > 8) return false;
        ty = ty.getNonReferenceType().getCanonicalType().getUnqualifiedType();
        while (const auto* at = dyn_cast<ArrayType>(ty.getTypePtr())) {
            ty = at->getElementType().getCanonicalType().getUnqualifiedType();
        }
        const RecordDecl* rd = ty->getAsRecordDecl();
        if (!rd || !rd->isCompleteDefinition()) return false;
        if (under_mutable && rd->isUnion()) return true;
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (type_exposes_mutable_union(base.getType(), under_mutable, depth + 1)) {
                    return true;
                }
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            if (rd->isUnion() && fd->isMutable()) return true;
            const bool field_mut =
                fd->isMutable() || (under_mutable && !fd->getType().isConstQualified());
            if (type_exposes_mutable_union(fd->getType(), field_mut, depth + 1)) return true;
        }
        return false;
    }

    static bool record_contains_union(const RecordDecl* rd, unsigned depth = 0) {
        if (!rd || !rd->isCompleteDefinition() || depth > 8) return false;
        if (rd->isUnion()) return true;
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (const auto* brd = base.getType().getCanonicalType()->getAsRecordDecl()) {
                    if (record_contains_union(brd, depth + 1)) return true;
                }
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            if (const auto* frd = fd->getType().getCanonicalType()->getAsRecordDecl()) {
                if (record_contains_union(frd, depth + 1)) return true;
            }
        }
        return false;
    }

    static void seed_user_provided_union_constructor(FlowState& state,
                                                     const PathKey& prefix,
                                                     const CXXConstructorDecl* ctor,
                                                     unsigned depth) {
        if (!ctor || depth > 8) {
            state.set_union(prefix, UnionState::possibly_uninitialized());
            return;
        }
        const CXXConstructorDecl* definition =
            dyn_cast_or_null<CXXConstructorDecl>(ctor->getDefinition());
        const CXXConstructorDecl* ctor_for_init = definition ? definition : ctor;
        const auto* body = definition ? dyn_cast_or_null<CompoundStmt>(definition->getBody())
                                      : nullptr;
        const bool empty_body = body && body->body_empty();
        const bool delegates = definition ? definition->isDelegatingConstructor()
                                          : ctor->isDelegatingConstructor();
        bool has_active_init = false;
        for (const CXXCtorInitializer* ctor_init : ctor_for_init->inits()) {
            if (!((ctor_init->isMemberInitializer() &&
                   ctor_init->getMember()->getParent()->isUnion()) ||
                  ctor_init->isIndirectMemberInitializer())) {
                continue;
            }
            has_active_init = true;
            if (!empty_body) continue;
            PathKey child = prefix;
            const FieldDecl* field = nullptr;
            if (ctor_init->isIndirectMemberInitializer()) {
                if (const IndirectFieldDecl* indirect = ctor_init->getIndirectMember()) {
                    for (const NamedDecl* nd : indirect->chain()) {
                        const auto* step = dyn_cast<FieldDecl>(nd);
                        if (!step) break;
                        field = step->getCanonicalDecl();
                        if (step->getParent()->isUnion()) {
                            state.set_union(child, UnionState::active(field));
                        }
                        child.fields.push_back(field);
                    }
                }
            } else {
                field = ctor_init->getMember()->getCanonicalDecl();
                state.set_union(child, UnionState::active(field));
                child.fields.push_back(field);
            }
            if (field) {
                seed_union_from_init(state, child, field->getType(), ctor_init->getInit(), false,
                                     false, depth + 1);
            } else {
                state.set_union(prefix, UnionState::possibly_uninitialized());
            }
        }
        if (empty_body && !has_active_init && !delegates) {
            state.set_union(prefix, UnionState::uninitialized());
        } else if (!empty_body || delegates) {
            // Constructor body effects may replace a member established by its initializer.
            state.set_union(prefix, UnionState::possibly_uninitialized());
        }
    }

    static void seed_user_provided_record_constructor(FlowState& state,
                                                      const PathKey& prefix,
                                                      const RecordDecl* rd,
                                                      const CXXConstructorDecl* ctor,
                                                      unsigned depth) {
        set_nested_unions_unknown(state, prefix, rd, depth,
                                  UnionState::possibly_uninitialized());
        if (!rd || rd->isUnion() || depth > 8 || !ctor) return;
        const auto* definition = dyn_cast_or_null<CXXConstructorDecl>(ctor->getDefinition());
        const auto* body = definition ? dyn_cast_or_null<CompoundStmt>(definition->getBody())
                                      : nullptr;
        if (!body || !body->body_empty() || definition->isDelegatingConstructor()) return;
        for (const CXXCtorInitializer* init : definition->inits()) {
            if (init && init->getInit() && init->getInit()->HasSideEffects(ctor->getASTContext())) {
                return;
            }
        }

        for (const CXXCtorInitializer* init : definition->inits()) {
            if (!init) continue;
            PathKey child = prefix;
            QualType target_type;
            if (init->isMemberInitializer()) {
                const FieldDecl* member = init->getMember();
                if (!member) continue;
                target_type = member->getType();
                child.fields.push_back(member->getCanonicalDecl());
            } else if (init->isBaseInitializer()) {
                target_type = QualType(init->getBaseClass(), 0);
                const RecordDecl* base_rd = target_type.getCanonicalType()->getAsRecordDecl();
                if (!base_rd) continue;
                child.fields.push_back(base_rd->getCanonicalDecl());
            } else if (init->isIndirectMemberInitializer()) {
                const IndirectFieldDecl* indirect = init->getIndirectMember();
                if (!indirect) continue;
                for (const NamedDecl* nd : indirect->chain()) {
                    if (const auto* field = dyn_cast<FieldDecl>(nd)) {
                        const FieldDecl* canonical = field->getCanonicalDecl();
                        if (field->getParent()->isUnion()) {
                            state.set_union(child, UnionState::active(canonical));
                        }
                        child.fields.push_back(canonical);
                        target_type = field->getType();
                    }
                }
            } else {
                continue;
            }
            if (target_type.isNull()) continue;
            const RecordDecl* target_rd = target_type.getCanonicalType()->getAsRecordDecl();
            if (target_rd && record_contains_union(target_rd)) {
                seed_union_from_init(state, child, target_type, init->getInit(), false, false,
                                     depth + 1, nullptr, &prefix);
            }
        }
    }

    static void seed_default_nested_unions(FlowState& state,
                                           const PathKey& prefix,
                                           const RecordDecl* rd,
                                           bool value_init,
                                           unsigned depth = 0) {
        if (!rd || !rd->isCompleteDefinition() || depth > 8) return;
        if (rd->isUnion()) {
            if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd);
                cxx && cxx->hasUserProvidedDefaultConstructor()) {
                const CXXConstructorDecl* ctor = nullptr;
                bool multiple_default_ctors = false;
                for (const CXXConstructorDecl* candidate : cxx->ctors()) {
                    if (candidate->isDefaultConstructor()) {
                        if (ctor) multiple_default_ctors = true;
                        ctor = candidate;
                    }
                }
                if (multiple_default_ctors) {
                    state.set_union(prefix, UnionState::possibly_uninitialized());
                } else {
                    seed_user_provided_union_constructor(state, prefix, ctor, depth);
                }
                return;
            }
            const FieldDecl* df = default_union_active_field(rd, value_init);
            if (df) {
                state.set_union(prefix, UnionState::active(df));
                if (const Expr* field_init = df->getInClassInitializer()) {
                    PathKey child = prefix;
                    child.fields.push_back(df->getCanonicalDecl());
                    PathKey this_prefix = prefix;
                    seed_union_from_init(state, child, df->getType(), field_init, false, false,
                                         depth + 1, nullptr, &this_prefix);
                } else if (const RecordDecl* member_rd =
                               df->getType().getCanonicalType()->getAsRecordDecl();
                           member_rd && record_contains_union(member_rd)) {
                    PathKey child = prefix;
                    child.fields.push_back(df->getCanonicalDecl());
                    seed_default_nested_unions(state, child, member_rd, value_init, depth + 1);
                }
            } else {
                state.set_union(prefix, UnionState::uninitialized());
            }
            return;
        }
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            if (cxx->hasUserProvidedDefaultConstructor()) {
                const CXXConstructorDecl* ctor = nullptr;
                bool multiple_default_ctors = false;
                for (const CXXConstructorDecl* candidate : cxx->ctors()) {
                    if (candidate->isDefaultConstructor()) {
                        if (ctor) multiple_default_ctors = true;
                        ctor = candidate;
                    }
                }
                if (multiple_default_ctors) {
                    set_nested_unions_unknown(state, prefix, rd, depth,
                                              UnionState::possibly_uninitialized());
                } else {
                    seed_user_provided_record_constructor(state, prefix, rd, ctor, depth);
                }
                return;
            }
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (base.isVirtual()) continue;
                const auto* brd = base.getType().getCanonicalType()->getAsRecordDecl();
                if (!brd || !record_contains_union(brd)) continue;
                PathKey base_prefix = prefix;
                base_prefix.fields.push_back(brd->getCanonicalDecl());
                seed_default_nested_unions(state, base_prefix, brd, value_init, depth + 1);
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            if (const Expr* field_init = fd->getInClassInitializer()) {
                // Only model the unconditional, direct assignments in a comma
                // expression. For other effects, discard nested active-member
                // facts instead of guessing at evaluation order or control flow.
                auto apply_dmi_effect = [&](const Expr* expr, unsigned effect_depth,
                                            auto&& self) -> bool {
                    if (effect_depth > 8) return false;
                    expr = expr ? expr->IgnoreParenImpCasts() : nullptr;
                    if (!expr) return true;
                    if (const auto* comma = dyn_cast<BinaryOperator>(expr);
                        comma && comma->getOpcode() == BO_Comma)
                        return self(comma->getLHS(), effect_depth + 1, self) &&
                               self(comma->getRHS(), effect_depth + 1, self);
                    if (const auto* construct = dyn_cast<CXXConstructExpr>(expr)) {
                        const CXXConstructorDecl* ctor = construct->getConstructor();
                        const auto* definition =
                            dyn_cast_or_null<CXXConstructorDecl>(ctor->getDefinition());
                        const auto* body = definition
                                               ? dyn_cast_or_null<CompoundStmt>(definition->getBody())
                                               : nullptr;
                        const bool empty_constructor =
                            body && body->body_empty() && definition->inits().empty() &&
                            !definition->isDelegatingConstructor();
                        if (!ctor->isTrivial() && !empty_constructor) return false;
                        unsigned effectful_args = 0;
                        for (const Expr* arg : construct->arguments()) {
                            if (arg->HasSideEffects(rd->getASTContext()) && ++effectful_args > 1)
                                return false;
                            if (!self(arg, effect_depth + 1, self)) return false;
                        }
                        return true;
                    }
                    if (const auto* cleanup = dyn_cast<ExprWithCleanups>(expr))
                        return self(cleanup->getSubExpr(), effect_depth + 1, self);
                    if (const auto* bind = dyn_cast<CXXBindTemporaryExpr>(expr))
                        return bind->getTemporary() &&
                               bind->getTemporary()->getDestructor()->isTrivial() &&
                               self(bind->getSubExpr(), effect_depth + 1, self);
                    if (const auto* materialize = dyn_cast<MaterializeTemporaryExpr>(expr))
                        return self(materialize->getSubExpr(), effect_depth + 1, self);
                    if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr))
                        return self(cast->getSubExpr(), effect_depth + 1, self);
                    const auto* assignment = dyn_cast<BinaryOperator>(expr);
                    if (!assignment || assignment->getOpcode() != BO_Assign ||
                        !assignment->getLHS()->getType()->isScalarType())
                        return !expr->HasSideEffects(rd->getASTContext());
                    if (assignment->getLHS()->HasSideEffects(rd->getASTContext())) return false;
                    const UnionAccessChain chain = extract_union_chain(assignment->getLHS());
                    if (!chain.has_root || !chain.is_this_root || chain.steps.empty() ||
                        !chain.steps.back().field ||
                        !chain.steps.back().field->getParent()->isUnion() ||
                        assignment->getRHS()->HasSideEffects(rd->getASTContext()))
                        return false;
                    PathKey union_key = prefix;
                    for (size_t i = 0; i + 1 < chain.steps.size(); ++i) {
                        const AccessStep& step = chain.steps[i];
                        if (step.is_array_elem || step.is_deref) return false;
                        if (step.field && step.field->getParent()->isUnion()) return false;
                        if (step.field) union_key.fields.push_back(step.field->getCanonicalDecl());
                        else if (step.base_cls)
                            union_key.fields.push_back(step.base_cls->getCanonicalDecl());
                        else
                            return false;
                    }
                    state.set_union(union_key,
                                    UnionState::active(chain.steps.back().field->getCanonicalDecl()));
                    return true;
                };
                if (!apply_dmi_effect(field_init, 0, apply_dmi_effect))
                    set_nested_unions_unknown(state, prefix, rd, depth,
                                              UnionState::possibly_uninitialized());
            }
            const auto* frd = fd->getType().getCanonicalType()->getAsRecordDecl();
            if (!frd || !record_contains_union(frd)) continue;
            PathKey child = prefix;
            child.fields.push_back(fd->getCanonicalDecl());
            if (const Expr* field_init = fd->getInClassInitializer()) {
                PathKey this_prefix = prefix;
                seed_union_from_init(state, child, fd->getType(), field_init, false, false,
                                     depth + 1, nullptr, &this_prefix);
            } else {
                seed_default_nested_unions(state, child, frd, value_init, depth + 1);
            }
        }
    }

    static bool has_trivial_union_copy_or_move(const RecordDecl* rd,
                                               bool is_move,
                                               bool is_assign) {
        if (!rd || !rd->isCompleteDefinition()) return false;
        const auto* cxx = dyn_cast<CXXRecordDecl>(rd);
        if (!cxx) return true;
        if (!is_assign) {
            if (is_move) {
                if (cxx->hasTrivialMoveConstructor() && !cxx->hasNonTrivialMoveConstructor()) {
                    return true;
                }
                return !cxx->hasUserDeclaredMoveConstructor() &&
                       cxx->hasTrivialCopyConstructor() && !cxx->hasNonTrivialCopyConstructor();
            }
            return cxx->hasTrivialCopyConstructor() && !cxx->hasNonTrivialCopyConstructor();
        }
        if (is_move) {
            if (cxx->hasTrivialMoveAssignment() && !cxx->hasNonTrivialMoveAssignment()) {
                return true;
            }
            return !cxx->hasUserDeclaredMoveAssignment() && cxx->hasTrivialCopyAssignment() &&
                   !cxx->hasNonTrivialCopyAssignment();
        }
        return cxx->hasTrivialCopyAssignment() && !cxx->hasNonTrivialCopyAssignment();
    }

    static bool has_user_provided_copy_or_move(const CXXRecordDecl* cxx,
                                               bool is_move,
                                               bool is_assign) {
        if (!cxx) return false;
        if (!is_assign) {
            bool has_any_move = false;
            for (const CXXConstructorDecl* cd : cxx->ctors()) {
                if (cd->isMoveConstructor()) {
                    has_any_move = true;
                    if (is_move && cd->isUserProvided()) return true;
                }
                if (!is_move && cd->isCopyConstructor() && cd->isUserProvided()) return true;
            }
            if (is_move && !has_any_move) {
                for (const CXXConstructorDecl* cd : cxx->ctors()) {
                    if (cd->isCopyConstructor() && cd->isUserProvided()) return true;
                }
            }
            return false;
        }
        bool has_any_move = false;
        for (const CXXMethodDecl* md : cxx->methods()) {
            if (md->isMoveAssignmentOperator()) {
                has_any_move = true;
                if (is_move && md->isUserProvided()) return true;
            }
            if (!is_move && md->isCopyAssignmentOperator() && md->isUserProvided()) return true;
        }
        if (is_move && !has_any_move) {
            for (const CXXMethodDecl* md : cxx->methods()) {
                if (md->isCopyAssignmentOperator() && md->isUserProvided()) return true;
            }
        }
        return false;
    }

    static void set_nested_unions_unknown(FlowState& state,
                                          const PathKey& prefix,
                                          const RecordDecl* rd,
                                          unsigned depth = 0,
                                          UnionState fill = UnionState::unknown()) {
        if (!rd || !rd->isCompleteDefinition() || depth > 8) return;
        if (rd->isUnion()) {
            reset_strict_nested_unions(state, prefix, fill);
            state.set_union(prefix, fill);
            return;
        }
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (base.isVirtual()) continue;
                const auto* brd = base.getType().getCanonicalType()->getAsRecordDecl();
                if (!brd || !record_contains_union(brd)) continue;
                PathKey base_prefix = prefix;
                base_prefix.fields.push_back(brd->getCanonicalDecl());
                set_nested_unions_unknown(state, base_prefix, brd, depth + 1, fill);
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            const auto* frd = fd->getType().getCanonicalType()->getAsRecordDecl();
            if (!frd || !record_contains_union(frd)) continue;
            PathKey child = prefix;
            child.fields.push_back(fd->getCanonicalDecl());
            set_nested_unions_unknown(state, child, frd, depth + 1, fill);
        }
    }

    static void reset_strict_nested_unions(FlowState& state,
                                           const PathKey& dst_key,
                                           UnionState fill) {
        const size_t base_len = dst_key.fields.size();
        for (auto it = state.unions.begin(); it != state.unions.end();) {
            if (it->first.has_prefix(dst_key) && it->first.fields.size() > base_len) {
                it = state.unions.erase(it);
            } else {
                ++it;
            }
        }
        for (const PathKey& k : state.local_union_keys) {
            if (k.has_prefix(dst_key) && k.fields.size() > base_len) {
                state.unions[k] = fill;
            }
        }
    }

    static void copy_union_and_nested(FlowState& state,
                                      const PathKey& dst_key,
                                      const PathKey& src_key,
                                      const FlowState* src_state = nullptr) {
        const FlowState& src = src_state ? *src_state : state;
        const UnionState src_root = src.lookup_union(src_key, src_key.is_local_object());
        const size_t src_len = src_key.fields.size();
        // Snapshot before mutating `dst_key` so self-assignment (`u = u`) stays sound.
        llvm::SmallVector<std::pair<PathKey, UnionState>, 8> nested_snapshot;
        for (const auto& kv : src.unions) {
            if (kv.first.has_prefix(src_key) && kv.first.fields.size() > src_len) {
                nested_snapshot.push_back(kv);
            }
        }
        const UnionState fill = src_root.kind == UnionState::Kind::Uninitialized
                                    ? UnionState::uninitialized()
                                    : UnionState::unknown();
        reset_strict_nested_unions(state, dst_key, fill);
        state.set_union(dst_key, src_root);
        for (const auto& kv : nested_snapshot) {
            PathKey dk = dst_key;
            for (size_t i = src_len; i < kv.first.fields.size(); ++i) {
                dk.fields.push_back(kv.first.fields[i]);
            }
            state.set_union(dk, kv.second);
        }
    }

    static void copy_nested_unions(FlowState& state,
                                   const PathKey& dst_prefix,
                                   const PathKey& src_prefix,
                                   const RecordDecl* rd,
                                   bool is_move = false,
                                   bool is_assign = false,
                                   unsigned depth = 0,
                                   const FlowState* src_state = nullptr) {
        if (!rd || !rd->isCompleteDefinition() || depth > 8) return;
        if (rd->isUnion()) {
            if (has_trivial_union_copy_or_move(rd, is_move, is_assign)) {
                copy_union_and_nested(state, dst_prefix, src_prefix, src_state);
            } else if (!is_assign) {
                reset_strict_nested_unions(state, dst_prefix,
                                           UnionState::possibly_uninitialized());
                state.set_union(dst_prefix, UnionState::possibly_uninitialized());
            } else {
                reset_strict_nested_unions(state, dst_prefix, UnionState::unknown());
                state.set_union(dst_prefix, UnionState::unknown());
            }
            return;
        }
        if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
            if (has_user_provided_copy_or_move(cxx, is_move, is_assign)) {
                if (is_assign) {
                    set_nested_unions_unknown(state, dst_prefix, rd, depth);
                } else {
                    set_nested_unions_unknown(state, dst_prefix, rd, depth,
                                              UnionState::possibly_uninitialized());
                }
                return;
            }
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (base.isVirtual()) continue;
                const auto* brd = base.getType().getCanonicalType()->getAsRecordDecl();
                if (!brd || !record_contains_union(brd)) continue;
                PathKey dbase = dst_prefix;
                dbase.fields.push_back(brd->getCanonicalDecl());
                PathKey sbase = src_prefix;
                sbase.fields.push_back(brd->getCanonicalDecl());
                copy_nested_unions(state, dbase, sbase, brd, is_move, is_assign, depth + 1,
                                   src_state);
            }
        }
        for (const FieldDecl* fd : rd->fields()) {
            const auto* frd = fd->getType().getCanonicalType()->getAsRecordDecl();
            if (!frd || !record_contains_union(frd)) continue;
            PathKey dchild = dst_prefix;
            dchild.fields.push_back(fd->getCanonicalDecl());
            PathKey schild = src_prefix;
            schild.fields.push_back(fd->getCanonicalDecl());
            copy_nested_unions(state, dchild, schild, frd, is_move, is_assign, depth + 1,
                               src_state);
        }
    }

    void check_unresolved_ptrmem_access(const Expr* expr,
                                        const FlowState& state,
                                        const char* verb,
                                        SourceRange diag_range) {
        const Expr* cur = expr;
        for (unsigned depth = 0; cur && depth < 16; ++depth) {
            cur = strip_trivial(cur);
            if (const auto* ice = dyn_cast_or_null<ImplicitCastExpr>(cur);
                ice && (ice->getCastKind() == CK_LValueToRValue ||
                        ice->getCastKind() == CK_ArrayToPointerDecay ||
                        ice->getCastKind() == CK_DerivedToBase ||
                        ice->getCastKind() == CK_UncheckedDerivedToBase)) {
                cur = ice->getSubExpr();
                continue;
            }
            if (const auto* bo = dyn_cast_or_null<BinaryOperator>(cur);
                bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
                if (bo->getType()->isSpecificBuiltinType(BuiltinType::BoundMember)) return;
                if (resolve_data_member_ptr_field(bo->getRHS())) return;
                const Expr* lhs = bo->getLHS();
                if (!lhs) return;
                QualType lty = lhs->getType().getCanonicalType();
                if (bo->getOpcode() == BO_PtrMemI && lty->isPointerType()) {
                    lty = lty->getPointeeType().getCanonicalType();
                }
                if (const RecordDecl* lrd = lty->getAsRecordDecl(); lrd && lrd->isUnion()) {
                    report(diag_range,
                           "unproven active union member via member pointer on " +
                               std::string(verb));
                    return;
                }
                check_union_access(lhs, state, /*allow_cis=*/false, verb, diag_range);
                return;
            }
            if (const auto* me = dyn_cast_or_null<MemberExpr>(cur)) {
                cur = me->getBase();
                continue;
            }
            if (const auto* ase = dyn_cast_or_null<ArraySubscriptExpr>(cur)) {
                cur = ase->getBase();
                continue;
            }
            if (const auto* uo = dyn_cast_or_null<UnaryOperator>(cur);
                uo && uo->getOpcode() == UO_Deref) {
                cur = uo->getSubExpr();
                continue;
            }
            break;
        }
    }

    // Check every union step along `expr` for a read (or subobject write / dtor).
    void check_union_access(const Expr* expr,
                            const FlowState& state,
                            bool allow_cis,
                            const char* verb,
                            SourceRange diag_range,
                            llvm::ArrayRef<AccessStep> extra_suffix = {}) {
        UnionAccessChain chain = extract_union_chain(expr);
        if (!extra_suffix.empty()) {
            chain.steps.append(extra_suffix.begin(), extra_suffix.end());
        }
        FlowState temporary_state;
        const FlowState* access_state = &state;
        bool has_temporary_state = false;
        if (!chain_has_union_member(chain)) {
            check_unresolved_ptrmem_access(expr, state, verb, diag_range);
            return;
        }
        if (!chain.has_root && chain.temporary) {
            // A direct access through an explicitly initialized temporary has
            // no VarDecl root, but its initializer still proves the active member.
            PathKey temporary_key;
            seed_union_from_init(temporary_state, temporary_key, chain.temporary->getType(),
                                 chain.temporary->getSubExpr(), /*is_assign=*/false,
                                 /*is_move_op=*/false, /*depth=*/0, &state);
            access_state = &temporary_state;
            has_temporary_state = true;
        }
        if (skip_this_root && chain.is_this_root) return;

        for (size_t i = 0; i < chain.steps.size(); ++i) {
            const AccessStep& st = chain.steps[i];
            if (!st.field || !st.field->getParent() || !st.field->getParent()->isUnion()) continue;

            const RecordDecl* union_rd = st.field->getParent();
            bool key_valid = chain.has_root || has_temporary_state;
            PathKey union_key;
            if (key_valid) {
                union_key.root = chain.is_this_root ? nullptr : chain.root;
                for (size_t j = 0; j < i; ++j) {
                    if (chain.steps[j].is_array_elem) {
                        key_valid = false;
                        break;
                    }
                    union_key.fields.push_back(chain.steps[j].as_key_decl());
                }
            }

            const CisSubpathInfo cis = analyze_cis_subpath(chain, i);
            const bool allow_cis_here = allow_cis || cis.stopped_at_deref;

            const bool is_local = key_valid && union_key.is_local_object();
            const UnionState ustate =
                key_valid ? access_state->lookup_union(union_key, is_local) : UnionState::unknown();
            const std::string mname = st.field->getNameAsString();

            if (ustate.kind == UnionState::Kind::Uninitialized) {
                report(diag_range, std::string(verb) + " from uninitialized union member '" +
                                       mname + "'");
                return;
            }
            if (ustate.kind == UnionState::Kind::PossiblyUninitialized) {
                report(diag_range,
                       "unproven active union member '" + mname + "' on " + std::string(verb));
                return;
            }
            if (ustate.kind == UnionState::Kind::Active) {
                if (ustate.active_field == st.field->getCanonicalDecl()) {
                    continue;
                }
                if (allow_cis_here && cis.subpath_ok && record_is_standard_layout_union(union_rd) &&
                    is_valid_cis_access(ustate.active_field, st.field, cis.subpath)) {
                    continue;
                }
                report(diag_range,
                       std::string("union type confusion: ") +
                           (llvm::StringRef(verb) == "read" ? "reading" : "accessing") +
                           " inactive member '" + mname + "' (active member is '" +
                           ustate.active_field->getNameAsString() + "')");
                return;
            }
            // Unknown: allow only universal standard-layout CIS on reads (or pointer deref
            // prefixes, which only read the pointer field itself).
            if (allow_cis_here && cis.subpath_ok &&
                is_universal_cis_access(union_rd, st.field, cis.subpath)) {
                continue;
            }
            report(diag_range,
                   "unproven active union member '" + mname + "' on " + std::string(verb));
            return;
        }
    }

    // C++ [class.union.general]: simple assignment to an inactive union member only
    // implicitly begins its lifetime when the member type (unwrapping arrays) has a
    // trivial, non-deleted default constructor.
    // Check fields and bases recursively so a deleted default constructor of the
    // containing member type (e.g. from `const` or reference members) is caught without
    // asserting in Clang's lazy Sema queries. A deleted destructor on the member type
    // does not prevent implicit activation.
    static bool can_implicitly_activate_type(QualType ty, unsigned depth = 0) {
        if (depth > 16) return false;
        ty = ty.getCanonicalType().getUnqualifiedType();
        while (const auto* at = dyn_cast<ArrayType>(ty.getTypePtr())) {
            ty = at->getElementType().getCanonicalType().getUnqualifiedType();
        }
        const auto* rd = ty->getAsRecordDecl();
        if (!rd) return true;
        const auto* cxx = dyn_cast<CXXRecordDecl>(rd);
        if (!cxx) return true;
        if (!cxx->hasDefinition()) return false;
        if (!cxx->hasTrivialDefaultConstructor() || cxx->hasNonTrivialDefaultConstructor()) {
            return false;
        }
        for (const CXXConstructorDecl* ctor : cxx->ctors()) {
            if (ctor->isDefaultConstructor() && ctor->isDeleted()) return false;
        }
        if (!cxx->isUnion()) {
            for (const CXXBaseSpecifier& base : cxx->bases()) {
                if (!can_implicitly_activate_type(base.getType(), depth + 1)) return false;
            }
            for (const FieldDecl* mfd : cxx->fields()) {
                if (mfd->hasInClassInitializer()) return false;
                QualType ft = mfd->getType().getCanonicalType();
                if (ft->isReferenceType()) return false;
                QualType elem = ft;
                while (const auto* at = dyn_cast<ArrayType>(elem.getTypePtr())) {
                    elem = at->getElementType().getCanonicalType();
                }
                if (elem.isConstQualified()) return false;
                if (!can_implicitly_activate_type(elem, depth + 1)) return false;
            }
        } else {
            bool has_field = false;
            bool has_non_const = false;
            for (const FieldDecl* mfd : cxx->fields()) {
                has_field = true;
                if (mfd->hasInClassInitializer()) return false;
                QualType ft = mfd->getType().getCanonicalType();
                if (ft->isReferenceType()) return false;
                QualType elem = ft;
                while (const auto* at = dyn_cast<ArrayType>(elem.getTypePtr())) {
                    elem = at->getElementType().getCanonicalType();
                }
                if (!elem.isConstQualified()) has_non_const = true;
                if (!can_implicitly_activate_type(elem, depth + 1)) return false;
            }
            if (has_field && !has_non_const) return false;
        }
        return true;
    }

    static bool can_implicitly_activate_union_member(const FieldDecl* fd) {
        return fd && can_implicitly_activate_type(fd->getType(), 0);
    }

    // If `lhs` writes to a union member (e.g. `u.a`, `s.u.a`) or through a member/array
    // subobject of a union member (e.g. `u.s.x = 1`, `u.buf[0] = 'x'`), check and (for
    // eligible trivial alternatives on simple assignment) activate every union step along
    // the access chain per C++ [class.union].
    bool handle_direct_union_write(
        const Expr* lhs,
        FlowState& state,
        bool diagnose,
        SourceRange diag_range,
        bool is_placement_new = false,
        bool* activated_out = nullptr,
        const llvm::SmallVectorImpl<std::pair<size_t, UnionState>>* pre_write_states = nullptr,
        bool* ok_out = nullptr,
        bool skip_last_reset = false) {
        if (activated_out) *activated_out = false;
        if (ok_out) *ok_out = false;
        const UnionAccessChain chain = extract_union_chain(lhs);
        if (!chain_has_union_member(chain)) return false;
        if (skip_this_root && chain.is_this_root) return true;

        auto lookup_pre_state = [&](size_t step_idx, const PathKey& ukey) -> UnionState {
            if (pre_write_states) {
                for (const auto& entry : *pre_write_states) {
                    if (entry.first == step_idx) return entry.second;
                }
            }
            return state.lookup_union(ukey, ukey.is_local_object());
        };

        auto report_inactive = [&](const FieldDecl* fd, const UnionState& ustate) {
            if (!diagnose) return;
            if (ustate.kind == UnionState::Kind::Uninitialized) {
                report(diag_range,
                       "write from uninitialized union member '" + fd->getNameAsString() + "'");
            } else if (ustate.kind == UnionState::Kind::Active) {
                report(diag_range, "union type confusion: accessing inactive member '" +
                                       fd->getNameAsString() + "' (active member is '" +
                                       ustate.active_field->getNameAsString() + "')");
            } else {
                report(diag_range,
                       "unproven active union member '" + fd->getNameAsString() + "' on write");
            }
        };

        for (size_t i = 0; i < chain.steps.size(); ++i) {
            const AccessStep& st = chain.steps[i];
            if (!st.field || !st.field->getParent() || !st.field->getParent()->isUnion()) continue;
            const bool is_last_step = (i + 1 == chain.steps.size());
            bool key_valid = chain.has_root;
            PathKey ukey;
            if (key_valid) {
                ukey.root = chain.is_this_root ? nullptr : chain.root;
                for (size_t j = 0; j < i; ++j) {
                    if (chain.steps[j].is_array_elem) {
                        key_valid = false;
                        break;
                    }
                    ukey.fields.push_back(chain.steps[j].as_key_decl());
                }
            }
            if (!key_valid) {
                if (!is_last_step) {
                    report_inactive(st.field, UnionState::unknown());
                    return true;
                }
                continue;
            }

            const UnionState cur_state = lookup_pre_state(i, ukey);
            const bool already_active = cur_state.kind == UnionState::Kind::Active &&
                                        cur_state.active_field == st.field->getCanonicalDecl();
            const CisSubpathInfo cis = analyze_cis_subpath(chain, i);
            const bool has_later_deref = cis.stopped_at_deref;

            if (!already_active) {
                if (!is_placement_new && has_later_deref && cis.subpath_ok) {
                    const RecordDecl* union_rd = st.field->getParent();
                    if ((cur_state.kind == UnionState::Kind::Active &&
                         record_is_standard_layout_union(union_rd) &&
                         is_valid_cis_access(cur_state.active_field, st.field, cis.subpath)) ||
                        (cur_state.kind == UnionState::Kind::Unknown &&
                         is_universal_cis_access(union_rd, st.field, cis.subpath))) {
                        continue;
                    }
                }
                if (!is_last_step && (is_placement_new || has_later_deref)) {
                    report_inactive(st.field, cur_state);
                    return true;
                }
                if (!is_placement_new && !can_implicitly_activate_union_member(st.field)) {
                    if (diagnose) {
                        report(diag_range,
                               "union type confusion: assigning to inactive non-trivial member '" +
                                   st.field->getNameAsString() +
                                   "' does not begin its lifetime; use placement new or "
                                   "safecpp::tagged_union");
                    }
                    return true;
                }
            }

            // Clear stale nested unions when activating a different member or overwriting
            // the final union member directly (unless self-assigning an already-active
            // alternative, where `seed_union_from_init` needs the pre-write nested state);
            // preserve nested unions when merely passing through an already-active enclosing member.
            if (!already_active || (is_last_step && !skip_last_reset)) {
                PathKey member_key = ukey;
                member_key.fields.push_back(st.field->getCanonicalDecl());
                if (const auto* frd = st.field->getType().getCanonicalType()->getAsRecordDecl()) {
                    if (record_contains_union(frd)) {
                        set_nested_unions_unknown(state, member_key, frd);
                    }
                }
            }
            state.set_union(ukey, UnionState::active(st.field));
            if (is_last_step && activated_out) *activated_out = true;
        }
        if (ok_out) *ok_out = true;
        return true;
    }

    bool has_unique_base_subobject(const CXXRecordDecl* derived,
                                   const CXXRecordDecl* base) const {
        if (!derived || !base || !derived->hasDefinition() || !base->hasDefinition()) return false;
        const CXXRecordDecl* d = derived->getCanonicalDecl();
        const CXXRecordDecl* b = base->getCanonicalDecl();
        if (d == b) return true;
        CXXBasePaths paths(/*FindAmbiguities=*/true, /*RecordPaths=*/true,
                           /*DetectVirtual=*/true);
        if (!d->lookupInBases(
                [b](const CXXBaseSpecifier* spec, CXXBasePath&) {
                    const auto* rd = spec->getType()->getAsCXXRecordDecl();
                    return rd && rd->getCanonicalDecl() == b;
                },
                paths)) {
            return false;
        }
#if LLVM_VERSION_MAJOR >= 22
        const CanQualType b_ty = context.getCanonicalTagType(b);
#else
        const CanQualType b_ty =
            context.getCanonicalType(context.getRecordType(const_cast<CXXRecordDecl*>(b)));
#endif
        return !paths.isAmbiguous(b_ty);
    }

    // Extract `(obj_key, derived_record, source_record)` from `dynamic_cast<Derived*>(obj)`.
    static bool match_dynamic_cast_ptr(const Expr* expr,
                                       PathKey& obj_out,
                                       const CXXRecordDecl*& derived_out,
                                       const CXXRecordDecl*& source_out) {
        if (!expr) return false;
        expr = strip_trivial(expr);
        const auto* dc = dyn_cast<CXXDynamicCastExpr>(expr);
        if (!dc) return false;
        const QualType dst = dc->getType().getCanonicalType();
        if (!dst->isPointerType()) return false;
        const auto* to_rd = dst->getPointeeCXXRecordDecl();
        if (!to_rd) return false;
        const QualType src = dc->getSubExpr()->getType().getCanonicalType();
        if (!src->isPointerType()) return false;
        const auto* from_rd = src->getPointeeCXXRecordDecl();
        if (!from_rd) return false;
        if (!extract_path_key(dc->getSubExpr(), obj_out)) return false;
        derived_out = to_rd->getCanonicalDecl();
        source_out = from_rd->getCanonicalDecl();
        return true;
    }

    // Match `d == b`, `static_cast<const Base*>(d) == b`, or
    // `dynamic_cast<Derived*>(b) == b` proving the cast result refers to the same
    // base subobject as `b` (ruling out cross-casts from sibling bases).
    bool match_dyncast_identity_eq(const Expr* maybe_dyncast_side,
                                   const Expr* base_side,
                                   const FlowState& state,
                                   PathKey& obj_out,
                                   const CXXRecordDecl*& derived_out) const {
        if (!maybe_dyncast_side || !base_side) return false;
        const QualType cmp_lhs_ty = maybe_dyncast_side->getType().getCanonicalType();
        const QualType cmp_rhs_ty = base_side->getType().getCanonicalType();
        if (!cmp_lhs_ty->isPointerType() || !cmp_rhs_ty->isPointerType()) return false;
        const auto* cmp_lhs_rd = cmp_lhs_ty->getPointeeCXXRecordDecl();
        const auto* cmp_rhs_rd = cmp_rhs_ty->getPointeeCXXRecordDecl();
        if (!cmp_lhs_rd || !cmp_rhs_rd) return false;
        const CXXRecordDecl* base_rd = cmp_lhs_rd->getCanonicalDecl();
        if (base_rd != cmp_rhs_rd->getCanonicalDecl()) return false;

        PathKey base_key;
        const Expr* base_expr = strip_trivial(base_side);
        if (!base_expr || !extract_path_key(base_expr, base_key)) return false;
        const QualType raw_base_ty = base_expr->getType().getCanonicalType();
        if (!raw_base_ty->isPointerType()) return false;
        const auto* raw_base_rd = raw_base_ty->getPointeeCXXRecordDecl();
        if (!raw_base_rd || raw_base_rd->getCanonicalDecl() != base_rd) return false;

        const Expr* cur = maybe_dyncast_side;
        for (unsigned depth = 0; cur && depth < 8; ++depth) {
            cur = strip_trivial(cur);
            if (!cur) return false;
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(cur);
                ice && (ice->getCastKind() == CK_DerivedToBase ||
                        ice->getCastKind() == CK_UncheckedDerivedToBase)) {
                cur = ice->getSubExpr();
                continue;
            }
            if (const auto* sc = dyn_cast<CXXStaticCastExpr>(cur)) {
                const QualType dst = sc->getTypeAsWritten().getCanonicalType();
                const auto* dst_rd = dst->isPointerType() ? dst->getPointeeCXXRecordDecl() : nullptr;
                if (dst_rd && dst_rd->getCanonicalDecl() == base_rd) {
                    cur = sc->getSubExpr();
                    continue;
                }
            }
            break;
        }
        if (!cur) return false;

        PathKey dc_obj;
        const CXXRecordDecl* dc_derived = nullptr;
        const CXXRecordDecl* dc_source = nullptr;
        if (match_dynamic_cast_ptr(cur, dc_obj, dc_derived, dc_source)) {
            if (dc_obj == base_key && dc_source == base_rd &&
                has_unique_base_subobject(dc_derived, base_rd)) {
                obj_out = dc_obj;
                derived_out = dc_derived;
                return true;
            }
            return false;
        }
        if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
            if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                auto it = state.dyn_cast_aliases.find(vd->getCanonicalDecl());
                if (it != state.dyn_cast_aliases.end() && it->second.first == base_key &&
                    has_unique_base_subobject(it->second.second, base_rd)) {
                    obj_out = it->second.first;
                    derived_out = it->second.second;
                    return true;
                }
            }
        }
        return false;
    }

    static bool is_crtp_downcast(const ExplicitCastExpr* cast,
                                 const CXXMethodDecl* method,
                                 const CXXRecordDecl* from_rd,
                                 const CXXRecordDecl* to_rd) {
        if (!isa<CXXStaticCastExpr>(cast) || !method || !from_rd || !to_rd) return false;
        const CXXRecordDecl* parent = method->getParent();
        if (!parent || parent->getCanonicalDecl() != from_rd->getCanonicalDecl()) return false;
        const auto* cts = dyn_cast<ClassTemplateSpecializationDecl>(from_rd->getCanonicalDecl());
        if (!cts) return false;

        // Source expression must be `this` (for pointer cast) or `*this` (for reference cast).
        const Expr* sub = strip_trivial(cast->getSubExpr());
        bool is_this = isa<CXXThisExpr>(sub);
        if (!is_this) {
            if (const auto* uo = dyn_cast<UnaryOperator>(sub); uo && uo->getOpcode() == UO_Deref) {
                is_this = isa<CXXThisExpr>(strip_trivial(uo->getSubExpr()));
            }
        }
        if (!is_this) return false;

        const TemplateArgumentList& args = cts->getTemplateArgs();
        for (unsigned i = 0; i < args.size(); ++i) {
            const TemplateArgument& arg = args[i];
            if (arg.getKind() != TemplateArgument::Type) continue;
            if (const auto* arg_rd = arg.getAsType().getCanonicalType()->getAsCXXRecordDecl()) {
                if (arg_rd->getCanonicalDecl() == to_rd->getCanonicalDecl()) return true;
            }
        }
        return false;
    }

    bool base_offset_is_zero(const CXXRecordDecl* derived, const CXXRecordDecl* base) const {
        if (!derived || !base || !derived->hasDefinition() || !base->hasDefinition()) return false;
        const CXXRecordDecl* target = base->getCanonicalDecl();
        CXXBasePaths paths(/*FindAmbiguities=*/true, /*RecordPaths=*/true,
                           /*DetectVirtual=*/false);
        if (!derived->lookupInBases(
                [target](const CXXBaseSpecifier* spec, CXXBasePath&) {
                    const auto* rd = spec->getType()->getAsCXXRecordDecl();
                    return rd && rd->getCanonicalDecl() == target;
                },
                paths)) {
            return false;
        }
#if LLVM_VERSION_MAJOR >= 22
        const CanQualType target_ty = context.getCanonicalTagType(target);
#else
        const CanQualType target_ty =
            context.getCanonicalType(context.getRecordType(const_cast<CXXRecordDecl*>(target)));
#endif
        if (paths.isAmbiguous(target_ty)) return false;
        auto it = paths.begin();
        if (it == paths.end()) return false;
        if (std::next(it) != paths.end()) return false;
        const CXXBasePath& path = *it;
        CharUnits offset = CharUnits::Zero();
        const CXXRecordDecl* cur = derived;
        for (const CXXBasePathElement& elem : path) {
            if (!elem.Base || elem.Base->isVirtual()) return false;
            const CXXRecordDecl* next = elem.Base->getType()->getAsCXXRecordDecl();
            if (!next || !cur->hasDefinition() || !next->hasDefinition()) return false;
            offset += context.getASTRecordLayout(cur).getBaseClassOffset(next);
            cur = next;
        }
        return offset.isZero();
    }

    bool is_pointer_interconvertible_base(const CXXRecordDecl* base,
                                          const CXXRecordDecl* derived) const {
        if (!base || !derived || !base->hasDefinition() || !derived->hasDefinition()) {
            return false;
        }
        if (!base->isStandardLayout() || !derived->isStandardLayout()) return false;
        return base_offset_is_zero(derived, base);
    }

    // [basic.compound]/4.3: one-way check that `outer*` is unconditionally
    // pointer-interconvertible with a `target` subobject (first non-static data
    // member, or base subobject at offset 0 when `outer` has no non-static data
    // members). Never descends into unions and never allows `inner* -> outer*`.
    bool is_pointer_interconvertible_initial_subobject(const RecordDecl* outer,
                                                       const RecordDecl* target,
                                                       QualType outer_pt,
                                                       QualType target_pt) const {
        if (!outer || !target) return false;
        const bool dst_is_const = target_pt.isConstQualified();
        const bool dst_is_volatile = target_pt.isVolatileQualified();
        if ((outer_pt.isConstQualified() && !dst_is_const) ||
            (outer_pt.isVolatileQualified() && !dst_is_volatile)) {
            return false;
        }
        const TagDecl* target_canon = target->getCanonicalDecl();
        llvm::DenseSet<const CXXRecordDecl*> visited;
        const auto dfs = [&](auto&& self_fn, const RecordDecl* cur, unsigned depth) -> bool {
            if (!cur || depth > 16 || cur->isUnion()) return false;
            const auto* cxx = dyn_cast<CXXRecordDecl>(cur);
            if (!cxx || !cxx->hasDefinition() || cxx->isInvalidDecl() ||
                cxx->isDependentContext() || !cxx->isStandardLayout()) {
                return false;
            }
            if (!visited.insert(cxx->getCanonicalDecl()).second) return false;
            // A standard-layout class with fields can still have a zero-offset
            // pointer-interconvertible base (notably an empty base).
            for (const CXXBaseSpecifier& bs : cxx->bases()) {
                if (bs.isVirtual()) continue;
                const auto* base_cxx = bs.getType()->getAsCXXRecordDecl();
                if (!base_cxx || !is_pointer_interconvertible_base(base_cxx, cxx)) continue;
                if (base_cxx->getCanonicalDecl() == target_canon) return true;
                if (self_fn(self_fn, base_cxx, depth + 1)) return true;
            }
            if (!cxx->field_empty()) {
                const FieldDecl* first = *cxx->field_begin();
                const ASTRecordLayout& layout = context.getASTRecordLayout(cxx);
                if (layout.getFieldCount() == 0 || layout.getFieldOffset(0) != 0) return false;
                const QualType first_ty = first->getType().getCanonicalType();
                if ((first_ty.isConstQualified() && !dst_is_const) ||
                    (first_ty.isVolatileQualified() && !dst_is_volatile)) {
                    return false;
                }
                const RecordDecl* member_rd = first_ty->getAsRecordDecl();
                if (!member_rd) return false;
                if (member_rd->getCanonicalDecl() == target_canon) return true;
                return self_fn(self_fn, member_rd, depth + 1);
            }
            return false;
        };
        return dfs(dfs, outer, 0);
    }

    static bool expr_may_have_call(const Stmt* s) {
        if (!s) return false;
        if (isa<CallExpr>(s) || isa<CXXConstructExpr>(s) || isa<CXXNewExpr>(s) ||
            isa<CXXDeleteExpr>(s) || isa<CXXThrowExpr>(s) || isa<AsmStmt>(s) ||
            isa<LambdaExpr>(s)) {
            return true;
        }
        for (const Stmt* child : s->children()) {
            if (expr_may_have_call(child)) return true;
        }
        return false;
    }

    static bool expr_contains_default_arg(const Expr* e, unsigned depth = 0) {
        for (; e && depth < 16; ++depth) {
            e = e->IgnoreParens();
            if (isa<CXXDefaultArgExpr>(e)) return true;
            if (const auto* fe = dyn_cast<FullExpr>(e)) {
                e = fe->getSubExpr();
                continue;
            }
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
                e = ice->getSubExpr();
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
            break;
        }
        return false;
    }

    static bool is_explicit_void_roundtrip(const Expr* src_expr,
                                           QualType dst_canon,
                                           const ExplicitCastExpr* outer_cast,
                                           const RecordDecl*& from_out,
                                           const RecordDecl*& to_out,
                                           QualType& from_pt_out) {
        if (outer_cast &&
            (isa<CXXDynamicCastExpr>(outer_cast) || isa<CXXConstCastExpr>(outer_cast))) {
            return false;
        }
        if (!dst_canon->isPointerType()) return false;
        const QualType dst_pt = dst_canon->getPointeeType().getCanonicalType().getUnqualifiedType();
        if (is_raw_byte_or_void(dst_pt)) return false;
        const auto* to_rd = dst_pt->getAsRecordDecl();
        if (!to_rd) return false;

        const Expr* cur = strip_trivial(src_expr);
        unsigned depth = 0;
        const Expr* origin = nullptr;
        while (cur && depth < 8) {
            ++depth;
            if (const auto* inner_cast = dyn_cast<ExplicitCastExpr>(cur)) {
                const QualType mid_q = inner_cast->getType().getCanonicalType();
                if (!mid_q->isPointerType() || !mid_q->getPointeeType()->isVoidType()) break;
                origin = inner_cast->getSubExpr()->IgnoreParenImpCasts();
                cur = strip_trivial(origin);
                continue;
            }
            if (const auto* call = dyn_cast<CallExpr>(cur)) {
                const FunctionDecl* callee = call->getDirectCallee();
                if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                    callee->getName() == "bit_cast" && call->getNumArgs() == 1) {
                    const QualType mid_q = call->getType().getCanonicalType();
                    if (!mid_q->isPointerType() || !mid_q->getPointeeType()->isVoidType()) break;
                    origin = call->getArg(0)->IgnoreParenImpCasts();
                    cur = strip_trivial(origin);
                    continue;
                }
            }
            break;
        }
        if (!origin) return false;
        const QualType src_q = origin->getType().getCanonicalType();
        if (!src_q->isPointerType()) return false;
        const QualType src_pt_qual = src_q->getPointeeType().getCanonicalType();
        const QualType src_pt = src_pt_qual.getUnqualifiedType();
        if (is_raw_byte_or_void(src_pt)) return false;
        const auto* from_rd = src_pt->getAsRecordDecl();
        if (!from_rd || from_rd->getCanonicalDecl() == to_rd->getCanonicalDecl()) return false;
        from_out = from_rd;
        to_out = to_rd;
        from_pt_out = src_pt_qual;
        return true;
    }

    void check_cast_types(SourceRange range,
                          QualType dst_canon,
                          const Expr* src_expr,
                          const FlowState& state,
                          const FunctionDecl* fn,
                          const ExplicitCastExpr* explicit_cast,
                          bool is_reinterpret,
                          const char* cast_spelling) {
        if (!src_expr || dst_canon->isDependentType() || src_expr->isTypeDependent()) return;
        if (fn && is_tcb_decl(fn)) return;

        // Catch explicit `Foo* -> void* -> Bar*` round-trips (including C-style,
        // reinterpret_cast, and std::bit_cast) without flagging opaque void* params.
        const RecordDecl* rt_from = nullptr;
        const RecordDecl* rt_to = nullptr;
        QualType rt_from_pt;
        if (is_explicit_void_roundtrip(src_expr, dst_canon, explicit_cast, rt_from, rt_to,
                                       rt_from_pt)) {
            const QualType dst_pt_qual = dst_canon->getPointeeType().getCanonicalType();
            if (!is_pointer_interconvertible_initial_subobject(rt_from, rt_to, rt_from_pt,
                                                               dst_pt_qual)) {
                report(range,
                       "type confusion: cast from '" + rt_from->getNameAsString() + "*' to '" +
                           rt_to->getNameAsString() + "*' through void*");
            }
            return;
        }

        const QualType src_canon = src_expr->getType().getCanonicalType();

        bool is_ptr = false;
        QualType from_pt, to_pt;
        QualType from_pt_qual, to_pt_qual;
        if (dst_canon->isPointerType() && src_canon->isPointerType()) {
            is_ptr = true;
            from_pt_qual = src_canon->getPointeeType().getCanonicalType();
            to_pt_qual = dst_canon->getPointeeType().getCanonicalType();
            from_pt = from_pt_qual.getUnqualifiedType();
            to_pt = to_pt_qual.getUnqualifiedType();
        } else if (dst_canon->isReferenceType() && !src_canon->isPointerType()) {
            from_pt_qual = src_canon.getNonReferenceType().getCanonicalType();
            to_pt_qual = dst_canon->getPointeeType().getCanonicalType();
            from_pt = from_pt_qual.getUnqualifiedType();
            to_pt = to_pt_qual.getUnqualifiedType();
        } else {
            return;
        }

        if (is_raw_byte_or_void(from_pt) || is_raw_byte_or_void(to_pt)) return;
        const RecordDecl* from_rd = from_pt->getAsRecordDecl();
        const RecordDecl* to_rd = to_pt->getAsRecordDecl();
        if (!from_rd || !to_rd) return;
        if (from_rd->getCanonicalDecl() == to_rd->getCanonicalDecl()) return;

        const auto* from_cxx = dyn_cast<CXXRecordDecl>(from_rd);
        const auto* to_cxx = dyn_cast<CXXRecordDecl>(to_rd);
        const bool is_downcast = from_cxx && to_cxx && from_cxx->hasDefinition() &&
                                 to_cxx->hasDefinition() && to_cxx->isDerivedFrom(from_cxx);

        if (is_downcast) {
            if (is_ptr) {
                Expr::EvalResult result;
                if (src_expr->EvaluateAsRValue(result, context) && result.Val.isLValue() &&
                    result.Val.isNullPointer())
                    return;
            }
            if (fn && decl_has_annot_any_redecl(fn, "safecpp.checked_downcast")) return;
            if (explicit_cast && is_crtp_downcast(explicit_cast, current_method, from_cxx, to_cxx)) {
                return;
            }

            PathKey obj_key;
            const Expr* guard_expr = src_expr;
            if (!is_ptr) {
                const Expr* sub = strip_trivial(guard_expr);
                if (const auto* uo = dyn_cast_or_null<UnaryOperator>(sub);
                    uo && uo->getOpcode() == UO_Deref) {
                    const QualType ptr_ty = uo->getSubExpr()->IgnoreParenImpCasts()->getType();
                    if (ptr_ty->isPointerType() &&
                        ptr_ty->getPointeeType().getCanonicalType().getUnqualifiedType() ==
                            from_pt) {
                        guard_expr = uo->getSubExpr();
                    }
                }
            }
            const bool has_key = extract_path_key(guard_expr, obj_key);
            const bool guarded = has_key && state.has_guard_for(obj_key, to_cxx);
            if (guarded) {
                if (is_reinterpret && !base_offset_is_zero(to_cxx, from_cxx)) {
                    report(range,
                           "type confusion: guarded downcast from '" +
                               from_cxx->getNameAsString() + "' to '" + to_cxx->getNameAsString() +
                               "' via " + cast_spelling + " skips base-subobject offset adjustment");
                }
                return;
            }
            const std::string suffix = is_ptr ? "*" : (dst_canon->isRValueReferenceType() ? "&&" : "&");
            report(range,
                   "type confusion: unsafe downcast from '" + from_cxx->getNameAsString() +
                       suffix + "' to '" + to_cxx->getNameAsString() + suffix + "' via " +
                       cast_spelling + " without verified type-tag guard");
            return;
        }

        const bool is_upcast = from_cxx && to_cxx && from_cxx->hasDefinition() &&
                               to_cxx->hasDefinition() && from_cxx->isDerivedFrom(to_cxx);
        if (is_upcast) {
            if (is_reinterpret && !is_pointer_interconvertible_base(to_cxx, from_cxx)) {
                report(range,
                       "type confusion: " + std::string(cast_spelling) + " upcast from '" +
                           from_cxx->getNameAsString() + "' to '" + to_cxx->getNameAsString() +
                           "' is not pointer-interconvertible (or skips base-subobject offset "
                           "adjustment)");
            }
            return;
        }

        if (is_reinterpret) {
            if (is_pointer_interconvertible_initial_subobject(from_rd, to_rd, from_pt_qual,
                                                              to_pt_qual)) {
                return;
            }
            const std::string suffix = is_ptr ? "*" : (dst_canon->isRValueReferenceType() ? "&&" : "&");
            report(range,
                   "type confusion: " + std::string(cast_spelling) + " between unrelated record "
                   "types '" + from_rd->getNameAsString() + suffix + "' and '" +
                       to_rd->getNameAsString() + suffix + "'");
        }
    }

    void check_explicit_cast(const ExplicitCastExpr* cast,
                             const FlowState& state,
                             const FunctionDecl* fn) {
        if (!cast || isa<CXXDynamicCastExpr>(cast) || isa<CXXConstCastExpr>(cast)) return;
        const bool is_reinterpret = isa<CXXReinterpretCastExpr>(cast) ||
                                    isa<BuiltinBitCastExpr>(cast) ||
                                    (isa<CStyleCastExpr>(cast) &&
                                     (cast->getCastKind() == CK_BitCast ||
                                      cast->getCastKind() == CK_LValueBitCast));
        const char* cast_spelling = isa<CXXReinterpretCastExpr>(cast)
                                        ? "reinterpret_cast"
                                        : (isa<BuiltinBitCastExpr>(cast)
                                               ? "__builtin_bit_cast"
                                               : (isa<CStyleCastExpr>(cast) ? "C-style cast"
                                                                            : "static_cast"));
        check_cast_types(cast->getSourceRange(), cast->getTypeAsWritten().getCanonicalType(),
                         cast->getSubExpr(), state, fn, cast, is_reinterpret, cast_spelling);
    }

    static const FunctionProtoType* extract_callee_proto(const CallExpr* call) {
        if (!call || !call->getCallee()) return nullptr;
        const Expr* callee_expr = call->getCallee()->IgnoreParenImpCasts();
        if (const auto* bo = dyn_cast<BinaryOperator>(callee_expr);
            bo && (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI)) {
            callee_expr = bo->getRHS()->IgnoreParenImpCasts();
        }
        QualType ty = callee_expr->getType();
        for (unsigned depth = 0; depth < 8 && !ty.isNull(); ++depth) {
            ty = ty.getCanonicalType();
            if (const auto* fpt = ty->getAs<FunctionProtoType>()) return fpt;
            if (const auto* pt = ty->getAs<PointerType>()) {
                ty = pt->getPointeeType();
                continue;
            }
            if (const auto* mpt = ty->getAs<MemberPointerType>()) {
                ty = mpt->getPointeeType();
                continue;
            }
            if (const auto* rt = ty->getAs<ReferenceType>()) {
                ty = rt->getPointeeType();
                continue;
            }
            break;
        }
        return nullptr;
    }

    void apply_condition(FlowState& state, const Expr* cond, bool polarity) const {
        if (!cond) return;
        cond = strip_trivial(cond);
        if (const auto* uo = dyn_cast<UnaryOperator>(cond)) {
            if (uo->getOpcode() == UO_LNot) {
                apply_condition(state, uo->getSubExpr(), !polarity);
            }
            return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(cond)) {
            const auto op = bo->getOpcode();
            if (op == BO_LAnd || op == BO_LOr) {
                // Clang's CFG already splits short-circuit `&&` / `||` into separate
                // predecessor blocks; never re-apply inner operands after a wrapper
                // (e.g. `(lhs && mutate(p)) == true` or `!(lhs || !mutate(p))`), or
                // invalidated LHS guards would be resurrected.
                return;
            }
            if (op == BO_EQ || op == BO_NE) {
                const bool eq_holds = (op == BO_EQ) ? polarity : !polarity;
                const Expr* lhs = bo->getLHS();
                const Expr* rhs = bo->getRHS();
                bool bval = false;
                if (eval_bool_literal(rhs, bval)) {
                    apply_condition(state, lhs, bval ? eq_holds : !eq_holds);
                    return;
                }
                if (eval_bool_literal(lhs, bval)) {
                    apply_condition(state, rhs, bval ? eq_holds : !eq_holds);
                    return;
                }
                // `dynamic_cast<Derived*>(base) != nullptr` / `d != nullptr`
                if (!eq_holds) {
                    if (is_null_ptr_literal(rhs)) {
                        apply_condition(state, lhs, true);
                        return;
                    }
                    if (is_null_ptr_literal(lhs)) {
                        apply_condition(state, rhs, true);
                        return;
                    }
                }
                // `base->kind == Kind::Derived` or `d == base` /
                // `static_cast<const Base*>(d) == base` / `dynamic_cast<Derived*>(base) == base`
                if (eq_holds) {
                    PathKey obj_key;
                    const CXXRecordDecl* id_derived = nullptr;
                    if (match_dyncast_identity_eq(lhs, rhs, state, obj_key, id_derived) ||
                        match_dyncast_identity_eq(rhs, lhs, state, obj_key, id_derived)) {
                        state.proven_derived[obj_key].insert(id_derived);
                        return;
                    }
                    const EnumConstantDecl* ecd = nullptr;
                    if (extract_enum_const(rhs, ecd) &&
                        extract_tag_object(lhs, state, context, obj_key, ecd)) {
                        state.proven_tags[obj_key].insert(ecd);
                    } else if (extract_enum_const(lhs, ecd) &&
                               extract_tag_object(rhs, state, context, obj_key, ecd)) {
                        state.proven_tags[obj_key].insert(ecd);
                    }
                }
            }
            return;
        }
        // `if (dynamic_cast<Derived*>(base))` — only proves a static downcast from `base`
        // when `Derived` is `final` and contains a unique `Base` subobject (otherwise a
        // cross-cast from a sibling `Other : Base` subobject in `Most : Derived, Other`
        // succeeds while `static_cast<Derived*>(base)` is UB).
        PathKey dc_obj;
        const CXXRecordDecl* dc_derived = nullptr;
        const CXXRecordDecl* dc_source = nullptr;
        if (polarity && match_dynamic_cast_ptr(cond, dc_obj, dc_derived, dc_source)) {
            if (dc_derived->hasAttr<FinalAttr>() &&
                has_unique_base_subobject(dc_derived, dc_source)) {
                state.proven_derived[dc_obj].insert(dc_derived);
            }
            return;
        }
        // `if (d)` where `auto* d = dynamic_cast<Derived*>(base);`
        if (polarity) {
            if (const auto* dre = dyn_cast<DeclRefExpr>(cond)) {
                if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                    auto it = state.dyn_cast_aliases.find(vd->getCanonicalDecl());
                    if (it != state.dyn_cast_aliases.end() &&
                        it->second.second->hasAttr<FinalAttr>()) {
                        state.proven_derived[it->second.first].insert(it->second.second);
                    }
                }
            }
        }
        // `if (base->is_derived())` / `if (is_derived(base))` with SAFECPP_TYPE_GUARD(Derived)
        if (polarity) {
            if (const auto* call = dyn_cast<CallExpr>(cond)) {
                const FunctionDecl* callee = call->getDirectCallee();
                llvm::SmallVector<std::string, 2> guards;
                collect_type_guards(callee, guards);
                if (!guards.empty()) {
                    PathKey obj_key;
                    bool has_obj = false;
                    if (const auto* mc = dyn_cast<CXXMemberCallExpr>(call)) {
                        has_obj = extract_path_key(mc->getImplicitObjectArgument(), obj_key);
                    } else if (call->getNumArgs() >= 1) {
                        has_obj = extract_path_key(call->getArg(0), obj_key);
                    }
                    if (has_obj) {
                        for (const std::string& g : guards) {
                            state.proven_guard_names[obj_key].insert(g);
                        }
                    }
                }
            }
        }
    }

    static bool merge_state_into(FlowState& dst, const FlowState& src, bool first) {
        if (first) {
            dst = src;
            return true;
        }
        bool changed = false;
        const size_t old_local_sz = dst.local_union_keys.size();
        dst.local_union_keys.insert(src.local_union_keys.begin(), src.local_union_keys.end());
        if (dst.local_union_keys.size() != old_local_sz) changed = true;

        std::set<PathKey> all_union_keys;
        for (const auto& kv : dst.unions) all_union_keys.insert(kv.first);
        for (const auto& kv : src.unions) all_union_keys.insert(kv.first);
        for (const PathKey& k : all_union_keys) {
            const bool is_local = dst.local_union_keys.count(k) != 0;
            const UnionState s1 = dst.lookup_union(k, is_local);
            const UnionState s2 = src.lookup_union(k, is_local);
            const UnionState joined = join_union(s1, s2);
            auto it = dst.unions.find(k);
            if (it == dst.unions.end() || it->second != joined) {
                dst.unions[k] = joined;
                changed = true;
            }
        }

        auto intersect_map_of_sets = [&](auto& dm, const auto& sm) {
            for (auto it = dm.begin(); it != dm.end();) {
                auto sit = sm.find(it->first);
                if (sit == sm.end()) {
                    it = dm.erase(it);
                    changed = true;
                    continue;
                }
                for (auto vit = it->second.begin(); vit != it->second.end();) {
                    if (sit->second.count(*vit) == 0) {
                        vit = it->second.erase(vit);
                        changed = true;
                    } else {
                        ++vit;
                    }
                }
                if (it->second.empty()) {
                    it = dm.erase(it);
                    changed = true;
                } else {
                    ++it;
                }
            }
        };
        intersect_map_of_sets(dst.proven_derived, src.proven_derived);
        intersect_map_of_sets(dst.proven_tags, src.proven_tags);
        intersect_map_of_sets(dst.proven_guard_names, src.proven_guard_names);

        auto intersect_aliases = [&](auto& dm, const auto& sm) {
            for (auto it = dm.begin(); it != dm.end();) {
                auto sit = sm.find(it->first);
                if (sit == sm.end() || !(sit->second == it->second)) {
                    it = dm.erase(it);
                    changed = true;
                } else {
                    ++it;
                }
            }
        };
        intersect_aliases(dst.dyn_cast_aliases, src.dyn_cast_aliases);
        intersect_aliases(dst.tag_aliases, src.tag_aliases);
        const size_t old_esc_sz = dst.escaped_roots.size();
        dst.escaped_roots.insert(src.escaped_roots.begin(), src.escaped_roots.end());
        if (dst.escaped_roots.size() != old_esc_sz) changed = true;
        const size_t old_const_sz = dst.const_aliased_roots.size();
        dst.const_aliased_roots.insert(src.const_aliased_roots.begin(),
                                       src.const_aliased_roots.end());
        if (dst.const_aliased_roots.size() != old_const_sz) changed = true;
        return changed;
    }

    static bool expr_contains_glvalue_combinator(const Expr* e, unsigned depth = 0) {
        if (!e || depth > 16) return false;
        e = strip_trivial(e);
        if (!e) return false;
        if (const auto* ec = dyn_cast<ExplicitCastExpr>(e); is_identity_ref_cast(ec)) {
            return expr_contains_glvalue_combinator(ec->getSubExpr(), depth + 1);
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
            if (bo->getOpcode() == BO_Comma) return true;
            if (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI) {
                if (bo->getType()->isSpecificBuiltinType(BuiltinType::BoundMember)) return false;
                return expr_contains_glvalue_combinator(bo->getLHS(), depth + 1);
            }
            return false;
        }
        if (isa<ConditionalOperator>(e) || isa<BinaryConditionalOperator>(e)) return true;
        if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
            const auto ck = ice->getCastKind();
            if (ck == CK_LValueToRValue || ck == CK_ArrayToPointerDecay ||
                ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase) {
                return expr_contains_glvalue_combinator(ice->getSubExpr(), depth + 1);
            }
            return false;
        }
        if (const auto* me = dyn_cast<MemberExpr>(e)) {
            return expr_contains_glvalue_combinator(me->getBase(), depth + 1);
        }
        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
            return expr_contains_glvalue_combinator(ase->getBase(), depth + 1);
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(e);
            uo && (uo->getOpcode() == UO_Deref || uo->getOpcode() == UO_AddrOf)) {
            return expr_contains_glvalue_combinator(uo->getSubExpr(), depth + 1);
        }
        if (const auto* call = dyn_cast<CallExpr>(e); is_std_ref_passthrough_call(call)) {
            return expr_contains_glvalue_combinator(call->getArg(0), depth + 1);
        }
        return false;
    }

    struct GlvalueReadInfo {
        bool allow_cis = true;
        const char* verb = "read";
        llvm::SmallVector<AccessStep, 4> suffix;
    };

    struct PreScan : public RecursiveASTVisitor<PreScan> {
        ASTContext& ctx;
        llvm::DenseSet<const Stmt*> unevaluated;
        llvm::DenseSet<const Expr*> placement_new_addrs;
        llvm::DenseSet<const Expr*> dtor_targets;
        llvm::DenseSet<const Expr*> non_read_union_exprs;
        llvm::DenseSet<const Expr*> own_ctor_default_inits;
        llvm::DenseSet<const Expr*> agg_default_inits;
        llvm::DenseSet<const Expr*> visited_default_exprs;
        llvm::DenseMap<const Expr*, GlvalueReadInfo> glvalue_read_leaves;
        unsigned default_expr_depth = 0;
        bool reference_return = false;
        bool reference_return_const = false;

        explicit PreScan(ASTContext& ctx,
                         bool reference_return = false,
                         bool reference_return_const = false)
            : ctx(ctx), reference_return(reference_return),
              reference_return_const(reference_return_const) {}

        bool VisitReturnStmt(ReturnStmt* stmt) {
            if (reference_return && stmt && stmt->getRetValue() &&
                expr_contains_glvalue_combinator(stmt->getRetValue())) {
                record_glvalue_read_leaves(stmt->getRetValue(), reference_return_const);
            }
            return true;
        }

        static const Expr* strip_glvalue_comma(const Expr* e) {
            for (unsigned depth = 0; e && depth < 16; ++depth) {
                e = strip_trivial(e);
                if (const auto* bo = dyn_cast_or_null<BinaryOperator>(e);
                    bo && bo->getOpcode() == BO_Comma) {
                    e = bo->getRHS();
                    continue;
                }
                break;
            }
            return e;
        }

        bool VisitUnaryOperator(UnaryOperator* uo) {
            if (!uo) return true;
            const auto op = uo->getOpcode();
            const Expr* target = strip_glvalue_comma(uo->getSubExpr());
            if ((op == UO_PreInc || op == UO_PostInc || op == UO_PreDec ||
                 op == UO_PostDec) && expr_contains_glvalue_combinator(target)) {
                record_glvalue_read_leaves(uo->getSubExpr(), /*allow_cis=*/false);
            }
            return true;
        }

        bool VisitCompoundAssignOperator(CompoundAssignOperator* cao) {
            if (!cao) return true;
            const Expr* target = strip_glvalue_comma(cao->getLHS());
            if (expr_contains_glvalue_combinator(target)) {
                record_glvalue_read_leaves(cao->getLHS(), /*allow_cis=*/false);
            }
            return true;
        }

        bool TraverseInitListExpr(InitListExpr* ile) {
            if (!ile) return true;
            if (InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm()) {
                if (!WalkUpFromInitListExpr(sem)) return false;
                for (Stmt* child : sem->children()) {
                    if (!TraverseStmt(child)) return false;
                }
                return true;
            }
            return RecursiveASTVisitor<PreScan>::TraverseInitListExpr(ile);
        }

        bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* e) {
            if (!e || default_expr_depth >= 8) return true;
            Expr* inner = e->getExpr();
            if (!inner || !visited_default_exprs.insert(inner).second) return true;
            ++default_expr_depth;
            const bool ok = TraverseStmt(inner);
            --default_expr_depth;
            return ok;
        }

        bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* e) {
            if (!e || default_expr_depth >= 8) return true;
            Expr* inner = e->getExpr();
            if (!inner || !visited_default_exprs.insert(inner).second) return true;
            ++default_expr_depth;
            const bool ok = TraverseStmt(inner);
            --default_expr_depth;
            return ok;
        }

        void record_glvalue_leaf(const Expr* e,
                                 bool allow_cis,
                                 llvm::ArrayRef<AccessStep> rev_suffix,
                                 const char* verb = "read") {
            const auto* bo_e = dyn_cast<BinaryOperator>(e);
            const bool is_ptrmem =
                bo_e && (bo_e->getOpcode() == BO_PtrMemD || bo_e->getOpcode() == BO_PtrMemI);
            if (rev_suffix.empty() && e->getType()->isPointerType() && !is_ptrmem &&
                !chain_has_union_member(extract_union_chain(e))) {
                return;
            }
            auto [it, inserted] = glvalue_read_leaves.try_emplace(e);
            if (inserted) {
                it->second.allow_cis = allow_cis;
                it->second.verb = verb;
                it->second.suffix.assign(rev_suffix.rbegin(), rev_suffix.rend());
            } else {
                if (!allow_cis) it->second.allow_cis = false;
                if (it->second.suffix.size() != rev_suffix.size()) {
                    it->second.allow_cis = false;
                }
                if (llvm::StringRef(verb) != "read") {
                    it->second.verb = verb;
                }
            }
        }

        void record_glvalue_read_leaves(const Expr* e,
                                        bool allow_cis,
                                        llvm::SmallVectorImpl<AccessStep>& rev_suffix,
                                        bool wrapped = false,
                                        unsigned depth = 0,
                                        const char* verb = "read") {
            if (!e || depth > 16) return;
            e = strip_trivial(e);
            if (!e) return;
            if (const auto* ec = dyn_cast<ExplicitCastExpr>(e); is_identity_ref_cast(ec)) {
                const bool next_allow_cis =
                    allow_cis && is_const_ref_param(ec->getTypeAsWritten());
                record_glvalue_read_leaves(ec->getSubExpr(), next_allow_cis, rev_suffix, wrapped,
                                           depth + 1, verb);
                return;
            }
            if (const auto* call = dyn_cast<CallExpr>(e); is_std_ref_passthrough_call(call)) {
                record_glvalue_read_leaves(call->getArg(0), allow_cis, rev_suffix, wrapped,
                                           depth + 1, verb);
                return;
            }
            if (wrapped && !expr_contains_glvalue_combinator(e)) {
                if (const auto* uo = dyn_cast<UnaryOperator>(e);
                    uo && uo->getOpcode() == UO_AddrOf && !rev_suffix.empty() &&
                    rev_suffix.back().is_deref) {
                    const AccessStep saved = rev_suffix.pop_back_val();
                    record_glvalue_leaf(strip_trivial(uo->getSubExpr()), allow_cis, rev_suffix,
                                        verb);
                    rev_suffix.push_back(saved);
                    return;
                }
                record_glvalue_leaf(e, allow_cis, rev_suffix, verb);
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    record_glvalue_read_leaves(bo->getRHS(), allow_cis, rev_suffix, true,
                                               depth + 1, verb);
                    return;
                }
                if (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI) {
                    if (bo->getType()->isSpecificBuiltinType(BuiltinType::BoundMember)) return;
                    const FieldDecl* fd = resolve_data_member_ptr_field(bo->getRHS());
                    if (fd) {
                        size_t pushed = 0;
                        rev_suffix.push_back({fd, false, false});
                        ++pushed;
                        if (bo->getOpcode() == BO_PtrMemI &&
                            !isa<CXXThisExpr>(bo->getLHS()->IgnoreParenImpCasts())) {
                            rev_suffix.push_back({nullptr, true, false});
                            ++pushed;
                        }
                        record_glvalue_read_leaves(bo->getLHS(), allow_cis, rev_suffix, wrapped,
                                                   depth + 1, verb);
                        rev_suffix.truncate(rev_suffix.size() - pushed);
                    } else if (expr_contains_glvalue_combinator(bo->getLHS())) {
                        QualType lty = bo->getLHS()->getType().getCanonicalType();
                        if (bo->getOpcode() == BO_PtrMemI && lty->isPointerType()) {
                            lty = lty->getPointeeType().getCanonicalType();
                        }
                        llvm::SmallVector<AccessStep, 4> empty;
                        if (const RecordDecl* lrd = lty->getAsRecordDecl(); lrd && lrd->isUnion()) {
                            record_glvalue_leaf(bo, /*allow_cis=*/false, empty, verb);
                        } else {
                            record_glvalue_read_leaves(bo->getLHS(), /*allow_cis=*/false, empty,
                                                       wrapped, depth + 1, verb);
                        }
                    }
                    return;
                }
                return;
            }
            if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
                record_glvalue_read_leaves(co->getTrueExpr(), allow_cis, rev_suffix, true,
                                           depth + 1, verb);
                record_glvalue_read_leaves(co->getFalseExpr(), allow_cis, rev_suffix, true,
                                           depth + 1, verb);
                return;
            }
            if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
                record_glvalue_read_leaves(bco->getCommon(), allow_cis, rev_suffix, true,
                                           depth + 1, verb);
                record_glvalue_read_leaves(bco->getFalseExpr(), allow_cis, rev_suffix, true,
                                           depth + 1, verb);
                return;
            }
            if (const auto* ice = dyn_cast<ImplicitCastExpr>(e)) {
                const auto ck = ice->getCastKind();
                if (ck == CK_LValueToRValue || ck == CK_ArrayToPointerDecay) {
                    record_glvalue_read_leaves(ice->getSubExpr(), allow_cis, rev_suffix, wrapped,
                                               depth + 1, verb);
                    return;
                }
                if (ck == CK_DerivedToBase || ck == CK_UncheckedDerivedToBase) {
                    llvm::SmallVector<const CXXRecordDecl*, 4> path_rds;
                    for (const CXXBaseSpecifier* bs : ice->path()) {
                        if (!bs || bs->isVirtual()) return;
                        const auto* brd = bs->getType().getCanonicalType()->getAsCXXRecordDecl();
                        if (!brd) return;
                        path_rds.push_back(brd->getCanonicalDecl());
                    }
                    const size_t old_sz = rev_suffix.size();
                    for (auto it = path_rds.rbegin(); it != path_rds.rend(); ++it) {
                        rev_suffix.push_back({nullptr, false, false, *it});
                    }
                    record_glvalue_read_leaves(ice->getSubExpr(), allow_cis, rev_suffix, wrapped,
                                               depth + 1, verb);
                    rev_suffix.truncate(old_sz);
                    return;
                }
                return;
            }
            if (const auto* me = dyn_cast<MemberExpr>(e)) {
                const ValueDecl* md = me->getMemberDecl();
                const size_t old_sz = rev_suffix.size();
                if (const auto* ifd = dyn_cast<IndirectFieldDecl>(md)) {
                    llvm::SmallVector<const FieldDecl*, 4> chain;
                    for (const NamedDecl* nd : ifd->chain()) {
                        if (const auto* fd = dyn_cast<FieldDecl>(nd)) {
                            chain.push_back(fd->getCanonicalDecl());
                        } else {
                            return;
                        }
                    }
                    for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
                        rev_suffix.push_back({*it, false, false});
                    }
                } else if (const auto* fd = dyn_cast<FieldDecl>(md)) {
                    rev_suffix.push_back({fd->getCanonicalDecl(), false, false});
                } else {
                    return;
                }
                if (me->isArrow() && !isa<CXXThisExpr>(me->getBase()->IgnoreParenImpCasts())) {
                    rev_suffix.push_back({nullptr, true, false});
                }
                record_glvalue_read_leaves(me->getBase(), allow_cis, rev_suffix, wrapped,
                                           depth + 1, verb);
                rev_suffix.truncate(old_sz);
                return;
            }
            if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
                rev_suffix.push_back({nullptr, false, true});
                record_glvalue_read_leaves(ase->getBase(), allow_cis, rev_suffix, wrapped,
                                           depth + 1, verb);
                rev_suffix.pop_back();
                return;
            }
            if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
                if (uo->getOpcode() == UO_Deref) {
                    if (!isa<CXXThisExpr>(uo->getSubExpr()->IgnoreParenImpCasts())) {
                        rev_suffix.push_back({nullptr, true, false});
                        record_glvalue_read_leaves(uo->getSubExpr(), allow_cis, rev_suffix,
                                                   wrapped, depth + 1, verb);
                        rev_suffix.pop_back();
                    } else {
                        record_glvalue_read_leaves(uo->getSubExpr(), allow_cis, rev_suffix,
                                                   wrapped, depth + 1, verb);
                    }
                    return;
                }
                if (uo->getOpcode() == UO_AddrOf && !rev_suffix.empty() &&
                    rev_suffix.back().is_deref) {
                    const AccessStep saved = rev_suffix.pop_back_val();
                    record_glvalue_read_leaves(uo->getSubExpr(), allow_cis, rev_suffix, wrapped,
                                               depth + 1, verb);
                    rev_suffix.push_back(saved);
                    return;
                }
                return;
            }
        }

        void record_glvalue_read_leaves(const Expr* e, bool allow_cis) {
            llvm::SmallVector<AccessStep, 4> rev_suffix;
            record_glvalue_read_leaves(e, allow_cis, rev_suffix, false, 0);
        }

        void mark_subtree_unevaluated(Stmt* s) {
            if (!s) return;
            unevaluated.insert(s);
            for (Stmt* child : s->children()) {
                mark_subtree_unevaluated(child);
            }
        }

        bool TraverseConceptDecl(ConceptDecl*) { return true; }
        bool TraverseRequiresExpr(RequiresExpr* e) {
            mark_subtree_unevaluated(e);
            return true;
        }
        bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* e) {
            if (e && !e->isArgumentType()) mark_subtree_unevaluated(e->getArgumentExpr());
            return true;
        }
        bool TraverseCXXNoexceptExpr(CXXNoexceptExpr* e) {
            if (e) mark_subtree_unevaluated(e->getOperand());
            return true;
        }
        bool TraverseDecltypeTypeLoc(DecltypeTypeLoc tl, bool = true) {
            if (const auto* dt = tl.getTypePtr()) mark_subtree_unevaluated(dt->getUnderlyingExpr());
            return true;
        }
        bool TraverseDecltypeType(DecltypeType* t, bool = true) {
            if (t) mark_subtree_unevaluated(t->getUnderlyingExpr());
            return true;
        }
        bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc tl, bool = true) {
            if (const auto* tt = tl.getTypePtr()) mark_subtree_unevaluated(tt->getUnderlyingExpr());
            return true;
        }
        bool TraverseTypeOfExprType(TypeOfExprType* t, bool = true) {
            if (t) mark_subtree_unevaluated(t->getUnderlyingExpr());
            return true;
        }
        bool TraverseCXXTypeidExpr(CXXTypeidExpr* e) {
            if (e && !e->isTypeOperand() && !e->isPotentiallyEvaluated()) {
                mark_subtree_unevaluated(e->getExprOperand());
            }
            return true;
        }
        bool TraverseIfStmt(IfStmt* stmt) {
            if (!stmt) return true;
            if (stmt->isConsteval()) {
                Stmt* dead = stmt->isNonNegatedConsteval() ? stmt->getThen() : stmt->getElse();
                mark_subtree_unevaluated(dead);
                Stmt* live = stmt->isNonNegatedConsteval() ? stmt->getElse() : stmt->getThen();
                return !live || TraverseStmt(live);
            }
            if (stmt->isConstexpr()) {
                if (auto sel = stmt->getNondiscardedCase(ctx)) {
                    if (stmt->getInit() && !TraverseStmt(stmt->getInit())) return false;
                    if (stmt->getConditionVariableDeclStmt() &&
                        !TraverseStmt(stmt->getConditionVariableDeclStmt()))
                        return false;
                    Stmt* dead = (*sel == stmt->getThen()) ? stmt->getElse() : stmt->getThen();
                    mark_subtree_unevaluated(dead);
                    return !*sel || TraverseStmt(*sel);
                }
            }
            return RecursiveASTVisitor<PreScan>::TraverseIfStmt(stmt);
        }
        bool TraverseCallExpr(CallExpr* call) {
            if (call && call->isUnevaluatedBuiltinCall(ctx)) {
                mark_subtree_unevaluated(call);
                return true;
            }
            return RecursiveASTVisitor<PreScan>::TraverseCallExpr(call);
        }

        bool VisitCXXNewExpr(CXXNewExpr* ne) {
            if (ne && ne->getNumPlacementArgs() == 1 &&
                is_identity_placement_new(ne->getOperatorNew())) {
                const Expr* arg = ne->getPlacementArg(0);
                if (arg) {
                    const Expr* stripped = strip_placement_arg(arg);
                    placement_new_addrs.insert(stripped);
                    if (const auto* uo = dyn_cast<UnaryOperator>(stripped);
                        uo && uo->getOpcode() == UO_AddrOf) {
                        non_read_union_exprs.insert(uo->getSubExpr()->IgnoreParens());
                    } else if (const auto* call = dyn_cast<CallExpr>(stripped);
                               call &&
                               call->getBuiltinCallee() == Builtin::BI__builtin_addressof &&
                               call->getNumArgs() == 1) {
                        non_read_union_exprs.insert(call->getArg(0)->IgnoreParens());
                    }
                }
            }
            return true;
        }

        bool VisitCXXPseudoDestructorExpr(CXXPseudoDestructorExpr* pd) {
            if (pd && pd->getBase()) {
                const Expr* base = pd->getBase();
                dtor_targets.insert(base->IgnoreParens());
                if (expr_contains_glvalue_combinator(base)) {
                    llvm::SmallVector<AccessStep, 4> rev_suffix;
                    record_glvalue_read_leaves(base, /*allow_cis=*/false, rev_suffix, false, 0,
                                               "destroy");
                }
            }
            return true;
        }

        bool VisitCXXMemberCallExpr(CXXMemberCallExpr* mc) {
            if (!mc) return true;
            const CXXMethodDecl* md = mc->getMethodDecl();
            const bool is_dtor = (md && isa<CXXDestructorDecl>(md));
            const Expr* obj = mc->getImplicitObjectArgument();
            if (is_dtor && obj) {
                dtor_targets.insert(obj->IgnoreParens());
            }
            if (obj && expr_contains_glvalue_combinator(obj)) {
                llvm::SmallVector<AccessStep, 4> rev_suffix;
                const Expr* callee = strip_trivial(mc->getCallee());
                bool is_arrow = false;
                if (const auto* me = dyn_cast_or_null<MemberExpr>(callee)) {
                    is_arrow = me->isArrow();
                } else if (const auto* bo = dyn_cast_or_null<BinaryOperator>(callee)) {
                    is_arrow = (bo->getOpcode() == BO_PtrMemI);
                }
                if (is_arrow && !isa<CXXThisExpr>(obj->IgnoreParenImpCasts())) {
                    rev_suffix.push_back({nullptr, true, false});
                }
                record_glvalue_read_leaves(obj, /*allow_cis=*/false, rev_suffix, false, 0,
                                           is_dtor ? "destroy" : "read");
            }
            return true;
        }

        bool VisitImplicitCastExpr(ImplicitCastExpr* ice) {
            if (ice && ice->getCastKind() == CK_LValueToRValue) {
                record_glvalue_read_leaves(ice->getSubExpr(), /*allow_cis=*/true);
            }
            return true;
        }

        bool VisitBuiltinBitCastExpr(BuiltinBitCastExpr* bbce) {
            if (const Expr* sub = direct_bitcast_glvalue_source(bbce)) {
                record_glvalue_read_leaves(sub, /*allow_cis=*/true);
            }
            return true;
        }

        bool VisitCallExpr(CallExpr* call) {
            if (!call) return true;
            if (call->getBuiltinCallee() == Builtin::BI__builtin_addressof) return true;
            if (const auto* oce = dyn_cast<CXXOperatorCallExpr>(call);
                oce && oce->getOperator() == OO_Equal && oce->getNumArgs() == 2) {
                const auto* md = dyn_cast_or_null<CXXMethodDecl>(oce->getDirectCallee());
                if (!md || (md->isTrivial() &&
                            (md->isCopyAssignmentOperator() || md->isMoveAssignmentOperator()))) {
                    return true;
                }
            }
            const FunctionDecl* callee = call->getDirectCallee();
            const FunctionProtoType* proto = callee ? nullptr : extract_callee_proto(call);
            unsigned param_offset = 0;
            if (isa<CXXOperatorCallExpr>(call)) {
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                    md && !md->isStatic()) {
                    param_offset = 1;
                }
            }
            for (unsigned i = param_offset; i < call->getNumArgs(); ++i) {
                QualType ptype;
                if (callee && (i - param_offset) < callee->getNumParams()) {
                    ptype = callee->getParamDecl(i - param_offset)->getType();
                } else if (proto && i < proto->getNumParams()) {
                    ptype = proto->getParamType(i);
                }
                if (!ptype.isNull() && ptype->isReferenceType()) {
                    const Expr* arg = call->getArg(i);
                    if (arg && expr_contains_glvalue_combinator(arg)) {
                        record_glvalue_read_leaves(arg, is_const_ref_param(ptype));
                    }
                }
            }
            return true;
        }

        void record_aggregate_ref_inits(QualType ty, llvm::ArrayRef<Expr*> inits) {
            ty = ty.getCanonicalType().getUnqualifiedType();
            const RecordDecl* rd = ty->getAsRecordDecl();
            if (!rd || !rd->isCompleteDefinition() || rd->isUnion()) return;

            size_t idx = 0;
            if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
                idx = cxx->getNumBases();
            }
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isBitField() && !fd->getDeclName()) continue;
                if (idx >= inits.size()) break;
                const Expr* field_init = inits[idx++];
                if (const auto* die = dyn_cast_or_null<CXXDefaultInitExpr>(field_init)) {
                    if (own_ctor_default_inits.count(die) == 0) {
                        agg_default_inits.insert(die);
                    }
                }
                const QualType ftype = fd->getType().getCanonicalType();
                if (!ftype->isReferenceType() || !field_init) continue;
                const Expr* target = field_init;
                for (unsigned d = 0; target && d < 8; ++d) {
                    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(target)) {
                        target = die->getExpr();
                        continue;
                    }
                    break;
                }
                if (target && expr_contains_glvalue_combinator(target)) {
                    record_glvalue_read_leaves(target, is_const_ref_param(ftype));
                }
            }
        }

        bool VisitInitListExpr(InitListExpr* ile) {
            if (!ile) return true;
            if (ile->isSyntacticForm() && ile->getSemanticForm()) {
                ile = ile->getSemanticForm();
            }
            record_aggregate_ref_inits(ile->getType(), ile->inits());
            return true;
        }

        bool VisitCXXParenListInitExpr(CXXParenListInitExpr* plie) {
            if (!plie) return true;
            record_aggregate_ref_inits(plie->getType(), plie->getInitExprs());
            return true;
        }

        bool VisitDeclStmt(DeclStmt* ds) {
            if (!ds) return true;
            for (Decl* d : ds->decls()) {
                const auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) continue;
                const QualType vtype = vd->getType().getCanonicalType();
                const Expr* init = vd->getInit();
                if (!vtype->isReferenceType() || !init) continue;
                if (expr_contains_glvalue_combinator(init)) {
                    record_glvalue_read_leaves(init, is_const_ref_param(vtype));
                }
            }
            return true;
        }

        bool VisitCXXConstructExpr(CXXConstructExpr* ce) {
            if (!ce) return true;
            const CXXConstructorDecl* cd = ce->getConstructor();
            if (!cd) return true;
            if (ce->getNumArgs() == 1 && cd->isCopyOrMoveConstructor()) {
                const bool is_const =
                    cd->getNumParams() == 0 || is_const_ref_param(cd->getParamDecl(0)->getType());
                record_glvalue_read_leaves(ce->getArg(0), is_const);
                return true;
            }
            for (unsigned i = 0; i < ce->getNumArgs() && i < cd->getNumParams(); ++i) {
                const QualType ptype = cd->getParamDecl(i)->getType();
                if (ptype->isReferenceType()) {
                    const Expr* arg = ce->getArg(i);
                    if (arg && expr_contains_glvalue_combinator(arg)) {
                        record_glvalue_read_leaves(arg, is_const_ref_param(ptype));
                    }
                }
            }
            return true;
        }

        bool VisitCXXOperatorCallExpr(CXXOperatorCallExpr* oce) {
            if (!oce || oce->getNumArgs() == 0) return true;
            const auto* md = dyn_cast_or_null<CXXMethodDecl>(oce->getDirectCallee());
            const bool is_trivial_copy_or_move_assign =
                oce->getOperator() == OO_Equal && oce->getNumArgs() == 2 &&
                (!md || (md->isTrivial() &&
                         (md->isCopyAssignmentOperator() || md->isMoveAssignmentOperator())));
            if (is_trivial_copy_or_move_assign) {
                const bool is_const = !md || md->getNumParams() == 0 ||
                                      is_const_ref_param(md->getParamDecl(0)->getType());
                record_glvalue_read_leaves(oce->getArg(1), is_const);
                return true;
            }
            if (md && !md->isStatic() && expr_contains_glvalue_combinator(oce->getArg(0))) {
                llvm::SmallVector<AccessStep, 4> rev_suffix;
                record_glvalue_read_leaves(oce->getArg(0), /*allow_cis=*/false, rev_suffix, false,
                                           0, "read");
            }
            return true;
        }
    };

    static const Expr* strip_placement_arg(const Expr* e) {
        while (e) {
            e = strip_trivial(e);
            if (const auto* ice = dyn_cast_or_null<ImplicitCastExpr>(e);
                ice && ice->getCastKind() == CK_BitCast) {
                e = ice->getSubExpr();
                continue;
            }
            break;
        }
        return e;
    }

    // Returns true only when `op_new` is guaranteed to return its supplied placement
    // pointer unchanged with no side effects (reserved global placement operator new,
    // or a freestanding two-parameter `void*` overload whose body is literally `return p;`).
    static bool is_identity_placement_new(const FunctionDecl* op_new) {
        if (!op_new || op_new->isDeleted() || op_new->isVariadic()) return false;
        if (op_new->isReservedGlobalPlacementOperator()) return true;
        const FunctionDecl* def = nullptr;
        if (!op_new->hasBody(def) || !def || def->getNumParams() != 2) return false;
        if (!def->getReturnType()->isVoidPointerType()) return false;
        const ParmVarDecl* ptr_param = def->getParamDecl(1);
        if (!ptr_param || !ptr_param->getType()->isVoidPointerType()) return false;
        const auto* body = dyn_cast_or_null<CompoundStmt>(def->getBody());
        if (!body || body->size() != 1) return false;
        const auto* rs = dyn_cast<ReturnStmt>(body->body_front());
        if (!rs || !rs->getRetValue()) return false;
        const Expr* ret = rs->getRetValue()->IgnoreParens();
        while (const auto* ice = dyn_cast<ImplicitCastExpr>(ret)) {
            if (ice->getCastKind() != CK_NoOp && ice->getCastKind() != CK_LValueToRValue) {
                return false;
            }
            ret = ice->getSubExpr()->IgnoreParens();
        }
        const auto* dre = dyn_cast<DeclRefExpr>(ret);
        return dre && dre->getDecl()->getCanonicalDecl() == ptr_param->getCanonicalDecl();
    }

    static bool match_placement_new_target(const CXXNewExpr* ne, const Expr*& target_out) {
        if (!ne || ne->getNumPlacementArgs() != 1 ||
            !is_identity_placement_new(ne->getOperatorNew())) {
            return false;
        }
        const Expr* arg = strip_placement_arg(ne->getPlacementArg(0));
        if (!arg) return false;
        auto set_definite_target = [&](const Expr* target) {
            target = strip_trivial(target);
            for (unsigned depth = 0; depth < 16; ++depth) {
                const auto* comma = dyn_cast_or_null<BinaryOperator>(target);
                if (!comma || comma->getOpcode() != BO_Comma) break;
                target = strip_trivial(comma->getRHS());
            }
            if (expr_contains_glvalue_combinator(target)) return false;
            target_out = target;
            return true;
        };
        if (const auto* uo = dyn_cast<UnaryOperator>(arg); uo && uo->getOpcode() == UO_AddrOf) {
            return set_definite_target(uo->getSubExpr());
        }
        if (const auto* call = dyn_cast<CallExpr>(arg);
            call && call->getBuiltinCallee() == Builtin::BI__builtin_addressof &&
            call->getNumArgs() == 1) {
            return set_definite_target(call->getArg(0));
        }
        return false;
    }

    static bool is_const_ref_param(QualType param_type) {
        return param_type->isLValueReferenceType() &&
               param_type.getNonReferenceType().isConstQualified();
    }

    static bool is_const_ptr_param(QualType param_type) {
        return param_type->isPointerType() && param_type->getPointeeType().isConstQualified();
    }

    class StmtFlow : public RecursiveASTVisitor<StmtFlow> {
        TypeConfusionVisitor& self;
        const FunctionDecl* fn;
        FlowState& state;
        bool diagnose;
        const llvm::DenseSet<const Stmt*>& cfg_stmts;
        const PreScan& pre;
        const Stmt* root_stmt;
        bool suppress_nested = false;
        unsigned default_expr_depth = 0;
        bool has_aggregate_prefix = false;
        PathKey aggregate_prefix;
        llvm::DenseMap<const CXXNewExpr*,
                       llvm::SmallVector<std::pair<size_t, UnionState>, 4>>
            placement_pre_write_states;

        bool skip_cfg_child(Stmt* s) const {
            return !suppress_nested && s && s != root_stmt && cfg_stmts.count(s) != 0;
        }

        static const Expr* unwrap_std_move_forward(const Expr* e) {
            for (unsigned depth = 0; e && depth < 8; ++depth) {
                e = strip_trivial(e);
                if (const auto* call = dyn_cast_or_null<CallExpr>(e);
                    is_std_ref_passthrough_call(call)) {
                    e = call->getArg(0);
                    continue;
                }
                break;
            }
            return e;
        }

        static const Expr* strip_glvalue_comma(const Expr* e) {
            for (unsigned d = 0; e && d < 16; ++d) {
                e = strip_trivial(e);
                if (const auto* bo = dyn_cast_or_null<BinaryOperator>(e);
                    bo && bo->getOpcode() == BO_Comma) {
                    e = bo->getRHS();
                    continue;
                }
                break;
            }
            return e;
        }

        void invalidate_glvalue_targets(const Expr* e, unsigned depth = 0) {
            if (!e || depth > 16) return;
            e = unwrap_std_move_forward(e);
            if (!e) return;
            if (const auto* ec = dyn_cast<ExplicitCastExpr>(e);
                ec && ec->getTypeAsWritten()->isReferenceType()) {
                invalidate_glvalue_targets(ec->getSubExpr(), depth + 1);
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    invalidate_glvalue_targets(bo->getRHS(), depth + 1);
                    return;
                }
                if (bo->isAssignmentOp()) {
                    invalidate_glvalue_targets(bo->getLHS(), depth + 1);
                    return;
                }
                if (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI) {
                    invalidate_glvalue_targets(bo->getLHS(), depth + 1);
                    return;
                }
            }
            if (const auto* oce = dyn_cast<CXXOperatorCallExpr>(e);
                oce && oce->getOperator() == OO_Equal && oce->getNumArgs() == 2) {
                invalidate_glvalue_targets(oce->getArg(0), depth + 1);
                return;
            }
            if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
                invalidate_glvalue_targets(co->getTrueExpr(), depth + 1);
                invalidate_glvalue_targets(co->getFalseExpr(), depth + 1);
                return;
            }
            if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
                invalidate_glvalue_targets(bco->getCommon(), depth + 1);
                invalidate_glvalue_targets(bco->getFalseExpr(), depth + 1);
                return;
            }
            PathKey key;
            const bool has_key = extract_path_key(e, key);
            if (has_key) {
                if (key.fields.empty() && key.root) {
                    state.invalidate_var_aliases(key.root);
                }
                state.invalidate_union_prefix(key);
                state.invalidate_guards_prefix(key);
            }
            const UnionAccessChain chain = extract_union_chain(e);
            if (chain_has_union_member(chain) && chain.has_root) {
                for (size_t i = 0; i < chain.steps.size(); ++i) {
                    if (chain.steps[i].field && chain.steps[i].field->getParent() &&
                        chain.steps[i].field->getParent()->isUnion()) {
                        PathKey ukey;
                        ukey.root = chain.is_this_root ? nullptr : chain.root;
                        bool ok = true;
                        for (size_t j = 0; j < i; ++j) {
                            if (chain.steps[j].is_array_elem) {
                                ok = false;
                                break;
                            }
                            ukey.fields.push_back(chain.steps[j].as_key_decl());
                        }
                        if (ok) state.invalidate_union_prefix(ukey);
                        break;
                    }
                }
            }
            if (!has_key && !chain.has_root) {
                if (const auto* me = dyn_cast<MemberExpr>(e)) {
                    invalidate_glvalue_targets(me->getBase(), depth + 1);
                } else if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
                    invalidate_glvalue_targets(ase->getBase(), depth + 1);
                } else if (const auto* uo = dyn_cast<UnaryOperator>(e);
                           uo && uo->getOpcode() == UO_Deref) {
                    invalidate_glvalue_targets(uo->getSubExpr(), depth + 1);
                }
            }
        }

        void invalidate_escaped_expr(const Expr* e, unsigned depth = 0) {
            if (!e || depth > 16) return;
            e = unwrap_std_move_forward(e);
            if (!e) return;
            if (const auto* ec = dyn_cast<ExplicitCastExpr>(e);
                ec && ec->getTypeAsWritten()->isReferenceType()) {
                invalidate_escaped_expr(ec->getSubExpr(), depth + 1);
                return;
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    invalidate_escaped_expr(bo->getRHS(), depth + 1);
                    return;
                }
                if (bo->isAssignmentOp()) {
                    invalidate_escaped_expr(bo->getLHS(), depth + 1);
                    return;
                }
                if (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI) {
                    invalidate_escaped_expr(bo->getLHS(), depth + 1);
                    return;
                }
            }
            if (const auto* oce = dyn_cast<CXXOperatorCallExpr>(e);
                oce && oce->getOperator() == OO_Equal && oce->getNumArgs() == 2) {
                invalidate_escaped_expr(oce->getArg(0), depth + 1);
                return;
            }
            if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
                invalidate_escaped_expr(co->getTrueExpr(), depth + 1);
                invalidate_escaped_expr(co->getFalseExpr(), depth + 1);
                return;
            }
            if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
                invalidate_escaped_expr(bco->getCommon(), depth + 1);
                invalidate_escaped_expr(bco->getFalseExpr(), depth + 1);
                return;
            }
            PathKey key;
            const bool has_key = extract_path_key(e, key);
            if (has_key) {
                if (key.root != nullptr) {
                    state.escaped_roots.insert(key.root);
                    if (key.fields.empty()) state.invalidate_var_aliases(key.root);
                }
                state.invalidate_union_prefix(key);
                state.invalidate_guards_prefix(key);
            }
            const UnionAccessChain chain = extract_union_chain(e);
            if (chain.has_root && !has_key && !chain_has_union_member(chain)) {
                PathKey prefix;
                prefix.root = chain.is_this_root ? nullptr : chain.root;
                bool prefix_ok = true;
                for (const AccessStep& st : chain.steps) {
                    if (st.is_array_elem) {
                        prefix_ok = false;
                        break;
                    }
                    prefix.fields.push_back(st.as_key_decl());
                }
                if (prefix_ok) {
                    if (!chain.is_this_root && chain.root != nullptr) {
                        state.escaped_roots.insert(chain.root);
                        if (prefix.fields.empty()) state.invalidate_var_aliases(chain.root);
                    }
                    state.invalidate_union_prefix(prefix);
                    state.invalidate_guards_prefix(prefix);
                }
            }
            if (chain_has_union_member(chain) && chain.has_root) {
                if (!chain.is_this_root && chain.root != nullptr) {
                    state.escaped_roots.insert(chain.root);
                }
                for (size_t i = 0; i < chain.steps.size(); ++i) {
                    if (chain.steps[i].field && chain.steps[i].field->getParent() &&
                        chain.steps[i].field->getParent()->isUnion()) {
                        PathKey ukey;
                        ukey.root = chain.is_this_root ? nullptr : chain.root;
                        bool ok = true;
                        for (size_t j = 0; j < i; ++j) {
                            if (chain.steps[j].is_array_elem) {
                                ok = false;
                                break;
                            }
                            ukey.fields.push_back(chain.steps[j].as_key_decl());
                        }
                        if (ok) state.invalidate_union_prefix(ukey);
                        break;
                    }
                }
            }
            if (!has_key && !chain.has_root) {
                if (const auto* me = dyn_cast<MemberExpr>(e)) {
                    invalidate_escaped_expr(me->getBase(), depth + 1);
                } else if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
                    invalidate_escaped_expr(ase->getBase(), depth + 1);
                }
            }
        }

    public:
        void set_aggregate_prefix(PathKey prefix) {
            has_aggregate_prefix = true;
            aggregate_prefix = std::move(prefix);
        }

        void process_reference_binding(const Expr* init, QualType vtype) {
            if (!init || !vtype->isReferenceType()) return;
            const QualType ref_ty = vtype.getNonReferenceType();
            const bool is_const = ref_ty.isConstQualified();
            const bool exposes_mut = is_const && type_exposes_mutable_union(ref_ty);
            const Expr* target = vtype->isRValueReferenceType()
                                     ? unwrap_ref_cast_expr(init)
                                     : init;
            if (diagnose && target && !expr_contains_glvalue_combinator(target) &&
                pre.glvalue_read_leaves.count(strip_trivial(target)) == 0) {
                self.check_union_access(target, state, is_const, "read", init->getSourceRange());
            }
            if ((!is_const || exposes_mut) && target) {
                invalidate_escaped_expr(target);
            } else if (is_const && target) {
                record_const_alias(target);
            }
        }

        StmtFlow(TypeConfusionVisitor& self,
                 const FunctionDecl* fn,
                 FlowState& state,
                 bool diagnose,
                 const llvm::DenseSet<const Stmt*>& cfg_stmts,
                 const PreScan& pre,
                 const Stmt* root_stmt)
            : self(self),
              fn(fn),
              state(state),
              diagnose(diagnose),
              cfg_stmts(cfg_stmts),
              pre(pre),
              root_stmt(root_stmt) {}

        bool shouldTraversePostOrder() const { return cfg_stmts.empty(); }

        void apply_ref_binding_effects(const Expr* target, bool is_const, bool exposes_mut) {
            if (!target) return;
            if (!is_const || exposes_mut) {
                invalidate_escaped_expr(target);
            } else {
                record_const_alias(target);
            }
        }

        void check_glvalue_read_leaf(Stmt* s) {
            if (!diagnose || suppress_nested) return;
            if (const auto* e = dyn_cast<Expr>(s)) {
                auto it = pre.glvalue_read_leaves.find(e);
                if (it != pre.glvalue_read_leaves.end() &&
                    pre.non_read_union_exprs.count(e->IgnoreParens()) == 0 &&
                    pre.dtor_targets.count(e->IgnoreParens()) == 0) {
                    self.check_union_access(e, state, it->second.allow_cis, it->second.verb,
                                            e->getSourceRange(), it->second.suffix);
                }
            }
        }

        bool TraverseStmt(Stmt* s) {
            if (!s || pre.unevaluated.count(s) != 0) return true;
            if (!cfg_stmts.empty() && isa<CXXDefaultInitExpr>(s) &&
                pre.agg_default_inits.count(cast<Expr>(s)) != 0) {
                return true;
            }
            if (skip_cfg_child(s)) return true;
            if (const auto* ret = dyn_cast<ReturnStmt>(s);
                ret && fn->getReturnType()->isReferenceType() && ret->getRetValue() &&
                expr_contains_glvalue_combinator(ret->getRetValue())) {
                llvm::DenseSet<const Stmt*> no_cfg_stmts;
                StmtFlow return_flow(self, fn, state, diagnose, no_cfg_stmts, pre,
                                     ret->getRetValue());
                return_flow.suppress_nested = suppress_nested;
                return return_flow.TraverseStmt(const_cast<Expr*>(ret->getRetValue()));
            }
            // In linear-AST mode (namespace-scope and static-local initializers),
            // fork and join branch states instead of executing both arms sequentially,
            // and sequence assignment operands (RHS before LHS, matching C++17)
            // before applying the write effect.
            if (cfg_stmts.empty()) {
                if (const auto* bo = dyn_cast<BinaryOperator>(s); bo && bo->isAssignmentOp()) {
                    if (!TraverseStmt(bo->getRHS())) return false;
                    if (!TraverseStmt(bo->getLHS())) return false;
                    if (const auto* cao = dyn_cast<CompoundAssignOperator>(bo)) {
                        VisitCompoundAssignOperator(const_cast<CompoundAssignOperator*>(cao));
                    } else if (bo->getOpcode() == BO_Assign) {
                        VisitBinaryOperator(const_cast<BinaryOperator*>(bo));
                    }
                    check_glvalue_read_leaf(s);
                    return true;
                }
                if (auto* oce = dyn_cast<CXXOperatorCallExpr>(s);
                    oce && oce->getOperator() == OO_Equal && oce->getNumArgs() == 2) {
                    if (!TraverseStmt(oce->getCallee())) return false;
                    if (!TraverseStmt(oce->getArg(1))) return false;
                    if (!TraverseStmt(oce->getArg(0))) return false;
                    VisitCallExpr(oce);
                    check_glvalue_read_leaf(s);
                    return true;
                }
                if (const auto* co = dyn_cast<ConditionalOperator>(s)) {
                    if (!TraverseStmt(co->getCond())) return false;
                    bool const_val = false;
                    const bool is_const =
                        co->getCond() && !co->getCond()->isValueDependent() &&
                        !co->getCond()->isTypeDependent() &&
                        !co->getCond()->HasSideEffects(self.context) &&
                        co->getCond()->EvaluateAsBooleanCondition(const_val, self.context);
                    if (is_const) {
                        return TraverseStmt(const_val ? co->getTrueExpr() : co->getFalseExpr());
                    }
                    FlowState f_state = state;
                    self.apply_condition(state, co->getCond(), true);
                    self.apply_condition(f_state, co->getCond(), false);
                    if (!TraverseStmt(co->getTrueExpr())) return false;
                    StmtFlow f_flow(self, fn, f_state, diagnose, cfg_stmts, pre, root_stmt);
                    f_flow.suppress_nested = suppress_nested;
                    if (!f_flow.TraverseStmt(co->getFalseExpr())) return false;
                    merge_state_into(state, f_state, /*first=*/false);
                    return true;
                }
                if (const auto* bco = dyn_cast<BinaryConditionalOperator>(s)) {
                    if (!TraverseStmt(bco->getCommon())) return false;
                    FlowState f_state = state;
                    self.apply_condition(state, bco->getCommon(), true);
                    self.apply_condition(f_state, bco->getCommon(), false);
                    StmtFlow f_flow(self, fn, f_state, diagnose, cfg_stmts, pre, root_stmt);
                    f_flow.suppress_nested = suppress_nested;
                    if (!f_flow.TraverseStmt(bco->getFalseExpr())) return false;
                    merge_state_into(state, f_state, /*first=*/false);
                    return true;
                }
                if (const auto* bo = dyn_cast<BinaryOperator>(s);
                    bo && (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr)) {
                    const bool is_and = (bo->getOpcode() == BO_LAnd);
                    if (!TraverseStmt(bo->getLHS())) return false;
                    bool const_val = false;
                    const bool is_const =
                        bo->getLHS() && !bo->getLHS()->isValueDependent() &&
                        !bo->getLHS()->isTypeDependent() &&
                        !bo->getLHS()->HasSideEffects(self.context) &&
                        bo->getLHS()->EvaluateAsBooleanCondition(const_val, self.context);
                    if (is_const) {
                        if ((is_and && const_val) || (!is_and && !const_val)) {
                            return TraverseStmt(bo->getRHS());
                        }
                        return true;
                    }
                    FlowState rhs_state = state;
                    self.apply_condition(rhs_state, bo->getLHS(), is_and);
                    StmtFlow rhs_flow(self, fn, rhs_state, diagnose, cfg_stmts, pre, root_stmt);
                    rhs_flow.suppress_nested = suppress_nested;
                    if (!rhs_flow.TraverseStmt(bo->getRHS())) return false;
                    merge_state_into(state, rhs_state, /*first=*/false);
                    return true;
                }
            }
            if (!cfg_stmts.empty()) {
                if (auto* uo = dyn_cast<UnaryOperator>(s); uo && uo->getOpcode() == UO_AddrOf) {
                    if (!TraverseStmt(uo->getSubExpr())) return false;
                    VisitUnaryOperator(uo);
                    check_glvalue_read_leaf(s);
                    return true;
                }
                if (auto* ce = dyn_cast<CallExpr>(s)) {
                    bool has_default_arg = false;
                    for (const Expr* arg : ce->arguments()) {
                        if (expr_contains_default_arg(arg)) {
                            has_default_arg = true;
                            break;
                        }
                    }
                    if (has_default_arg) {
                        if (ce->getCallee() && !TraverseStmt(ce->getCallee())) return false;
                        for (Expr* arg : ce->arguments()) {
                            if (arg && !TraverseStmt(arg)) return false;
                        }
                        VisitCallExpr(ce);
                        check_glvalue_read_leaf(s);
                        return true;
                    }
                }
                if (auto* ctor = dyn_cast<CXXConstructExpr>(s)) {
                    bool has_default_arg = false;
                    for (const Expr* arg : ctor->arguments()) {
                        if (expr_contains_default_arg(arg)) {
                            has_default_arg = true;
                            break;
                        }
                    }
                    if (has_default_arg) {
                        for (Expr* arg : ctor->arguments()) {
                            if (arg && !TraverseStmt(arg)) return false;
                        }
                        VisitCXXConstructExpr(ctor);
                        check_glvalue_read_leaf(s);
                        return true;
                    }
                }
            }
            const bool ok = RecursiveASTVisitor<StmtFlow>::TraverseStmt(s);
            check_glvalue_read_leaf(s);
            return ok;
        }

        bool TraverseConceptDecl(ConceptDecl*) { return true; }
        template <typename WalkFn>
        bool traverse_aggregate_inits(QualType ty, llvm::ArrayRef<Expr*> inits, WalkFn&& walk_done) {
            ty = ty.getCanonicalType().getUnqualifiedType();
            const RecordDecl* rd = ty->getAsRecordDecl();
            const auto* cxx = dyn_cast_or_null<CXXRecordDecl>(rd);
            bool has_def_init = false;
            if (rd && rd->isCompleteDefinition() && !rd->isUnion()) {
                for (Expr* fi : inits) {
                    if (fi && isa<CXXDefaultInitExpr>(fi) &&
                        pre.own_ctor_default_inits.count(fi) == 0) {
                        has_def_init = true;
                        break;
                    }
                }
            }
            if (!has_def_init) {
                if (!has_aggregate_prefix || !rd || rd->isUnion()) {
                    for (Expr* fi : inits) {
                        if (fi && !TraverseStmt(fi)) return false;
                    }
                    return walk_done();
                }
                size_t idx = cxx ? cxx->getNumBases() : 0;
                if (cxx) {
                    size_t base_idx = 0;
                    for (const CXXBaseSpecifier& base : cxx->bases()) {
                        if (base_idx >= inits.size()) break;
                        Expr* bi = inits[base_idx++];
                        if (!bi) continue;
                        const bool had_prefix = has_aggregate_prefix;
                        const PathKey saved_prefix = aggregate_prefix;
                        const RecordDecl* base_rd =
                            base.getType().getCanonicalType()->getAsRecordDecl();
                        if (had_prefix && base_rd) {
                            aggregate_prefix.fields.push_back(base_rd->getCanonicalDecl());
                        }
                        if (!TraverseStmt(bi)) {
                            has_aggregate_prefix = had_prefix;
                            aggregate_prefix = saved_prefix;
                            return false;
                        }
                        if (had_prefix && base_rd && record_contains_union(base_rd)) {
                            self.seed_union_from_init(state, aggregate_prefix, base.getType(), bi,
                                                      false, false, 0);
                        }
                        has_aggregate_prefix = had_prefix;
                        aggregate_prefix = saved_prefix;
                    }
                }
                if (rd) {
                    for (const FieldDecl* fd : rd->fields()) {
                        if (fd->isBitField() && !fd->getDeclName()) continue;
                        if (idx >= inits.size()) break;
                        Expr* fi = inits[idx++];
                        if (!fi) continue;
                        const bool had_prefix = has_aggregate_prefix;
                        const PathKey saved_prefix = aggregate_prefix;
                        if (has_aggregate_prefix) {
                            aggregate_prefix.fields.push_back(fd->getCanonicalDecl());
                        }
                        if (!TraverseStmt(fi)) return false;
                        const RecordDecl* field_rd =
                            fd->getType().getCanonicalType()->getAsRecordDecl();
                        if (had_prefix && field_rd && record_contains_union(field_rd)) {
                            self.seed_union_from_init(state, aggregate_prefix, fd->getType(), fi,
                                                      false, false, 0);
                        }
                        has_aggregate_prefix = had_prefix;
                        aggregate_prefix = saved_prefix;
                    }
                }
                return walk_done();
            }

            // Aggregate contains at least one default member initializer whose `this`
            // refers to the aggregate under construction rather than the enclosing method's
            // `this`. Evaluate explicit initializers against the enclosing `this` and
            // default member initializers in declaration order against `agg_this`.
            std::map<PathKey, UnionState> saved_outer_unions, agg_unions;
            std::map<PathKey, std::set<const CXXRecordDecl*>> saved_outer_derived, agg_derived;
            std::map<PathKey, std::set<const EnumConstantDecl*>> saved_outer_tags, agg_tags;
            std::map<PathKey, std::set<std::string>> saved_outer_guards, agg_guards;
            auto extract_this = [](auto& m, auto& out) {
                out.clear();
                for (auto it = m.begin(); it != m.end();) {
                    if (it->first.root == nullptr) {
                        out.insert(*it);
                        it = m.erase(it);
                    } else {
                        ++it;
                    }
                }
            };
            auto restore_this = [](auto& m, const auto& saved) {
                for (auto it = m.begin(); it != m.end();) {
                    if (it->first.root == nullptr) {
                        it = m.erase(it);
                    } else {
                        ++it;
                    }
                }
                m.insert(saved.begin(), saved.end());
            };
            const uint64_t pre_union_epoch = state.deref_union_inval_epoch;
            const uint64_t pre_guard_epoch = state.deref_guard_inval_epoch;
            extract_this(state.unions, saved_outer_unions);
            extract_this(state.proven_derived, saved_outer_derived);
            extract_this(state.proven_tags, saved_outer_tags);
            extract_this(state.proven_guard_names, saved_outer_guards);
            const bool prev_skip_this = self.skip_this_root;
            bool saw_call = false;
            bool ok = true;

            size_t idx = 0;
            if (cxx) {
                for (const CXXBaseSpecifier& base : cxx->bases()) {
                    if (idx >= inits.size()) break;
                    Expr* bi = inits[idx++];
                    if (!bi) continue;
                    if (!saw_call && state.deref_union_inval_epoch == pre_union_epoch) {
                        restore_this(state.unions, saved_outer_unions);
                    } else {
                        restore_this(state.unions, std::map<PathKey, UnionState>{});
                    }
                    if (!saw_call && state.deref_guard_inval_epoch == pre_guard_epoch) {
                        restore_this(state.proven_derived, saved_outer_derived);
                        restore_this(state.proven_tags, saved_outer_tags);
                        restore_this(state.proven_guard_names, saved_outer_guards);
                    } else {
                        restore_this(state.proven_derived,
                                     std::map<PathKey, std::set<const CXXRecordDecl*>>{});
                        restore_this(state.proven_tags,
                                     std::map<PathKey, std::set<const EnumConstantDecl*>>{});
                        restore_this(state.proven_guard_names,
                                     std::map<PathKey, std::set<std::string>>{});
                    }
                    self.skip_this_root = prev_skip_this;
                    const bool had_prefix = has_aggregate_prefix;
                    const PathKey saved_prefix = aggregate_prefix;
                    const RecordDecl* base_rd = base.getType().getCanonicalType()->getAsRecordDecl();
                    if (had_prefix && base_rd) {
                        aggregate_prefix.fields.push_back(base_rd->getCanonicalDecl());
                    }
                    if (!TraverseStmt(bi)) {
                        ok = false;
                        has_aggregate_prefix = had_prefix;
                        aggregate_prefix = saved_prefix;
                        break;
                    }
                    if (expr_may_have_call(bi)) saw_call = true;
                    if (base_rd && record_contains_union(base_rd)) {
                        if (had_prefix) {
                            self.seed_union_from_init(state, aggregate_prefix, base.getType(), bi,
                                                      false, false, 0, &state);
                        }
                        PathKey this_base_prefix;
                        this_base_prefix.fields.push_back(base_rd->getCanonicalDecl());
                        FlowState this_base_state;
                        self.seed_union_from_init(this_base_state, this_base_prefix,
                                                  base.getType(), bi, false, false, 0, &state);
                        agg_unions.insert(this_base_state.unions.begin(),
                                          this_base_state.unions.end());
                    }
                    extract_this(state.unions, saved_outer_unions);
                    extract_this(state.proven_derived, saved_outer_derived);
                    extract_this(state.proven_tags, saved_outer_tags);
                    extract_this(state.proven_guard_names, saved_outer_guards);
                    has_aggregate_prefix = had_prefix;
                    aggregate_prefix = saved_prefix;
                }
            }

            if (ok) {
                for (const FieldDecl* fd : rd->fields()) {
                    if (fd->isBitField() && !fd->getDeclName()) continue;
                    if (idx >= inits.size()) break;
                    Expr* fi = inits[idx++];
                    if (!fi) continue;
                    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(fi);
                        die && pre.own_ctor_default_inits.count(die) == 0 &&
                        default_expr_depth < 8) {
                        if (Expr* inner = const_cast<Expr*>(die->getExpr())) {
                            restore_this(state.unions, agg_unions);
                            restore_this(state.proven_derived, agg_derived);
                            restore_this(state.proven_tags, agg_tags);
                            restore_this(state.proven_guard_names, agg_guards);
                            self.skip_this_root = false;
                            const llvm::DenseSet<const Stmt*> empty_cfg;
                            StmtFlow inner_flow(self, fn, state, diagnose, empty_cfg, pre, inner);
                            inner_flow.suppress_nested = suppress_nested;
                            inner_flow.default_expr_depth = default_expr_depth + 1;
                            if (!inner_flow.TraverseStmt(inner)) {
                                ok = false;
                                break;
                            }
                            if (fd->getType()->isReferenceType()) {
                                inner_flow.process_reference_binding(
                                    inner, fd->getType().getCanonicalType());
                            }
                            if (expr_may_have_call(inner)) saw_call = true;
                            const RecordDecl* default_field_rd =
                                fd->getType().getCanonicalType()->getAsRecordDecl();
                            if (has_aggregate_prefix && default_field_rd &&
                                record_contains_union(default_field_rd)) {
                                PathKey field_prefix = aggregate_prefix;
                                field_prefix.fields.push_back(fd->getCanonicalDecl());
                                self.seed_union_from_init(state, field_prefix, fd->getType(), fi,
                                                          false, false, 0);
                            }
                            extract_this(state.unions, agg_unions);
                            extract_this(state.proven_derived, agg_derived);
                            extract_this(state.proven_tags, agg_tags);
                            extract_this(state.proven_guard_names, agg_guards);
                        }
                    } else {
                        if (!saw_call && state.deref_union_inval_epoch == pre_union_epoch) {
                            restore_this(state.unions, saved_outer_unions);
                        } else {
                            restore_this(state.unions, std::map<PathKey, UnionState>{});
                        }
                        if (!saw_call && state.deref_guard_inval_epoch == pre_guard_epoch) {
                            restore_this(state.proven_derived, saved_outer_derived);
                            restore_this(state.proven_tags, saved_outer_tags);
                            restore_this(state.proven_guard_names, saved_outer_guards);
                        } else {
                            restore_this(state.proven_derived,
                                         std::map<PathKey, std::set<const CXXRecordDecl*>>{});
                            restore_this(state.proven_tags,
                                         std::map<PathKey, std::set<const EnumConstantDecl*>>{});
                            restore_this(state.proven_guard_names,
                                         std::map<PathKey, std::set<std::string>>{});
                        }
                        self.skip_this_root = prev_skip_this;
                        const bool had_prefix = has_aggregate_prefix;
                        const PathKey saved_prefix = aggregate_prefix;
                        if (has_aggregate_prefix) {
                            aggregate_prefix.fields.push_back(fd->getCanonicalDecl());
                        }
                        if (!TraverseStmt(fi)) {
                            ok = false;
                            has_aggregate_prefix = had_prefix;
                            aggregate_prefix = saved_prefix;
                            break;
                        }
                        const RecordDecl* explicit_field_rd =
                            fd->getType().getCanonicalType()->getAsRecordDecl();
                        if (had_prefix && explicit_field_rd &&
                            record_contains_union(explicit_field_rd)) {
                            self.seed_union_from_init(state, aggregate_prefix, fd->getType(), fi,
                                                      false, false, 0);
                        }
                        has_aggregate_prefix = had_prefix;
                        aggregate_prefix = saved_prefix;
                        if (expr_may_have_call(fi)) saw_call = true;
                        extract_this(state.unions, saved_outer_unions);
                        extract_this(state.proven_derived, saved_outer_derived);
                        extract_this(state.proven_tags, saved_outer_tags);
                        extract_this(state.proven_guard_names, saved_outer_guards);
                    }
                    if (const RecordDecl* frd = fd->getType().getCanonicalType()->getAsRecordDecl();
                        frd && record_contains_union(frd)) {
                        FlowState agg_state;
                        agg_state.unions = agg_unions;
                        FlowState copy_src_state = state;
                        const auto* die = dyn_cast<CXXDefaultInitExpr>(fi);
                        const bool is_default_init = die &&
                                                     pre.own_ctor_default_inits.count(die) == 0 &&
                                                     default_expr_depth < 8;
                        const auto& source_this_unions =
                            is_default_init ? agg_unions : saved_outer_unions;
                        copy_src_state.unions.insert(source_this_unions.begin(),
                                                     source_this_unions.end());
                        PathKey fkey;
                        fkey.root = nullptr;
                        fkey.fields.push_back(fd->getCanonicalDecl());
                        self.seed_union_from_init(agg_state, fkey, fd->getType(), fi, false, false,
                                                  0, &copy_src_state);
                        agg_unions = agg_state.unions;
                    }
                }
            }

            self.skip_this_root = prev_skip_this;
            if (ok) {
                if (!saw_call && state.deref_union_inval_epoch == pre_union_epoch) {
                    restore_this(state.unions, saved_outer_unions);
                }
                if (!saw_call && state.deref_guard_inval_epoch == pre_guard_epoch) {
                    restore_this(state.proven_derived, saved_outer_derived);
                    restore_this(state.proven_tags, saved_outer_tags);
                    restore_this(state.proven_guard_names, saved_outer_guards);
                }
                if (!walk_done()) ok = false;
            }
            restore_this(state.unions, std::map<PathKey, UnionState>{});
            restore_this(state.proven_derived,
                         std::map<PathKey, std::set<const CXXRecordDecl*>>{});
            restore_this(state.proven_tags,
                         std::map<PathKey, std::set<const EnumConstantDecl*>>{});
            restore_this(state.proven_guard_names,
                         std::map<PathKey, std::set<std::string>>{});
            if (!saw_call && state.deref_union_inval_epoch == pre_union_epoch) {
                state.unions.insert(saved_outer_unions.begin(), saved_outer_unions.end());
            }
            if (!saw_call && state.deref_guard_inval_epoch == pre_guard_epoch) {
                state.proven_derived.insert(saved_outer_derived.begin(), saved_outer_derived.end());
                state.proven_tags.insert(saved_outer_tags.begin(), saved_outer_tags.end());
                state.proven_guard_names.insert(saved_outer_guards.begin(),
                                                saved_outer_guards.end());
            }
            if (!ok) return false;
            return true;
        }

        bool TraverseInitListExpr(InitListExpr* ile) {
            if (!ile) return true;
            if (InitListExpr* sem = ile->isSemanticForm() ? ile : ile->getSemanticForm()) {
                return traverse_aggregate_inits(sem->getType(), sem->inits(),
                                                [&]() { return WalkUpFromInitListExpr(sem); });
            }
            return RecursiveASTVisitor<StmtFlow>::TraverseInitListExpr(ile);
        }

        bool TraverseCXXParenListInitExpr(CXXParenListInitExpr* plie) {
            if (!plie) return true;
            return traverse_aggregate_inits(plie->getType(), plie->getInitExprs(),
                                            [&]() { return WalkUpFromCXXParenListInitExpr(plie); });
        }

        bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr* e) {
            if (!e || default_expr_depth >= 8) return true;
            Expr* inner = e->getExpr();
            if (!inner) return true;
            const llvm::DenseSet<const Stmt*> empty_cfg;
            const bool is_own = pre.own_ctor_default_inits.count(e) != 0;
            if (is_own) {
                StmtFlow inner_flow(self, fn, state, diagnose, empty_cfg, pre, inner);
                inner_flow.suppress_nested = suppress_nested;
                inner_flow.default_expr_depth = default_expr_depth + 1;
                return inner_flow.TraverseStmt(inner);
            }
            // Aggregate default member initializer: `this` refers to the aggregate,
            // not the enclosing method's `this`, so mask `root == nullptr` facts while
            // still propagating mutations/reads on globals and other reachable objects.
            std::map<PathKey, UnionState> saved_unions;
            std::map<PathKey, std::set<const CXXRecordDecl*>> saved_derived;
            std::map<PathKey, std::set<const EnumConstantDecl*>> saved_tags;
            std::map<PathKey, std::set<std::string>> saved_guards;
            auto extract_this_entries = [](auto& m, auto& out) {
                for (auto it = m.begin(); it != m.end();) {
                    if (it->first.root == nullptr) {
                        out.insert(*it);
                        it = m.erase(it);
                    } else {
                        ++it;
                    }
                }
            };
            auto erase_this_entries = [](auto& m) {
                for (auto it = m.begin(); it != m.end();) {
                    if (it->first.root == nullptr) {
                        it = m.erase(it);
                    } else {
                        ++it;
                    }
                }
            };
            extract_this_entries(state.unions, saved_unions);
            extract_this_entries(state.proven_derived, saved_derived);
            extract_this_entries(state.proven_tags, saved_tags);
            extract_this_entries(state.proven_guard_names, saved_guards);
            const uint64_t pre_union_epoch = state.deref_union_inval_epoch;
            const uint64_t pre_guard_epoch = state.deref_guard_inval_epoch;
            const bool prev_skip_this = self.skip_this_root;
            self.skip_this_root = true;
            StmtFlow inner_flow(self, fn, state, diagnose, empty_cfg, pre, inner);
            inner_flow.suppress_nested = suppress_nested;
            inner_flow.default_expr_depth = default_expr_depth + 1;
            const bool ok = inner_flow.TraverseStmt(inner);
            self.skip_this_root = prev_skip_this;
            erase_this_entries(state.unions);
            erase_this_entries(state.proven_derived);
            erase_this_entries(state.proven_tags);
            erase_this_entries(state.proven_guard_names);
            const bool may_call = expr_may_have_call(inner);
            if (!may_call && state.deref_union_inval_epoch == pre_union_epoch) {
                state.unions.insert(saved_unions.begin(), saved_unions.end());
            }
            if (!may_call && state.deref_guard_inval_epoch == pre_guard_epoch) {
                state.proven_derived.insert(saved_derived.begin(), saved_derived.end());
                state.proven_tags.insert(saved_tags.begin(), saved_tags.end());
                state.proven_guard_names.insert(saved_guards.begin(), saved_guards.end());
            }
            return ok;
        }

        bool TraverseCXXDefaultArgExpr(CXXDefaultArgExpr* e) {
            if (!e || default_expr_depth >= 8) return true;
            Expr* inner = e->getExpr();
            if (!inner) return true;
            const llvm::DenseSet<const Stmt*> empty_cfg;
            StmtFlow inner_flow(self, fn, state, diagnose, empty_cfg, pre, inner);
            inner_flow.suppress_nested = suppress_nested;
            inner_flow.default_expr_depth = default_expr_depth + 1;
            return inner_flow.TraverseStmt(inner);
        }
        bool TraverseLambdaExpr(LambdaExpr* le) {
            if (!le) return true;
            // Linear initializer analysis has no CFG statement for an init-capture,
            // so evaluate those expressions here. Lambda bodies are not evaluated
            // when the closure is constructed and remain excluded from this walk.
            if (cfg_stmts.empty()) {
                for (Expr* init : le->capture_inits()) {
                    if (init && !TraverseStmt(init)) return false;
                }
            }
            // Capturing a union or guarded pointer by non-const reference (or by const
            // reference/pointer when it exposes a mutable union) escapes it.
            for (const LambdaCapture& cap : le->captures()) {
                if (cap.capturesVariable() && cap.getCaptureKind() == LCK_ByRef) {
                    if (const auto* vd = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                        const QualType vt = vd->getType().getNonReferenceType();
                        if (!vt.isConstQualified() || type_exposes_mutable_union(vt)) {
                            PathKey k;
                            k.root = vd->getCanonicalDecl();
                            state.escaped_roots.insert(k.root);
                            state.invalidate_union_prefix(k);
                            state.invalidate_guards_prefix(k);
                            if (vd->isInitCapture() && vd->getInit()) {
                                invalidate_escaped_expr(vd->getInit());
                            }
                        } else {
                            state.const_aliased_roots.insert(vd->getCanonicalDecl());
                            if (vd->isInitCapture() && vd->getInit()) {
                                record_const_alias(vd->getInit());
                            }
                        }
                    }
                } else if (cap.capturesVariable() && cap.getCaptureKind() == LCK_ByCopy) {
                    if (const auto* vd = dyn_cast_or_null<VarDecl>(cap.getCapturedVar());
                        vd && vd->isInitCapture() && vd->getInit()) {
                        const QualType vt = vd->getType().getNonReferenceType();
                        if (vt->isPointerType() &&
                            (!vt->getPointeeType().isConstQualified() ||
                             type_exposes_mutable_union(vt->getPointeeType()))) {
                            const Expr* ie = strip_trivial(vd->getInit());
                            if (const auto* uo = dyn_cast_or_null<UnaryOperator>(ie);
                                uo && uo->getOpcode() == UO_AddrOf) {
                                invalidate_escaped_expr(uo->getSubExpr());
                            } else {
                                invalidate_escaped_expr(ie);
                            }
                        }
                    }
                } else if (cap.capturesThis()) {
                    PathKey k;
                    k.root = nullptr;
                    state.invalidate_union_prefix(k);
                    state.invalidate_guards_prefix(k);
                }
            }
            return true;
        }

        void record_const_alias(const Expr* e, unsigned depth = 0) {
            if (!e || depth > 16) return;
            e = unwrap_std_move_forward(e);
            if (!e) return;
            if (const auto* uo = dyn_cast_or_null<UnaryOperator>(e);
                uo && uo->getOpcode() == UO_AddrOf) {
                e = unwrap_std_move_forward(uo->getSubExpr());
            } else if (const auto* call = dyn_cast_or_null<CallExpr>(e);
                       call && call->getBuiltinCallee() == Builtin::BI__builtin_addressof &&
                       call->getNumArgs() == 1) {
                e = unwrap_std_move_forward(call->getArg(0));
            }
            if (!e) return;
            if (const auto* ec = dyn_cast<ExplicitCastExpr>(e)) {
                const QualType dst_w = ec->getTypeAsWritten().getCanonicalType();
                if (dst_w->isReferenceType() || dst_w->isPointerType()) {
                    record_const_alias(ec->getSubExpr(), depth + 1);
                    return;
                }
            }
            if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
                if (bo->getOpcode() == BO_Comma) {
                    record_const_alias(bo->getRHS(), depth + 1);
                    return;
                }
                if (bo->isAssignmentOp()) {
                    record_const_alias(bo->getLHS(), depth + 1);
                    return;
                }
                if (bo->getOpcode() == BO_PtrMemD || bo->getOpcode() == BO_PtrMemI) {
                    record_const_alias(bo->getLHS(), depth + 1);
                    return;
                }
            }
            if (const auto* oce = dyn_cast<CXXOperatorCallExpr>(e);
                oce && oce->getOperator() == OO_Equal && oce->getNumArgs() == 2) {
                record_const_alias(oce->getArg(0), depth + 1);
                return;
            }
            if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
                record_const_alias(co->getTrueExpr(), depth + 1);
                record_const_alias(co->getFalseExpr(), depth + 1);
                return;
            }
            if (const auto* bco = dyn_cast<BinaryConditionalOperator>(e)) {
                record_const_alias(bco->getCommon(), depth + 1);
                record_const_alias(bco->getFalseExpr(), depth + 1);
                return;
            }
            PathKey key;
            const bool has_key = extract_path_key(e, key);
            if (has_key && key.root != nullptr) {
                state.const_aliased_roots.insert(key.root);
            }
            const UnionAccessChain chain = extract_union_chain(e);
            if (chain.has_root && !chain.is_this_root && chain.root != nullptr) {
                state.const_aliased_roots.insert(chain.root);
            }
            if (!has_key && !chain.has_root) {
                if (const auto* me = dyn_cast<MemberExpr>(e)) {
                    record_const_alias(me->getBase(), depth + 1);
                } else if (const auto* ase = dyn_cast<ArraySubscriptExpr>(e)) {
                    record_const_alias(ase->getBase(), depth + 1);
                }
            }
        }

        void invalidate_const_removal(const Expr* sub) {
            invalidate_escaped_expr(sub);
            PathKey key;
            const bool direct_non_alias =
                extract_path_key(unwrap_std_move_forward(sub), key) && key.root != nullptr &&
                key.fields.empty() && !key.root->getType()->isReferenceType() &&
                !key.root->getType()->isPointerType();
            if (!direct_non_alias) {
                for (const VarDecl* vd : state.const_aliased_roots) {
                    state.escaped_roots.insert(vd);
                    PathKey k;
                    k.root = vd;
                    state.invalidate_union_prefix(k);
                    state.invalidate_guards_prefix(k);
                }
                state.invalidate_all_deref_unions();
                state.invalidate_all_deref_guards();
            }
        }

        bool VisitExplicitCastExpr(ExplicitCastExpr* cast) {
            if (diagnose && !suppress_nested) {
                self.check_explicit_cast(cast, state, fn);
                if (const Expr* sub =
                        direct_bitcast_glvalue_source(dyn_cast_or_null<BuiltinBitCastExpr>(cast))) {
                    if (pre.non_read_union_exprs.count(sub->IgnoreParens()) == 0 &&
                        pre.dtor_targets.count(sub->IgnoreParens()) == 0 &&
                        !expr_contains_glvalue_combinator(sub) &&
                        pre.glvalue_read_leaves.count(strip_trivial(sub)) == 0 &&
                        !is_std_ref_passthrough_call(dyn_cast<CallExpr>(strip_trivial(sub)))) {
                        self.check_union_access(sub, state, /*allow_cis=*/true, "read",
                                                cast->getSourceRange());
                    }
                }
            }
            if (cast && !isa<CXXDynamicCastExpr>(cast) && !isa<CXXConstCastExpr>(cast) &&
                cast_removes_const(cast->getTypeAsWritten(), cast->getSubExpr())) {
                invalidate_const_removal(cast->getSubExpr());
            }
            return true;
        }

        bool VisitCXXConstCastExpr(CXXConstCastExpr* cc) {
            if (!cc) return true;
            if (cast_removes_const(cc->getTypeAsWritten(), cc->getSubExpr())) {
                invalidate_const_removal(cc->getSubExpr());
            } else {
                invalidate_escaped_expr(cc->getSubExpr());
            }
            return true;
        }

        static const Expr* unwrap_ref_cast_expr(const Expr* e) {
            for (unsigned depth = 0; e && depth < 8; ++depth) {
                e = strip_trivial(e);
                if (const auto* sc = dyn_cast<CXXStaticCastExpr>(e)) {
                    e = sc->getSubExpr();
                    continue;
                }
                if (const auto* csc = dyn_cast<CStyleCastExpr>(e)) {
                    e = csc->getSubExpr();
                    continue;
                }
                if (const auto* call = dyn_cast<CallExpr>(e)) {
                    const FunctionDecl* callee = call->getDirectCallee();
                    if (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                        (callee->getName() == "move" || callee->getName() == "forward") &&
                        call->getNumArgs() == 1) {
                        e = call->getArg(0);
                        continue;
                    }
                }
                break;
            }
            return e;
        }

        struct SelfInitScanner : RecursiveASTVisitor<SelfInitScanner> {
            ASTContext& ctx;
            const VarDecl* canon;
            const PreScan& pre;
            bool refs_self = false;
            bool mutates_self = false;
            bool in_mutating = false;

            SelfInitScanner(ASTContext& ctx, const VarDecl* canon, const PreScan& pre)
                : ctx(ctx), canon(canon), pre(pre) {}

            bool TraverseStmt(Stmt* s) {
                if (!s || pre.unevaluated.count(s) != 0) return true;
                // Classify mutating operations directly in `TraverseStmt` because
                // `RecursiveASTVisitor` dispatches by concrete subclass (so overriding
                // `TraverseCallExpr`, `TraverseCXXConstructExpr`, or
                // `TraverseBinaryOperator` would miss `CXXMemberCallExpr`,
                // `CXXOperatorCallExpr`, `UserDefinedLiteral`,
                // `CXXTemporaryObjectExpr`, and `CompoundAssignOperator`).
                if (const auto* call = dyn_cast<CallExpr>(s)) {
                    if (call->isUnevaluatedBuiltinCall(ctx)) return true;
                    const FunctionDecl* callee = call->getDirectCallee();
                    const bool is_pure =
                        call->getBuiltinCallee() == Builtin::BI__builtin_addressof ||
                        is_std_ref_passthrough_call(call) ||
                        (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                         callee->getName() == "addressof" && call->getNumArgs() == 1);
                    if (is_pure) {
                        return RecursiveASTVisitor<SelfInitScanner>::TraverseStmt(s);
                    }
                    const bool prev = in_mutating;
                    in_mutating = true;
                    const bool ok = RecursiveASTVisitor<SelfInitScanner>::TraverseStmt(s);
                    in_mutating = prev;
                    return ok;
                }
                if (const auto* ce = dyn_cast<CXXConstructExpr>(s)) {
                    const CXXConstructorDecl* cd = ce->getConstructor();
                    if (cd && cd->isCopyOrMoveConstructor() && cd->isTrivial()) {
                        return RecursiveASTVisitor<SelfInitScanner>::TraverseStmt(s);
                    }
                    const bool prev = in_mutating;
                    in_mutating = true;
                    const bool ok = RecursiveASTVisitor<SelfInitScanner>::TraverseStmt(s);
                    in_mutating = prev;
                    return ok;
                }
                if (isa<CXXNewExpr>(s) || isa<StmtExpr>(s)) {
                    const bool prev = in_mutating;
                    in_mutating = true;
                    const bool ok = RecursiveASTVisitor<SelfInitScanner>::TraverseStmt(s);
                    in_mutating = prev;
                    return ok;
                }
                if (const auto* bo = dyn_cast<BinaryOperator>(s); bo && bo->isAssignmentOp()) {
                    const bool prev = in_mutating;
                    in_mutating = true;
                    const bool lhs_ok = TraverseStmt(bo->getLHS());
                    in_mutating = prev;
                    if (!lhs_ok) return false;
                    return TraverseStmt(bo->getRHS());
                }
                if (const auto* uo = dyn_cast<UnaryOperator>(s);
                    uo && uo->isIncrementDecrementOp()) {
                    const bool prev = in_mutating;
                    in_mutating = true;
                    const bool ok = TraverseStmt(uo->getSubExpr());
                    in_mutating = prev;
                    return ok;
                }
                return RecursiveASTVisitor<SelfInitScanner>::TraverseStmt(s);
            }

            bool TraverseConceptDecl(ConceptDecl*) { return true; }
            bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
            bool TraverseCXXNoexceptExpr(CXXNoexceptExpr*) { return true; }
            bool TraverseRequiresExpr(RequiresExpr*) { return true; }
            bool TraverseDecltypeTypeLoc(DecltypeTypeLoc, bool = true) { return true; }
            bool TraverseDecltypeType(DecltypeType*, bool = true) { return true; }
            bool TraverseTypeOfExprTypeLoc(TypeOfExprTypeLoc, bool = true) { return true; }
            bool TraverseTypeOfExprType(TypeOfExprType*, bool = true) { return true; }
            bool TraverseCXXDefaultInitExpr(CXXDefaultInitExpr*) { return true; }

            bool TraverseCXXTypeidExpr(CXXTypeidExpr* expr) {
                if (!expr || expr->isTypeOperand() || !expr->isPotentiallyEvaluated()) return true;
                return TraverseStmt(expr->getExprOperand());
            }

            bool VisitDeclRefExpr(DeclRefExpr* dre) {
                if (dre && dre->getDecl() && dre->getDecl()->getCanonicalDecl() == canon) {
                    refs_self = true;
                    if (in_mutating) mutates_self = true;
                }
                return true;
            }

            bool TraverseLambdaExpr(LambdaExpr* le) {
                if (!le) return true;
                for (const LambdaCapture& cap : le->captures()) {
                    if (cap.capturesVariable()) {
                        if (const auto* vd = dyn_cast_or_null<VarDecl>(cap.getCapturedVar())) {
                            if (vd->getCanonicalDecl() == canon) {
                                refs_self = true;
                                if (in_mutating) mutates_self = true;
                            }
                            if (vd->isInitCapture() && vd->getInit()) {
                                TraverseStmt(const_cast<Expr*>(vd->getInit()));
                            }
                        }
                    }
                }
                return true;
            }
        };

        bool TraverseDeclStmt(DeclStmt* ds) {
            if (!ds) return true;
            for (Decl* d : ds->decls()) {
                auto* vd = dyn_cast<VarDecl>(d);
                if (!vd) continue;
                if (vd->isStaticLocal()) {
                    if (diagnose && !suppress_nested && vd->hasInit()) {
                        class CfgInitScanner : public RecursiveASTVisitor<CfgInitScanner> {
                            const llvm::DenseSet<const Stmt*>& cfg_stmts;

                        public:
                            bool found = false;
                            explicit CfgInitScanner(const llvm::DenseSet<const Stmt*>& cfg_stmts)
                                : cfg_stmts(cfg_stmts) {}
                            bool TraverseStmt(Stmt* stmt) {
                                if (!stmt || found) return !found;
                                if (cfg_stmts.count(stmt) != 0) {
                                    found = true;
                                    return false;
                                }
                                return RecursiveASTVisitor<CfgInitScanner>::TraverseStmt(stmt);
                            }
                        } scanner(cfg_stmts);
                        scanner.TraverseStmt(vd->getInit());
                        FlowState init_state = state;
                        // If any part of the initializer is in the CFG, let CFG traversal
                        // diagnose it. Replaying its enclosing expressions from the state at
                        // this DeclStmt can invent reads after an initializer write.
                        if (!scanner.found) {
                            llvm::DenseSet<const Stmt*> empty_cfg;
                            StmtFlow init_flow(self, fn, init_state, /*diagnose=*/true,
                                               empty_cfg, pre, vd->getInit());
                            const QualType vtype = vd->getType().getCanonicalType();
                            const RecordDecl* init_rd = vtype->getAsRecordDecl();
                            if (init_rd && !init_rd->isUnion() && record_contains_union(init_rd)) {
                                PathKey prefix;
                                prefix.root = vd->getCanonicalDecl();
                                init_flow.set_aggregate_prefix(std::move(prefix));
                            }
                            init_flow.TraverseStmt(vd->getInit());
                        }
                        // Binding the declared reference is not represented by traversing
                        // initializer children, so check it independently using the CFG's
                        // post-initialization state.
                        StmtFlow binding_flow(self, fn, init_state, /*diagnose=*/true, cfg_stmts,
                                              pre, ds);
                        binding_flow.process_reference_binding(vd->getInit(),
                                                               vd->getType().getCanonicalType());
                    }
                    continue;
                }
                const VarDecl* canon = vd->getCanonicalDecl();
                const QualType vtype = vd->getType().getCanonicalType();
                Expr* init = vd->getInit();
                // Preserve escapes and const-aliases recorded while evaluating `vd`'s own
                // initializer (which Clang 20/22's CFG emits before this `DeclStmt`), while
                // still resetting prior loop-iteration escapes when `init` does not reference
                // `canon`.
                bool init_refs_self = false;
                bool init_mutates_self = false;
                if (init) {
                    SelfInitScanner scanner(self.context, canon, pre);
                    scanner.TraverseStmt(init);
                    init_refs_self = scanner.refs_self;
                    init_mutates_self = scanner.mutates_self;
                }
                if (!init_refs_self) {
                    state.escaped_roots.erase(canon);
                    state.const_aliased_roots.erase(canon);
                }
                state.invalidate_var_aliases(canon);
                PathKey vkey;
                vkey.root = canon;
                state.invalidate_guards_prefix(vkey);

                // Evaluate `init` before applying declaration seeding/bindings so Clang 23's
                // unsplit `DeclStmt` matches Clang 20/22's CFG order (where initializer
                // subexpressions execute prior to `DeclStmt`). `skip_cfg_child` prevents
                // double-visiting subexpressions that are already standalone `CFGStmt`s.
                if (init) {
                    const bool had_prefix = has_aggregate_prefix;
                    const PathKey saved_prefix = aggregate_prefix;
                    const RecordDecl* init_rd = vtype->getAsRecordDecl();
                    if (init_rd && !init_rd->isUnion() && record_contains_union(init_rd)) {
                        has_aggregate_prefix = true;
                        aggregate_prefix = vkey;
                    }
                    TraverseStmt(init);
                    has_aggregate_prefix = had_prefix;
                    aggregate_prefix = saved_prefix;
                }

                // Track local aliases for dynamic_cast and tag fields.
                if (init) {
                    PathKey obj_key;
                    const CXXRecordDecl* dc_cls = nullptr;
                    const CXXRecordDecl* dc_src = nullptr;
                    if (match_dynamic_cast_ptr(init, obj_key, dc_cls, dc_src)) {
                        if (self.has_unique_base_subobject(dc_cls, dc_src)) {
                            state.dyn_cast_aliases[canon] = {obj_key, dc_cls};
                        }
                    } else if (extract_tag_object(init, state, self.context, obj_key)) {
                        state.tag_aliases[canon] = obj_key;
                    }
                }

                // Reference binding (lvalue or rvalue) to a union member observes/reads it,
                // and non-const reference binding (or const exposing mutable unions) escapes
                // the referenced union/object.
                if (vtype->isReferenceType() && init) {
                    const QualType ref_ty = vtype.getNonReferenceType();
                    const bool is_const = ref_ty.isConstQualified();
                    const bool exposes_mut = is_const && type_exposes_mutable_union(ref_ty);
                    const Expr* target =
                        vtype->isRValueReferenceType() ? unwrap_ref_cast_expr(init) : init;
                    if (diagnose && target && !expr_contains_glvalue_combinator(target) &&
                        pre.glvalue_read_leaves.count(strip_trivial(target)) == 0) {
                        self.check_union_access(target, state, is_const, "read",
                                                init->getSourceRange());
                    }
                    if ((!is_const || exposes_mut) && target) {
                        invalidate_escaped_expr(target);
                    } else if (is_const && target) {
                        record_const_alias(target);
                    }
                    continue;
                }

                if (const RecordDecl* rd = vtype->getAsRecordDecl()) {
                    if (record_contains_union(rd)) {
                        if (!init) {
                            seed_default_nested_unions(state, vkey, rd, false);
                        } else {
                            seed_union_from_init(state, vkey, vtype, init);
                            if (init_mutates_self) {
                                state.invalidate_union_prefix(vkey);
                            }
                        }
                    }
                }
            }
            return true;
        }

        void process_aggregate_init(QualType ty, llvm::ArrayRef<Expr*> inits) {
            ty = ty.getCanonicalType().getUnqualifiedType();
            const RecordDecl* rd = ty->getAsRecordDecl();
            if (!rd || !rd->isCompleteDefinition() || rd->isUnion()) return;

            size_t idx = 0;
            if (const auto* cxx = dyn_cast<CXXRecordDecl>(rd)) {
                idx = cxx->getNumBases();
            }
            llvm::SmallVector<const Expr*, 4> to_escape;
            for (const FieldDecl* fd : rd->fields()) {
                if (fd->isBitField() && !fd->getDeclName()) continue;
                if (idx >= inits.size()) break;
                const Expr* field_init = inits[idx++];
                const QualType ftype = fd->getType().getCanonicalType();
                if (!ftype->isReferenceType() || !field_init) continue;
                if (const auto* die = dyn_cast<CXXDefaultInitExpr>(field_init);
                    die && pre.own_ctor_default_inits.count(die) == 0) {
                    continue;
                }
                const Expr* target = field_init;
                for (unsigned d = 0; target && d < 8; ++d) {
                    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(target)) {
                        target = die->getExpr();
                        continue;
                    }
                    break;
                }
                if (!target) continue;
                if (ftype->isRValueReferenceType()) target = unwrap_ref_cast_expr(target);
                const QualType ref_ty = ftype.getNonReferenceType();
                const bool is_const = ref_ty.isConstQualified();
                const bool exposes_mut = is_const && type_exposes_mutable_union(ref_ty);
                if (diagnose && !suppress_nested && !expr_contains_glvalue_combinator(target) &&
                    pre.glvalue_read_leaves.count(strip_trivial(target)) == 0) {
                    self.check_union_access(target, state, is_const, "read",
                                            field_init->getSourceRange());
                }
                if (!is_const || exposes_mut) {
                    to_escape.push_back(target);
                } else {
                    record_const_alias(target);
                }
            }
            for (const Expr* target : to_escape) {
                invalidate_escaped_expr(target);
            }
        }

        bool VisitInitListExpr(InitListExpr* ile) {
            if (!ile) return true;
            if (ile->isSyntacticForm() && ile->getSemanticForm()) {
                ile = ile->getSemanticForm();
            }
            process_aggregate_init(ile->getType(), ile->inits());
            return true;
        }

        bool VisitCXXParenListInitExpr(CXXParenListInitExpr* plie) {
            if (!plie) return true;
            process_aggregate_init(plie->getType(), plie->getInitExprs());
            return true;
        }

        bool VisitImplicitCastExpr(ImplicitCastExpr* ice) {
            if (!ice) return true;
            if (ice->getCastKind() == CK_BitCast && ice->getType()->isPointerType() &&
                ice->getType()->getPointeeType()->isVoidType() &&
                !ice->getType()->getPointeeType().isConstQualified() &&
                cast_removes_const(ice->getType(), ice->getSubExpr())) {
                invalidate_const_removal(ice->getSubExpr());
                return true;
            }
            if (ice->getCastKind() != CK_LValueToRValue) return true;
            if (!diagnose || suppress_nested) return true;
            const Expr* sub = ice->getSubExpr();
            if (!sub || pre.non_read_union_exprs.count(sub->IgnoreParens()) != 0) return true;
            if (pre.dtor_targets.count(sub->IgnoreParens()) != 0) return true;
            if (expr_contains_glvalue_combinator(sub)) return true;
            if (is_std_ref_passthrough_call(dyn_cast<CallExpr>(strip_trivial(sub)))) return true;
            self.check_union_access(sub, state, true, "read", ice->getSourceRange());
            return true;
        }

        void invalidate_scalar_update_preserving_target(const Expr* lhs) {
            lhs = strip_glvalue_comma(lhs);
            PathKey k;
            const bool has_k = extract_path_key(lhs, k);
            const bool is_ptr_update = lhs && lhs->getType()->isPointerType();
            if (has_k) {
                if (k.fields.empty() && k.root) {
                    state.invalidate_var_aliases(k.root);
                }
                state.invalidate_guards_prefix(k);
            } else {
                invalidate_glvalue_targets(lhs);
            }
            if (is_ptr_update || !has_k || state.is_aliased_key(k)) {
                llvm::SmallVector<std::pair<PathKey, UnionState>, 4> preserved;
                const UnionAccessChain chain = extract_union_chain(lhs);
                if (chain.has_root) {
                    for (size_t i = 0; i < chain.steps.size(); ++i) {
                        const AccessStep& st = chain.steps[i];
                        if (!st.field || !st.field->getParent() ||
                            !st.field->getParent()->isUnion()) {
                            continue;
                        }
                        PathKey ukey;
                        ukey.root = chain.is_this_root ? nullptr : chain.root;
                        bool key_ok = true;
                        for (size_t j = 0; j < i; ++j) {
                            if (chain.steps[j].is_array_elem) {
                                key_ok = false;
                                break;
                            }
                            ukey.fields.push_back(chain.steps[j].as_key_decl());
                        }
                        if (!key_ok) break;
                        const UnionState pre_st = state.lookup_union(ukey, ukey.is_local_object());
                        if (pre_st.kind == UnionState::Kind::Active &&
                            pre_st.active_field == st.field->getCanonicalDecl()) {
                            preserved.push_back({ukey, pre_st});
                        }
                    }
                }
                state.invalidate_all_deref_unions();
                state.invalidate_all_deref_guards();
                for (const auto& entry : preserved) {
                    state.set_union(entry.first, entry.second);
                }
            }
        }

        bool VisitUnaryOperator(UnaryOperator* uo) {
            if (!uo) return true;
            const auto op = uo->getOpcode();
            if (op == UO_AddrOf) {
                const Expr* stripped = strip_trivial(uo);
                if (pre.placement_new_addrs.count(stripped) != 0) return true;
                const Expr* sub = uo->getSubExpr();
                const bool is_ptr = uo->getType()->isPointerType();
                const QualType pt = is_ptr ? uo->getType()->getPointeeType() : QualType{};
                const bool escapes =
                    is_ptr && (!pt.isConstQualified() || type_exposes_mutable_union(pt));
                if (diagnose && !suppress_nested &&
                    (!escapes || (is_ptr && pt.isConstQualified())) &&
                    pre.glvalue_read_leaves.count(strip_trivial(sub)) == 0) {
                    self.check_union_access(sub, state, true, "read", uo->getSourceRange());
                }
                if (escapes) {
                    invalidate_escaped_expr(sub);
                } else if (is_ptr && pt.isConstQualified()) {
                    record_const_alias(sub);
                }
                return true;
            }
            if (op == UO_PreInc || op == UO_PostInc || op == UO_PreDec || op == UO_PostDec) {
                const Expr* target = strip_glvalue_comma(uo->getSubExpr());
                if (diagnose && !suppress_nested) {
                    self.check_union_access(target, state, false, "read",
                                            uo->getSourceRange());
                }
                invalidate_scalar_update_preserving_target(target);
            }
            return true;
        }

        bool VisitCompoundAssignOperator(CompoundAssignOperator* cao) {
            if (!cao) return true;
            const Expr* target = strip_glvalue_comma(cao->getLHS());
            if (diagnose && !suppress_nested) {
                self.check_union_access(target, state, false, "read",
                                        cao->getSourceRange());
            }
            invalidate_scalar_update_preserving_target(target);
            return true;
        }

        void handle_assignment(const Expr* lhs,
                               const Expr* rhs,
                               SourceRange range,
                               bool is_move_assign = false) {
            lhs = strip_glvalue_comma(lhs);
            PathKey lhs_key;
            const bool has_lhs_key = extract_path_key(lhs, lhs_key);
            const UnionAccessChain lhs_chain = extract_union_chain(lhs);
            const bool is_subobject_union_write =
                chain_has_union_member(lhs_chain) && lhs_chain.has_root &&
                !lhs_chain.steps.empty() &&
                (!lhs_chain.steps.back().field || !lhs_chain.steps.back().field->getParent() ||
                 !lhs_chain.steps.back().field->getParent()->isUnion());

            // Snapshot pre-write active-member states for every union step along `lhs`
            // before any pointer-assignment or aliased-write invalidation so
            // `this->s.p = q;`, `p->s = ...;`, `this->s = ...;`, and `p->s.x = ...;`
            // see their true pre-write state while still invalidating other aliased
            // pointee-rooted unions and guards.
            llvm::SmallVector<std::pair<size_t, UnionState>, 4> pre_union_states;
            llvm::SmallVector<std::pair<PathKey, UnionState>, 4> preserved_ptr_enclosing;
            const bool is_ptr_assign = lhs->getType()->isPointerType();
            if (chain_has_union_member(lhs_chain) && lhs_chain.has_root) {
                for (size_t i = 0; i < lhs_chain.steps.size(); ++i) {
                    const AccessStep& st = lhs_chain.steps[i];
                    if (!st.field || !st.field->getParent() || !st.field->getParent()->isUnion()) {
                        continue;
                    }
                    PathKey ukey;
                    ukey.root = lhs_chain.is_this_root ? nullptr : lhs_chain.root;
                    bool key_ok = true;
                    for (size_t j = 0; j < i; ++j) {
                        if (lhs_chain.steps[j].is_array_elem) {
                            key_ok = false;
                            break;
                        }
                        ukey.fields.push_back(lhs_chain.steps[j].as_key_decl());
                    }
                    if (!key_ok) break;
                    const UnionState pre_st = state.lookup_union(ukey, ukey.is_local_object());
                    pre_union_states.push_back({i, pre_st});
                    if (is_ptr_assign && pre_st.kind == UnionState::Kind::Active &&
                        pre_st.active_field == st.field->getCanonicalDecl()) {
                        preserved_ptr_enclosing.push_back({ukey, pre_st});
                    }
                }
            }

            if (has_lhs_key) {
                if (lhs_key.fields.empty() && lhs_key.root) {
                    state.invalidate_var_aliases(lhs_key.root);
                }
                state.invalidate_guards_prefix(lhs_key);
                if (is_ptr_assign) {
                    state.invalidate_all_deref_unions();
                    state.invalidate_all_deref_guards();
                    for (const auto& entry : preserved_ptr_enclosing) {
                        state.set_union(entry.first, entry.second);
                    }
                }
                if (lhs_key.fields.empty() && lhs_key.root) {
                    PathKey obj_key;
                    const CXXRecordDecl* dc_cls = nullptr;
                    const CXXRecordDecl* dc_src = nullptr;
                    if (match_dynamic_cast_ptr(rhs, obj_key, dc_cls, dc_src)) {
                        if (self.has_unique_base_subobject(dc_cls, dc_src)) {
                            state.dyn_cast_aliases[lhs_key.root] = {obj_key, dc_cls};
                        }
                    } else if (extract_tag_object(rhs, state, self.context, obj_key)) {
                        state.tag_aliases[lhs_key.root] = obj_key;
                    }
                }
            }

            // Writing through a pointer/this/unresolved lvalue may alias any other
            // pointee-rooted union or guarded object, so snapshot copy-source union
            // facts first and then invalidate before seeding `lhs` itself.
            const bool is_aliased_write = !has_lhs_key || state.is_aliased_key(lhs_key);
            FlowState pre_src_state;
            const FlowState* src_snapshot = nullptr;
            if (is_aliased_write) {
                if (const RecordDecl* lhs_rd =
                        lhs->getType().getCanonicalType()->getAsRecordDecl();
                    lhs_rd && record_contains_union(lhs_rd)) {
                    pre_src_state.unions = state.unions;
                    pre_src_state.local_union_keys = state.local_union_keys;
                    src_snapshot = &pre_src_state;
                }
                state.invalidate_all_deref_unions();
                state.invalidate_all_deref_guards();
                if (!has_lhs_key) {
                    invalidate_glvalue_targets(lhs);
                }
            }

            bool is_self_assign = false;
            if (has_lhs_key && !is_aliased_write) {
                PathKey rhs_key;
                const Expr* rhs_unwrapped = is_move_assign ? unwrap_ref_cast_expr(rhs) : rhs;
                if (extract_path_key(rhs_unwrapped, rhs_key) && rhs_key == lhs_key) {
                    is_self_assign = true;
                }
            }

            bool activated = false;
            bool write_ok = false;
            if (self.handle_direct_union_write(lhs, state, diagnose, range,
                                               /*is_placement_new=*/false, &activated,
                                               &pre_union_states, &write_ok, is_self_assign)) {
                if (!activated) {
                    if (write_ok && is_subobject_union_write && has_lhs_key) {
                        if (const RecordDecl* rd =
                                lhs->getType().getCanonicalType()->getAsRecordDecl()) {
                            if (record_contains_union(rd)) {
                                seed_union_from_init(state, lhs_key, lhs->getType(), rhs,
                                                     /*is_assign=*/true, is_move_assign, 0,
                                                     src_snapshot);
                            }
                        }
                    }
                    return;
                }
                const UnionAccessChain chain = extract_union_chain(lhs);
                if (chain.has_root && !chain.steps.empty() && chain.steps.back().field &&
                    chain.steps.back().field->getParent()->isUnion()) {
                    const FieldDecl* mf = chain.steps.back().field;
                    if (const RecordDecl* mrd = mf->getType().getCanonicalType()->getAsRecordDecl()) {
                        if (record_contains_union(mrd)) {
                            PathKey mkey;
                            mkey.root = chain.is_this_root ? nullptr : chain.root;
                            bool ok = true;
                            for (const AccessStep& st : chain.steps) {
                                if (st.is_array_elem) {
                                    ok = false;
                                    break;
                                }
                                mkey.fields.push_back(st.as_key_decl());
                            }
                            if (ok) {
                                seed_union_from_init(state, mkey, mf->getType(), rhs,
                                                     /*is_assign=*/true, is_move_assign, 0,
                                                     src_snapshot);
                            }
                        }
                    }
                }
                return;
            }

            if (const RecordDecl* rd = lhs->getType().getCanonicalType()->getAsRecordDecl()) {
                if (record_contains_union(rd) && has_lhs_key) {
                    seed_union_from_init(state, lhs_key, lhs->getType(), rhs, /*is_assign=*/true,
                                         is_move_assign, 0, src_snapshot);
                }
            }
        }

        bool VisitBinaryOperator(BinaryOperator* bo) {
            if (!bo || bo->getOpcode() != BO_Assign) return true;
            handle_assignment(bo->getLHS(), bo->getRHS(), bo->getSourceRange());
            return true;
        }

        bool VisitCXXConstructExpr(CXXConstructExpr* ctor) {
            if (!ctor) return true;
            const CXXConstructorDecl* cd = ctor->getConstructor();
            if (!cd) return true;
            const bool is_trivial_default =
                cd->isDefaultConstructor() && cd->isTrivial() && ctor->getNumArgs() == 0;
            const bool is_trivial_copy_or_move = cd->isCopyOrMoveConstructor() && cd->isTrivial();
            const bool is_trivial_ctor = is_trivial_default || is_trivial_copy_or_move;
            llvm::SmallVector<const Expr*, 4> to_escape;
            bool any_non_const_escape = false;
            // Pass 1: validate all reference arguments against pre-call state.
            for (unsigned i = 0; i < ctor->getNumArgs(); ++i) {
                const Expr* arg = ctor->getArg(i);
                if (i >= cd->getNumParams()) break;
                const QualType ptype = cd->getParamDecl(i)->getType();
                if (ptype->isReferenceType()) {
                    const bool is_const = is_const_ref_param(ptype);
                    if (diagnose && !suppress_nested && !expr_contains_glvalue_combinator(arg) &&
                        pre.glvalue_read_leaves.count(strip_trivial(arg)) == 0) {
                        const UnionAccessChain chain = extract_union_chain(arg);
                        if (chain_has_union_member(chain)) {
                            self.check_union_access(arg, state, is_const, "read",
                                                    arg->getSourceRange());
                        }
                    }
                    const bool exposes_mut = is_const && type_exposes_mutable_union(ptype);
                    if ((!is_const || exposes_mut) && !is_trivial_ctor) {
                        to_escape.push_back(arg);
                        any_non_const_escape = true;
                    } else if (is_const && !exposes_mut) {
                        record_const_alias(arg);
                    }
                } else if (ptype->isPointerType()) {
                    if (!is_const_ptr_param(ptype) ||
                        type_exposes_mutable_union(ptype->getPointeeType())) {
                        to_escape.push_back(arg);
                        any_non_const_escape = true;
                    } else {
                        record_const_alias(arg);
                    }
                }
            }
            // Pass 2: apply escape and call-effect invalidations.
            for (const Expr* arg : to_escape) {
                invalidate_escaped_expr(arg);
            }
            if (any_non_const_escape || !is_trivial_ctor) {
                state.invalidate_all_deref_unions();
                state.invalidate_all_deref_guards();
            }
            return true;
        }

        bool TraverseCXXNewExpr(CXXNewExpr* ne) {
            if (!ne) return true;
            // Evaluate the bound and placement arguments before allocation effects;
            // the allocated object's initializer runs after them.
            if (const auto size = ne->getArraySize(); size && *size && !TraverseStmt(*size)) {
                return false;
            }
            for (Expr* arg : ne->placement_arguments()) {
                if (arg && !TraverseStmt(arg)) return false;
            }
            const Expr* target = nullptr;
            if (match_placement_new_target(ne, target)) {
                target = strip_glvalue_comma(target);
                PathKey target_key;
                const bool has_target_key = extract_path_key(target, target_key);
                const UnionAccessChain chain = extract_union_chain(target);
                auto& pre_write_states = placement_pre_write_states[ne];
                pre_write_states.clear();
                for (size_t i = 0; i < chain.steps.size(); ++i) {
                    const AccessStep& st = chain.steps[i];
                    if (!st.field || !st.field->getParent() ||
                        !st.field->getParent()->isUnion()) {
                        continue;
                    }
                    PathKey ukey;
                    ukey.root = chain.is_this_root ? nullptr : chain.root;
                    bool key_ok = chain.has_root;
                    for (size_t j = 0; key_ok && j < i; ++j) {
                        if (chain.steps[j].is_array_elem) {
                            key_ok = false;
                            break;
                        }
                        ukey.fields.push_back(chain.steps[j].as_key_decl());
                    }
                    if (key_ok) {
                        pre_write_states.push_back(
                            {i, state.lookup_union(ukey, ukey.is_local_object())});
                    }
                }
                if (!has_target_key || state.is_aliased_key(target_key)) {
                    llvm::SmallVector<std::pair<PathKey, UnionState>, 4> preserved_ancestors;
                    if (has_target_key) {
                        for (const auto& kv : state.unions) {
                            if (target_key.has_prefix(kv.first) &&
                                kv.first.fields.size() < target_key.fields.size() &&
                                state.is_aliased_key(kv.first)) {
                                preserved_ancestors.push_back(kv);
                            }
                        }
                    }
                    state.invalidate_all_deref_unions();
                    state.invalidate_all_deref_guards();
                    for (auto& kv : state.unions) {
                        if (state.is_aliased_key(kv.first)) {
                            kv.second = UnionState::possibly_uninitialized();
                        }
                    }
                    for (const auto& entry : preserved_ancestors) {
                        state.set_union(entry.first, entry.second);
                    }
                }
                // Storage reuse ends the containing union member's lifetime after
                // placement arguments are evaluated, but before the initializer, when
                // the placement target itself is a union member. Replacing a field
                // inside that member does not end the enclosing member's lifetime.
                const AccessStep* terminal_step =
                    chain.steps.empty() ? nullptr : &chain.steps.back();
                if (terminal_step && terminal_step->field &&
                    terminal_step->field->getParent() &&
                    terminal_step->field->getParent()->isUnion()) {
                    for (size_t i = chain.steps.size(); i > 0; --i) {
                        const AccessStep& st = chain.steps[i - 1];
                        if (!st.field || !st.field->getParent() ||
                            !st.field->getParent()->isUnion()) {
                            continue;
                        }
                        PathKey ukey;
                        ukey.root = chain.is_this_root ? nullptr : chain.root;
                        bool key_ok = true;
                        for (size_t j = 0; j + 1 < i; ++j) {
                            if (chain.steps[j].is_array_elem) {
                                key_ok = false;
                                break;
                            }
                            ukey.fields.push_back(chain.steps[j].as_key_decl());
                        }
                        if (key_ok) {
                            reset_strict_nested_unions(state, ukey,
                                                       UnionState::uninitialized());
                            state.set_union(ukey, UnionState::uninitialized());
                        }
                        break;
                    }
                }
                if (has_target_key) {
                    state.invalidate_guards_prefix(target_key);
                    if (const RecordDecl* rd =
                            target->getType().getCanonicalType()->getAsRecordDecl();
                        rd && record_contains_union(rd)) {
                        reset_strict_nested_unions(state, target_key,
                                                   UnionState::uninitialized());
                        if (rd->isUnion()) {
                            state.set_union(target_key, UnionState::uninitialized());
                        }
                    }
                }
            }
            if (!match_placement_new_target(ne, target)) {
                if (const FunctionDecl* op_new = ne->getOperatorNew(); op_new &&
                    !op_new->isImplicit()) {
                    state.invalidate_all_deref_unions();
                    state.invalidate_all_deref_guards();
                }
                if (ne->getNumPlacementArgs() > 0) {
                    const FunctionDecl* op_new = ne->getOperatorNew();
                    for (unsigned i = 0; i < ne->getNumPlacementArgs(); ++i) {
                        const Expr* parg = ne->getPlacementArg(i);
                        if (!parg) continue;
                        const QualType pty = (op_new && i + 1 < op_new->getNumParams())
                                                 ? op_new->getParamDecl(i + 1)->getType()
                                                 : parg->getType();
                        if ((pty->isPointerType() &&
                             (!is_const_ptr_param(pty) ||
                              type_exposes_mutable_union(pty->getPointeeType()))) ||
                            (pty->isReferenceType() &&
                             (!is_const_ref_param(pty) || type_exposes_mutable_union(pty)))) {
                            const Expr* stripped = strip_placement_arg(parg);
                            if (const auto* uo = dyn_cast_or_null<UnaryOperator>(stripped);
                                uo && uo->getOpcode() == UO_AddrOf) {
                                invalidate_escaped_expr(uo->getSubExpr());
                            } else if (const auto* call = dyn_cast_or_null<CallExpr>(stripped);
                                       call &&
                                       call->getBuiltinCallee() == Builtin::BI__builtin_addressof &&
                                       call->getNumArgs() == 1) {
                                invalidate_escaped_expr(call->getArg(0));
                            } else {
                                invalidate_escaped_expr(stripped);
                            }
                        }
                    }
                    state.invalidate_all_deref_unions();
                    state.invalidate_all_deref_guards();
                }
            }
            if (Expr* init = ne->getInitializer(); init && !TraverseStmt(init)) return false;
            return WalkUpFromCXXNewExpr(ne);
        }

        bool VisitCXXNewExpr(CXXNewExpr* ne) {
            if (!ne) return true;
            const Expr* target = nullptr;
            if (!match_placement_new_target(ne, target)) {
                return true;
            }
            target = strip_glvalue_comma(target);
            PathKey target_key;
            const bool has_target_key = extract_path_key(target, target_key);
            const UnionAccessChain chain = extract_union_chain(target);
            auto pre_write_it = placement_pre_write_states.find(ne);
            const llvm::SmallVector<std::pair<size_t, UnionState>, 4>* pre_write_states =
                pre_write_it == placement_pre_write_states.end() ? nullptr : &pre_write_it->second;
            auto lookup_pre_write_state = [&](size_t step_idx, const PathKey& ukey) {
                if (pre_write_states) {
                    for (const auto& entry : *pre_write_states) {
                        if (entry.first == step_idx) return entry.second;
                    }
                }
                return state.lookup_union(ukey, ukey.is_local_object());
            };
            auto placement_type_matches = [&]() -> bool {
                const QualType alloc_ty =
                    ne->getAllocatedType().getCanonicalType().getUnqualifiedType();
                const QualType target_ty =
                    target->getType().getCanonicalType().getUnqualifiedType();
                if (alloc_ty->isDependentType() || target_ty->isDependentType()) return false;
                if (!ne->isArray()) {
                    return self.context.hasSameUnqualifiedType(alloc_ty, target_ty);
                }
                const auto* cat = self.context.getAsConstantArrayType(target_ty);
                if (!cat) return false;
                if (!self.context.hasSameUnqualifiedType(cat->getElementType(), alloc_ty)) {
                    return false;
                }
                if (auto size_opt = ne->getArraySize(); size_opt && *size_opt) {
                    if ((*size_opt)->isValueDependent()) return false;
                    Expr::EvalResult eval;
                    if (!(*size_opt)->EvaluateAsInt(eval, self.context)) return false;
                    const llvm::APSInt& n = eval.Val.getInt();
                    const llvm::APInt& cap = cat->getSize();
                    return n.isNonNegative() && n.getActiveBits() <= 64 &&
                           cap.getActiveBits() <= 64 && n.getZExtValue() == cap.getZExtValue();
                }
                return false;
            };
            const bool type_matches = placement_type_matches();
            if (!has_target_key || state.is_aliased_key(target_key)) {
                llvm::SmallVector<std::pair<PathKey, UnionState>, 4> preserved_enclosing;
                if (type_matches && chain.has_root) {
                    for (size_t i = 0; i + 1 < chain.steps.size(); ++i) {
                        const AccessStep& st = chain.steps[i];
                        if (!st.field || !st.field->getParent() ||
                            !st.field->getParent()->isUnion()) {
                            continue;
                        }
                        PathKey ukey;
                        ukey.root = chain.is_this_root ? nullptr : chain.root;
                        bool key_ok = true;
                        for (size_t j = 0; j < i; ++j) {
                            if (chain.steps[j].is_array_elem) {
                                key_ok = false;
                                break;
                            }
                            ukey.fields.push_back(chain.steps[j].as_key_decl());
                        }
                        if (!key_ok) break;
                        const UnionState pre_st = lookup_pre_write_state(i, ukey);
                        if (pre_st.kind == UnionState::Kind::Active &&
                            pre_st.active_field == st.field->getCanonicalDecl()) {
                            preserved_enclosing.push_back({ukey, pre_st});
                        }
                    }
                }
                state.invalidate_all_deref_unions();
                state.invalidate_all_deref_guards();
                for (const auto& entry : preserved_enclosing) {
                    state.set_union(entry.first, entry.second);
                }
            }
            auto invalidate_union_chain = [&]() {
                if (chain.has_root) {
                    for (size_t i = 0; i < chain.steps.size(); ++i) {
                        const AccessStep& st = chain.steps[i];
                        if (!st.field || !st.field->getParent() ||
                            !st.field->getParent()->isUnion()) {
                            continue;
                        }
                        PathKey ukey;
                        ukey.root = chain.is_this_root ? nullptr : chain.root;
                        bool key_ok = true;
                        for (size_t j = 0; j < i; ++j) {
                            if (chain.steps[j].is_array_elem) {
                                key_ok = false;
                                break;
                            }
                            ukey.fields.push_back(chain.steps[j].as_key_decl());
                        }
                        if (!key_ok) break;
                        reset_strict_nested_unions(state, ukey, UnionState::unknown());
                        state.set_union(ukey, UnionState::unknown());
                    }
                }
                if (has_target_key) {
                    state.invalidate_guards_prefix(target_key);
                }
            };
            auto seed_placement_target = [&]() {
                if (!has_target_key || !type_matches) return;
                const QualType target_ty =
                    target->getType().getCanonicalType().getUnqualifiedType();
                const RecordDecl* rd = target_ty->getAsRecordDecl();
                if (!rd || !record_contains_union(rd)) return;
                if (const Expr* pinit = ne->getInitializer()) {
                    seed_union_from_init(state, target_key, target->getType(), pinit);
                } else {
                    seed_default_nested_unions(state, target_key, rd, /*value_init=*/false);
                }
            };
            if (chain_has_union_member(chain)) {
                if (!type_matches) {
                    invalidate_union_chain();
                    return true;
                }
                const bool is_subobject_target =
                    !chain.steps.empty() &&
                    (!chain.steps.back().field || !chain.steps.back().field->getParent() ||
                     !chain.steps.back().field->getParent()->isUnion());
                bool activated = false;
                bool write_ok = false;
                self.handle_direct_union_write(target, state, diagnose, ne->getSourceRange(),
                                               /*is_placement_new=*/true, &activated,
                                               pre_write_states, &write_ok);
                if (!write_ok && pre_write_states) {
                    for (const auto& entry : *pre_write_states) {
                        PathKey ukey;
                        ukey.root = chain.is_this_root ? nullptr : chain.root;
                        bool key_ok = chain.has_root;
                        for (size_t j = 0; key_ok && j < entry.first; ++j) {
                            if (chain.steps[j].is_array_elem) {
                                key_ok = false;
                                break;
                            }
                            ukey.fields.push_back(chain.steps[j].as_key_decl());
                        }
                        if (key_ok) state.set_union(ukey, entry.second);
                    }
                }
                if (activated || (write_ok && is_subobject_target)) {
                    seed_placement_target();
                }
            } else if (has_target_key) {
                state.invalidate_guards_prefix(target_key);
                if (type_matches) {
                    seed_placement_target();
                } else if (const RecordDecl* rd =
                               target->getType().getCanonicalType()->getAsRecordDecl()) {
                    if (record_contains_union(rd)) {
                        set_nested_unions_unknown(state, target_key, rd);
                    }
                }
            }
            placement_pre_write_states.erase(ne);
            return true;
        }

        bool VisitReturnStmt(ReturnStmt* stmt) {
            if (!stmt || !stmt->getRetValue() || !fn->getReturnType()->isReferenceType()) {
                return true;
            }
            const Expr* target = stmt->getRetValue();
            if (diagnose && !suppress_nested && !expr_contains_glvalue_combinator(target) &&
                pre.glvalue_read_leaves.count(strip_trivial(target)) == 0) {
                self.check_union_access(target, state, is_const_ref_param(fn->getReturnType()),
                                        "read", target->getSourceRange());
            }
            return true;
        }

        bool VisitCXXPseudoDestructorExpr(CXXPseudoDestructorExpr* pd) {
            if (!pd || !pd->getBase()) return true;
            const Expr* base = pd->getBase();
            if (diagnose && !suppress_nested) {
                if (!expr_contains_glvalue_combinator(base)) {
                    self.check_union_access(base, state, false, "destroy", pd->getSourceRange());
                }
            }
            llvm::SmallVector<UnionAccessChain, 4> targets;
            bool has_conditional = false;
            llvm::SmallVector<AccessStep, 4> suffix;
            auto collect_targets = [&](auto&& collect, const Expr* expr) -> void {
                expr = strip_trivial(expr);
                if (!expr) return;
                if (const auto* bo = dyn_cast<BinaryOperator>(expr);
                    bo && bo->getOpcode() == BO_Comma) {
                    collect(collect, bo->getRHS());
                    return;
                }
                if (const auto* co = dyn_cast<ConditionalOperator>(expr)) {
                    has_conditional = true;
                    collect(collect, co->getTrueExpr());
                    collect(collect, co->getFalseExpr());
                    return;
                }
                if (const auto* bco = dyn_cast<BinaryConditionalOperator>(expr)) {
                    has_conditional = true;
                    collect(collect, bco->getCommon());
                    collect(collect, bco->getFalseExpr());
                    return;
                }
                if (const auto* me = dyn_cast<MemberExpr>(expr);
                    me && expr_contains_glvalue_combinator(me->getBase())) {
                    const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
                    if (fd) {
                        suffix.push_back({fd->getCanonicalDecl(), false, false});
                        collect(collect, me->getBase());
                        suffix.pop_back();
                        return;
                    }
                }
                UnionAccessChain chain = extract_union_chain(expr);
                for (auto it = suffix.rbegin(); it != suffix.rend(); ++it) {
                    chain.steps.push_back(*it);
                }
                targets.push_back(std::move(chain));
            };
            collect_targets(collect_targets, base);
            for (const UnionAccessChain& chain : targets) {
                if (!chain.has_root || chain.steps.empty() || !chain.steps.back().field ||
                    !chain.steps.back().field->getParent() ||
                    !chain.steps.back().field->getParent()->isUnion()) {
                    continue;
                }
                PathKey ukey;
                ukey.root = chain.is_this_root ? nullptr : chain.root;
                bool ok = true;
                for (size_t j = 0; j + 1 < chain.steps.size(); ++j) {
                    if (chain.steps[j].is_array_elem) {
                        ok = false;
                        break;
                    }
                    ukey.fields.push_back(chain.steps[j].as_key_decl());
                }
                if (ok) {
                    state.set_union(ukey, has_conditional ? UnionState::unknown()
                                                         : UnionState::uninitialized());
                }
            }
            return true;
        }

        bool VisitCXXDeleteExpr(CXXDeleteExpr* de) {
            if (!de) return true;
            const FunctionDecl* op_delete = de->getOperatorDelete();
            if (op_delete && !op_delete->isImplicit()) {
                // A user-defined deallocation function is an arbitrary call and may
                // mutate externally reachable union facts, regardless of whether the
                // object's destructor is trivial. Keep direct, unescaped locals intact.
                state.invalidate_all_deref_unions();
                state.invalidate_all_deref_guards();
            }
            return true;
        }

        bool VisitCXXMemberCallExpr(CXXMemberCallExpr* mc) {
            if (!mc) return true;
            const CXXMethodDecl* md = mc->getMethodDecl();
            const Expr* obj = mc->getImplicitObjectArgument();
            if (md && isa<CXXDestructorDecl>(md) && obj) {
                // Apply arbitrary destructor effects before recording the lifetime end;
                // otherwise aliased facts written below are immediately widened to Unknown.
                if (!md->isTrivial()) {
                    state.invalidate_all_deref_unions();
                    state.invalidate_all_deref_guards();
                }
                const Expr* receiver = strip_trivial(obj);
                for (unsigned depth = 0; receiver && depth < 8; ++depth) {
                    const auto* opaque = dyn_cast<OpaqueValueExpr>(receiver);
                    if (!opaque || !opaque->getSourceExpr()) break;
                    receiver = strip_trivial(opaque->getSourceExpr());
                }
                auto unwrap_receiver = [&](const Expr* expr) {
                    expr = strip_trivial(expr);
                    while (expr) {
                        if (const auto* call = dyn_cast<CallExpr>(expr);
                            is_std_ref_passthrough_call(call)) {
                            expr = strip_trivial(call->getArg(0));
                            continue;
                        }
                        if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr);
                            is_identity_ref_cast(cast)) {
                            expr = strip_trivial(cast->getSubExpr());
                            continue;
                        }
                        if (const auto* comma = dyn_cast<BinaryOperator>(expr);
                            comma && comma->getOpcode() == BO_Comma) {
                            expr = strip_trivial(comma->getRHS());
                            continue;
                        }
                        break;
                    }
                    return expr;
                };
                auto contains_conditional_receiver = [&](auto&& contains,
                                                         const Expr* expr) -> bool {
                    expr = unwrap_receiver(expr);
                    if (!expr) return false;
                    if (isa<ConditionalOperator>(expr) ||
                        isa<BinaryConditionalOperator>(expr)) return true;
                    if (const auto* comma = dyn_cast<BinaryOperator>(expr);
                        comma && comma->getOpcode() == BO_Comma)
                        return contains(contains, comma->getRHS());
                    if (const auto* member = dyn_cast<MemberExpr>(expr))
                        return contains(contains, member->getBase());
                    if (const auto* unary = dyn_cast<UnaryOperator>(expr);
                        unary && unary->getOpcode() == UO_Deref)
                        return contains(contains, unary->getSubExpr());
                    return false;
                };
                auto destructor_chain = [&](const Expr* expr) {
                    expr = strip_trivial(expr);
                    const bool pointer_receiver = expr && expr->getType()->isPointerType();
                    bool address_receiver = false;
                    if (pointer_receiver) {
                        if (const auto* address = dyn_cast<UnaryOperator>(expr);
                            address && address->getOpcode() == UO_AddrOf) {
                            address_receiver = true;
                            expr = strip_trivial(address->getSubExpr());
                        }
                    }
                    UnionAccessChain chain = extract_union_chain(expr);
                    if (pointer_receiver && !address_receiver &&
                        !isa<CXXThisExpr>(expr->IgnoreParenImpCasts()))
                        chain.steps.push_back({nullptr, true, false, nullptr});
                    return chain;
                };
                if (contains_conditional_receiver(contains_conditional_receiver, receiver)) {
                    // A member access may wrap the conditional (`(c ? u : v).a`).
                    // Resolve each branch while carrying the member suffix so the
                    // resulting union path still identifies the enclosing union.
                    llvm::SmallVector<UnionAccessChain, 8> target_chains;
                    auto collect_chains =
                        [&](auto&& collect, const Expr* expr,
                            llvm::SmallVector<AccessStep, 8>& suffix) -> void {
                        expr = unwrap_receiver(expr);
                        if (!expr) return;
                        if (const auto* comma = dyn_cast<BinaryOperator>(expr);
                            comma && comma->getOpcode() == BO_Comma) {
                            collect(collect, comma->getRHS(), suffix);
                            return;
                        }
                        if (const auto* nested = dyn_cast<ConditionalOperator>(expr)) {
                            collect(collect, nested->getTrueExpr(), suffix);
                            collect(collect, nested->getFalseExpr(), suffix);
                            return;
                        }
                        if (const auto* nested = dyn_cast<BinaryConditionalOperator>(expr)) {
                            collect(collect, nested->getCommon(), suffix);
                            collect(collect, nested->getFalseExpr(), suffix);
                            return;
                        }
                        if (const auto* unary = dyn_cast<UnaryOperator>(expr);
                            unary && unary->getOpcode() == UO_Deref) {
                            const bool dereferences_this =
                                isa<CXXThisExpr>(unary->getSubExpr()->IgnoreParenImpCasts());
                            if (!dereferences_this)
                                suffix.insert(suffix.begin(), {nullptr, true, false, nullptr});
                            collect(collect, unary->getSubExpr(), suffix);
                            if (!dereferences_this) suffix.erase(suffix.begin());
                            return;
                        }
                        if (const auto* unary = dyn_cast<UnaryOperator>(expr);
                            unary && unary->getOpcode() == UO_AddrOf) {
                            auto target_suffix = suffix;
                            if (!target_suffix.empty() && target_suffix.front().is_deref)
                                target_suffix.erase(target_suffix.begin());
                            collect(collect, unary->getSubExpr(), target_suffix);
                            return;
                        }
                        if (const auto* member = dyn_cast<MemberExpr>(expr);
                            member && contains_conditional_receiver(
                                          contains_conditional_receiver, member->getBase())) {
                            const auto* field = dyn_cast<FieldDecl>(member->getMemberDecl());
                            if (!field) return;
                            suffix.insert(suffix.begin(),
                                          {field->getCanonicalDecl(), false, false, nullptr});
                            const bool has_deref =
                                member->isArrow() &&
                                !isa<CXXThisExpr>(member->getBase()->IgnoreParenImpCasts());
                            if (has_deref)
                                suffix.insert(suffix.begin(), {nullptr, true, false, nullptr});
                            collect(collect, member->getBase(), suffix);
                            suffix.erase(suffix.begin(), suffix.begin() + (has_deref ? 2 : 1));
                            return;
                        }
                        auto target_suffix = suffix;
                        if (isa<CXXThisExpr>(expr) && !target_suffix.empty() &&
                            target_suffix.front().is_deref)
                            target_suffix.erase(target_suffix.begin());
                        UnionAccessChain chain = extract_union_chain(expr);
                        if (expr->getType()->isPointerType() &&
                            !isa<CXXThisExpr>(expr->IgnoreParenImpCasts()) &&
                            (target_suffix.empty() || !target_suffix.front().is_deref))
                            chain.steps.push_back({nullptr, true, false, nullptr});
                        chain.steps.append(target_suffix.begin(), target_suffix.end());
                        target_chains.push_back(std::move(chain));
                    };
                    llvm::SmallVector<AccessStep, 8> suffix;
                    collect_chains(collect_chains, receiver, suffix);
                    for (const UnionAccessChain& branch_chain : target_chains) {
                        PathKey branch_key;
                        if (!branch_chain.has_root) continue;
                        branch_key.root = branch_chain.is_this_root ? nullptr : branch_chain.root;
                        bool valid = true;
                        for (const AccessStep& step : branch_chain.steps) {
                            if (step.is_array_elem) { valid = false; break; }
                            branch_key.fields.push_back(step.as_key_decl());
                        }
                        if (!valid) continue;

                        // Destroying a union member directly ends that member's
                        // lifetime. For a nested subobject, keep the enclosing union
                        // active and invalidate only union facts inside the target.
                        if (!branch_chain.steps.empty()) {
                            const FieldDecl* terminal_field = branch_chain.steps.back().field;
                            if (terminal_field && terminal_field->getParent() &&
                                terminal_field->getParent()->isUnion()) {
                                branch_key.fields.pop_back();
                                state.set_union(branch_key,
                                                UnionState::possibly_uninitialized());
                                continue;
                            }
                        }

                        QualType receiver_type = receiver->getType().getCanonicalType();
                        if (receiver_type->isPointerType())
                            receiver_type = receiver_type->getPointeeType().getCanonicalType();
                        const RecordDecl* rd = receiver_type->getAsRecordDecl();
                        if (!rd) continue;
                        if (rd->isUnion()) {
                            reset_strict_nested_unions(state, branch_key,
                                                       UnionState::possibly_uninitialized());
                            state.set_union(branch_key, UnionState::possibly_uninitialized());
                        } else if (record_contains_union(rd)) {
                            set_nested_unions_unknown(state, branch_key, rd, 0,
                                                      UnionState::possibly_uninitialized());
                        }
                    }
                    return true;
                }
                const UnionAccessChain chain = destructor_chain(obj);
                bool handled = false;
                if (chain_has_union_member(chain) && chain.has_root &&
                    chain.steps.back().field && chain.steps.back().field->getParent()->isUnion()) {
                    PathKey ukey;
                    ukey.root = chain.is_this_root ? nullptr : chain.root;
                    bool ok = true;
                    for (size_t j = 0; j + 1 < chain.steps.size(); ++j) {
                        if (chain.steps[j].is_array_elem) {
                            ok = false;
                            break;
                        }
                        ukey.fields.push_back(chain.steps[j].as_key_decl());
                    }
                    if (ok) {
                        reset_strict_nested_unions(state, ukey, UnionState::uninitialized());
                        state.set_union(ukey, UnionState::uninitialized());
                        handled = true;
                    }
                }
                if (!handled) {
                    PathKey obj_key;
                    const Expr* path_expr = unwrap_receiver(obj);
                    const bool pointer_receiver = path_expr && path_expr->getType()->isPointerType();
                    bool address_receiver = false;
                    if (pointer_receiver) {
                        if (const auto* address = dyn_cast<UnaryOperator>(path_expr);
                            address && address->getOpcode() == UO_AddrOf) {
                            address_receiver = true;
                            path_expr = strip_trivial(address->getSubExpr());
                        }
                    }
                    if (extract_path_key(path_expr, obj_key)) {
                        if (pointer_receiver && !isa<CXXThisExpr>(path_expr->IgnoreParenImpCasts()) &&
                            !address_receiver)
                            obj_key.fields.push_back(nullptr);
                        // The fallback below may broadly invalidate facts for an aliased
                        // object. Do that before recording this object's ended lifetime,
                        // or the invalidation will widen the fresh uninitialized state.
                        if (md->isTrivial() && state.is_aliased_key(obj_key)) {
                            state.invalidate_all_deref_unions();
                            state.invalidate_all_deref_guards();
                        }
                        QualType receiver_type = path_expr->getType().getCanonicalType();
                        if (receiver_type->isPointerType())
                            receiver_type = receiver_type->getPointeeType().getCanonicalType();
                        if (const RecordDecl* rd = receiver_type->getAsRecordDecl()) {
                            if (rd->isUnion()) {
                                reset_strict_nested_unions(state, obj_key,
                                                           UnionState::uninitialized());
                                state.set_union(obj_key, UnionState::uninitialized());
                            } else if (record_contains_union(rd)) {
                                set_nested_unions_unknown(state, obj_key, rd, 0,
                                                          UnionState::uninitialized());
                            }
                        }
                    } else {
                        invalidate_escaped_expr(obj);
                        state.invalidate_all_deref_unions();
                        state.invalidate_all_deref_guards();
                    }
                }
                return true;
            }
            // Receiver check and call-effect invalidation already ran in VisitCallExpr
            // (which RecursiveASTVisitor executes before VisitCXXMemberCallExpr).
            return true;
        }

        bool VisitCallExpr(CallExpr* call) {
            if (!call) return true;
            const CXXMemberCallExpr* non_dtor_mc = nullptr;
            if (const auto* mc = dyn_cast<CXXMemberCallExpr>(call)) {
                const CXXMethodDecl* md = mc->getMethodDecl();
                const Expr* obj = mc->getImplicitObjectArgument();
                if (diagnose && !suppress_nested && obj &&
                    !expr_contains_glvalue_combinator(obj)) {
                    self.check_union_access(
                        obj, state, /*allow_cis=*/false,
                        (md && isa<CXXDestructorDecl>(md)) ? "destroy" : "read",
                        mc->getSourceRange());
                }
                if (md && isa<CXXDestructorDecl>(md)) {
                    const Expr* receiver = strip_trivial(obj);
                    for (unsigned depth = 0; receiver && depth < 8; ++depth) {
                        const auto* opaque = dyn_cast<OpaqueValueExpr>(receiver);
                        if (!opaque || !opaque->getSourceExpr()) break;
                        receiver = strip_trivial(opaque->getSourceExpr());
                    }
                    if (const auto* conditional = dyn_cast_or_null<ConditionalOperator>(receiver)) {
                        if (!md->isTrivial()) {
                            state.invalidate_all_deref_unions();
                            state.invalidate_all_deref_guards();
                        }
                        for (const Expr* branch : {conditional->getTrueExpr(),
                                                   conditional->getFalseExpr()}) {
                            const UnionAccessChain chain = extract_union_chain(branch);
                            if (!chain_has_union_member(chain) || !chain.has_root ||
                                !chain.steps.back().field ||
                                !chain.steps.back().field->getParent()->isUnion()) {
                                continue;
                            }
                            PathKey key;
                            key.root = chain.is_this_root ? nullptr : chain.root;
                            bool valid = true;
                            for (size_t j = 0; j + 1 < chain.steps.size(); ++j) {
                                if (chain.steps[j].is_array_elem) {
                                    valid = false;
                                    break;
                                }
                                key.fields.push_back(chain.steps[j].as_key_decl());
                            }
                            if (valid) state.set_union(key, UnionState::possibly_uninitialized());
                        }
                    }
                    return true;
                }
                non_dtor_mc = mc;
            }
            llvm::SmallVector<std::pair<PathKey, UnionState>, 4> preserved_nontriv_assign;
            if (const auto* oce = dyn_cast<CXXOperatorCallExpr>(call)) {
                if (oce->getOperator() == OO_Equal && oce->getNumArgs() == 2) {
                    const auto* md = dyn_cast_or_null<CXXMethodDecl>(call->getDirectCallee());
                    const bool is_trivial_copy_or_move_assign =
                        !md || (md->isTrivial() &&
                                (md->isCopyAssignmentOperator() || md->isMoveAssignmentOperator()));
                    if (is_trivial_copy_or_move_assign) {
                        if (diagnose && !suppress_nested &&
                            !expr_contains_glvalue_combinator(oce->getArg(1))) {
                            const bool is_const_read =
                                !md || md->getNumParams() == 0 ||
                                is_const_ref_param(md->getParamDecl(0)->getType());
                            self.check_union_access(oce->getArg(1), state, is_const_read, "read",
                                                    oce->getArg(1)->getSourceRange());
                        }
                        handle_assignment(oce->getArg(0), oce->getArg(1), oce->getSourceRange(),
                                          md && md->isMoveAssignmentOperator());
                        return true;
                    }
                    // Non-trivial `operator=` (including non-trivial implicitly generated
                    // copy/move assignment): do not allow implicit union activation or
                    // source-state propagation; validate receiver as an already-active object
                    // via the normal call path below. If the receiver is an unescaped,
                    // already-active union member containing no unions itself, keep that
                    // active-member fact across the assignment while still escaping it for
                    // subsequent calls.
                    const Expr* recv = oce->getArg(0);
                    const RecordDecl* recv_rd =
                        recv ? recv->getType().getCanonicalType()->getAsRecordDecl() : nullptr;
                    if (recv && recv_rd && !record_contains_union(recv_rd)) {
                        const UnionAccessChain rchain = extract_union_chain(recv);
                        if (chain_has_union_member(rchain) && rchain.has_root) {
                            for (size_t i = 0; i < rchain.steps.size(); ++i) {
                                const AccessStep& st = rchain.steps[i];
                                if (!st.field || !st.field->getParent() ||
                                    !st.field->getParent()->isUnion()) {
                                    continue;
                                }
                                PathKey ukey;
                                ukey.root = rchain.is_this_root ? nullptr : rchain.root;
                                bool key_ok = true;
                                for (size_t j = 0; j < i; ++j) {
                                    if (rchain.steps[j].is_array_elem) {
                                        key_ok = false;
                                        break;
                                    }
                                    ukey.fields.push_back(rchain.steps[j].as_key_decl());
                                }
                                if (!key_ok) break;
                                if (!state.is_aliased_key(ukey)) {
                                    const UnionState pre_st =
                                        state.lookup_union(ukey, ukey.is_local_object());
                                    if (pre_st.kind == UnionState::Kind::Active &&
                                        pre_st.active_field == st.field->getCanonicalDecl()) {
                                        preserved_nontriv_assign.push_back({ukey, pre_st});
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if (call->getBuiltinCallee() == Builtin::BI__builtin_addressof &&
                call->getNumArgs() == 1) {
                if (pre.placement_new_addrs.count(strip_trivial(call)) != 0) return true;
                const bool is_ptr = call->getType()->isPointerType();
                const QualType pt = is_ptr ? call->getType()->getPointeeType() : QualType{};
                const bool escapes =
                    is_ptr && (!pt.isConstQualified() || type_exposes_mutable_union(pt));
                if (diagnose && !suppress_nested && (!escapes || (is_ptr && pt.isConstQualified()))) {
                    self.check_union_access(call->getArg(0), state, true, "read",
                                            call->getSourceRange());
                }
                if (escapes) {
                    invalidate_escaped_expr(call->getArg(0));
                } else if (is_ptr && pt.isConstQualified()) {
                    record_const_alias(call->getArg(0));
                }
                return true;
            }
            const FunctionDecl* callee = call->getDirectCallee();
            if (diagnose && !suppress_nested && callee && callee->isInStdNamespace() &&
                callee->getIdentifier() && callee->getName() == "bit_cast" &&
                call->getNumArgs() == 1) {
                self.check_cast_types(call->getSourceRange(), call->getType().getCanonicalType(),
                                      call->getArg(0), state, fn, /*explicit_cast=*/nullptr,
                                      /*is_reinterpret=*/true, "std::bit_cast");
            }
            const FunctionProtoType* proto = callee ? nullptr : extract_callee_proto(call);
            unsigned param_offset = 0;
            if (isa<CXXOperatorCallExpr>(call)) {
                if (const auto* md = dyn_cast_or_null<CXXMethodDecl>(callee);
                    md && !md->isStatic()) {
                    param_offset = 1;
                }
            }
            const bool is_pure_std_cast =
                (callee && callee->isInStdNamespace() && callee->getIdentifier() &&
                 callee->getName() == "bit_cast" && call->getNumArgs() == 1) ||
                is_std_ref_passthrough_call(call);
            llvm::SmallVector<const Expr*, 4> to_escape;
            llvm::SmallVector<const Expr*, 4> non_recv_escapes;
            bool any_non_const_escape = false;
            // Pass 1: validate all arguments against pre-call state before any invalidation.
            for (unsigned i = 0; i < call->getNumArgs(); ++i) {
                const Expr* arg = call->getArg(i);
                if (i == 0 && param_offset == 1) {
                    const auto* md = cast<CXXMethodDecl>(callee);
                    if (diagnose && !suppress_nested && !expr_contains_glvalue_combinator(arg)) {
                        self.check_union_access(arg, state, /*allow_cis=*/false, "read",
                                                arg->getSourceRange());
                    }
                    if (!md->isConst() || type_exposes_mutable_union(arg->getType())) {
                        to_escape.push_back(arg);
                        any_non_const_escape = true;
                    } else {
                        record_const_alias(arg);
                    }
                    continue;
                }
                QualType ptype;
                if (callee && i >= param_offset && (i - param_offset) < callee->getNumParams()) {
                    ptype = callee->getParamDecl(i - param_offset)->getType();
                } else if (proto && i < proto->getNumParams()) {
                    ptype = proto->getParamType(i);
                }
                const bool is_ref_param = !ptype.isNull() && ptype->isReferenceType();
                const bool is_ptr_param = !ptype.isNull() && ptype->isPointerType();
                if (is_ref_param) {
                    const bool is_const = is_const_ref_param(ptype);
                    if (diagnose && !suppress_nested && !expr_contains_glvalue_combinator(arg) &&
                        pre.glvalue_read_leaves.count(strip_trivial(arg)) == 0) {
                        self.check_union_access(arg, state, is_const, "read",
                                                arg->getSourceRange());
                    }
                    if (is_std_as_const_call(call)) {
                        record_const_alias(arg);
                    } else if (!is_pure_std_cast &&
                               (!is_const || type_exposes_mutable_union(ptype))) {
                        to_escape.push_back(arg);
                        non_recv_escapes.push_back(arg);
                        any_non_const_escape = true;
                    } else if (!is_pure_std_cast && is_const) {
                        record_const_alias(arg);
                    }
                } else if (is_ptr_param) {
                    if (!is_const_ptr_param(ptype) ||
                        type_exposes_mutable_union(ptype->getPointeeType())) {
                        to_escape.push_back(arg);
                        non_recv_escapes.push_back(arg);
                        any_non_const_escape = true;
                    } else {
                        record_const_alias(arg);
                    }
                } else if (ptype.isNull() && arg->getType()->isPointerType() &&
                           (!arg->getType()->getPointeeType().isConstQualified() ||
                            type_exposes_mutable_union(arg->getType()->getPointeeType()))) {
                    to_escape.push_back(arg);
                    non_recv_escapes.push_back(arg);
                    any_non_const_escape = true;
                } else if (!callee && !proto && arg->isLValue() &&
                           (!arg->getType().isConstQualified() ||
                            type_exposes_mutable_union(arg->getType()))) {
                    to_escape.push_back(arg);
                    non_recv_escapes.push_back(arg);
                    any_non_const_escape = true;
                }
            }
            // Pass 2: apply all argument, receiver, and call-effect invalidations.
            for (const Expr* arg : to_escape) {
                invalidate_escaped_expr(arg);
            }
            if (non_dtor_mc) {
                const CXXMethodDecl* md = non_dtor_mc->getMethodDecl();
                const Expr* obj = non_dtor_mc->getImplicitObjectArgument();
                const bool obj_exposes_mut =
                    obj && type_exposes_mutable_union(obj->getType());
                if (md && !md->isStatic() && (!md->isConst() || obj_exposes_mut) && obj) {
                    invalidate_escaped_expr(obj);
                    any_non_const_escape = true;
                } else if (md && !md->isStatic() && md->isConst() && obj) {
                    record_const_alias(obj);
                }
            }
            if (any_non_const_escape || !is_pure_std_cast) {
                state.invalidate_all_deref_unions();
                state.invalidate_all_deref_guards();
            }
            for (const auto& entry : preserved_nontriv_assign) {
                bool invalidated_by_arg = false;
                for (const Expr* arg : non_recv_escapes) {
                    const Expr* unwrapped = unwrap_std_move_forward(arg);
                    if (const auto* uo = dyn_cast_or_null<UnaryOperator>(unwrapped);
                        uo && uo->getOpcode() == UO_AddrOf) {
                        unwrapped = unwrap_std_move_forward(uo->getSubExpr());
                    } else if (const auto* bcall = dyn_cast_or_null<CallExpr>(unwrapped);
                               bcall &&
                               bcall->getBuiltinCallee() == Builtin::BI__builtin_addressof &&
                               bcall->getNumArgs() == 1) {
                        unwrapped = unwrap_std_move_forward(bcall->getArg(0));
                    }
                    PathKey ak;
                    if (!extract_path_key(unwrapped, ak) || ak.has_deref() || ak.root == nullptr ||
                        ak.root->getType()->isReferenceType() || ak.root == entry.first.root) {
                        invalidated_by_arg = true;
                        break;
                    }
                }
                if (!invalidated_by_arg) {
                    state.set_union(entry.first, entry.second);
                }
            }
            return true;
        }
    };

    void analyze_function(FunctionDecl* fn) {
        if (!fn || !fn->hasBody() || fn->isDependentContext()) return;
        if (fn->isDefaulted() || fn->isDeleted()) return;
        if (!in_scope(fn->getLocation())) return;
        if (is_tcb_decl(fn)) return;
        if (!analyzed_fns.insert(fn->getCanonicalDecl()).second) return;

        llvm::SaveAndRestore<const CXXMethodDecl*> method_scope(
            current_method, dyn_cast<CXXMethodDecl>(fn));

        PreScan pre(context, fn->getReturnType()->isReferenceType(),
                    fn->getReturnType()->isReferenceType() &&
                        is_const_ref_param(fn->getReturnType()));
        pre.TraverseStmt(fn->getBody());
        if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fn)) {
            for (const CXXCtorInitializer* ci : ctor->inits()) {
                if (!ci || !ci->getInit()) continue;
                const Expr* target = ci->getInit();
                for (unsigned d = 0; target && d < 8; ++d) {
                    if (const auto* die = dyn_cast<CXXDefaultInitExpr>(target)) {
                        pre.own_ctor_default_inits.insert(die);
                        target = die->getExpr();
                        continue;
                    }
                    break;
                }
                if (!target) continue;
                pre.TraverseStmt(const_cast<Expr*>(target));
                if (ci->isMemberInitializer() && ci->getMember()) {
                    const QualType ftype = ci->getMember()->getType().getCanonicalType();
                    if (ftype->isReferenceType() && expr_contains_glvalue_combinator(target)) {
                        pre.record_glvalue_read_leaves(target, is_const_ref_param(ftype));
                    }
                }
            }
        }

        auto apply_ctor_initializer = [&](const CXXCtorInitializer* ci, FlowState& st,
                                          bool diagnose,
                                          const llvm::DenseSet<const Stmt*>& cfg_stmts) {
            if (!ci) return;
            const Expr* init = ci->getInit();
            if (ci->isBaseInitializer()) {
                if (ci->isBaseVirtual()) return;
                const Type* bt = ci->getBaseClass();
                const auto* brd = bt ? bt->getAsCXXRecordDecl() : nullptr;
                if (!brd || !record_contains_union(brd)) return;
                PathKey base_key;
                base_key.root = nullptr;
                base_key.fields.push_back(brd->getCanonicalDecl());
                if (init) {
                    seed_union_from_init(st, base_key, QualType(bt, 0).getCanonicalType(), init);
                } else {
                    seed_default_nested_unions(st, base_key, brd, false);
                }
                return;
            }
            if (!ci->isMemberInitializer() && !ci->isIndirectMemberInitializer()) return;
            if (const auto* ifd = ci->getIndirectMember()) {
                PathKey cur_key;
                cur_key.root = nullptr;
                const FieldDecl* last_fd = nullptr;
                for (const NamedDecl* nd : ifd->chain()) {
                    const auto* step_fd = dyn_cast<FieldDecl>(nd);
                    if (!step_fd) {
                        last_fd = nullptr;
                        break;
                    }
                    if (step_fd->getParent() && step_fd->getParent()->isUnion()) {
                        st.set_union(cur_key, UnionState::active(step_fd));
                    }
                    cur_key.fields.push_back(step_fd->getCanonicalDecl());
                    last_fd = step_fd->getCanonicalDecl();
                }
                if (last_fd &&
                    record_contains_union(
                        last_fd->getType().getCanonicalType()->getAsRecordDecl())) {
                    if (init) {
                        seed_union_from_init(st, cur_key, last_fd->getType(), init);
                    } else {
                        seed_default_nested_unions(
                            st, cur_key, last_fd->getType().getCanonicalType()->getAsRecordDecl(),
                            false);
                    }
                }
            } else if (const FieldDecl* fd = ci->getMember()) {
                if (fd->getParent() && fd->getParent()->isUnion()) {
                    st.set_union(PathKey{nullptr, {}}, UnionState::active(fd));
                }
                const QualType ftype = fd->getType().getCanonicalType();
                if (ftype->isReferenceType() && init) {
                    const Expr* target = init;
                    for (unsigned d = 0; target && d < 8; ++d) {
                        if (const auto* die = dyn_cast<CXXDefaultInitExpr>(target)) {
                            target = die->getExpr();
                            continue;
                        }
                        break;
                    }
                    if (target) {
                        const QualType ref_ty = ftype.getNonReferenceType();
                        const bool is_const = ref_ty.isConstQualified();
                        const bool exposes_mut = is_const && type_exposes_mutable_union(ref_ty);
                        if (diagnose && !expr_contains_glvalue_combinator(target) &&
                            pre.glvalue_read_leaves.count(strip_trivial(target)) == 0) {
                            check_union_access(target, st, is_const_ref_param(ftype), "read",
                                               target->getSourceRange());
                        }
                        StmtFlow flow(*this, fn, st, /*diagnose=*/false, cfg_stmts, pre, target);
                        flow.apply_ref_binding_effects(target, is_const, exposes_mut);
                    }
                } else if (record_contains_union(ftype->getAsRecordDecl())) {
                    PathKey fkey;
                    fkey.root = nullptr;
                    fkey.fields.push_back(fd->getCanonicalDecl());
                    if (init) {
                        seed_union_from_init(st, fkey, fd->getType(), init);
                    } else {
                        seed_default_nested_unions(st, fkey, ftype->getAsRecordDecl(), false);
                    }
                }
            }
        };

        FlowState entry_state;
        // Seed uninitialized union/record-containing-union members not explicitly named
        // in `ctor->inits()` before CFG execution; explicit initializers run through
        // `CFGInitializer` elements in exact initialization order so conditional
        // branches inside initializers are properly joined before the constructor body.
        if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fn)) {
            const CXXRecordDecl* parent = ctor->getParent();
            if (parent && !ctor->isDelegatingConstructor()) {
                bool has_union_mem_init = false;
                llvm::SmallPtrSet<const FieldDecl*, 8> init_fields;
                for (const CXXCtorInitializer* ci : ctor->inits()) {
                    if (!ci) continue;
                    if (ci->isMemberInitializer()) {
                        if (const FieldDecl* fd = ci->getMember()) {
                            init_fields.insert(fd->getCanonicalDecl());
                            if (fd->getParent() && fd->getParent()->isUnion()) {
                                has_union_mem_init = true;
                            }
                        }
                    } else if (ci->isIndirectMemberInitializer()) {
                        if (const auto* ifd = ci->getIndirectMember()) {
                            for (const NamedDecl* nd : ifd->chain()) {
                                if (const auto* step_fd = dyn_cast<FieldDecl>(nd)) {
                                    init_fields.insert(step_fd->getCanonicalDecl());
                                    if (step_fd->getParent() && step_fd->getParent()->isUnion()) {
                                        has_union_mem_init = true;
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
                if (parent->isUnion()) {
                    if (!has_union_mem_init) {
                        if (const FieldDecl* df = default_union_active_field(parent, false)) {
                            entry_state.set_union(PathKey{nullptr, {}}, UnionState::active(df));
                        }
                    }
                } else {
                    for (const FieldDecl* fd : parent->fields()) {
                        if (init_fields.count(fd->getCanonicalDecl()) != 0) continue;
                        if (const auto* frd = fd->getType().getCanonicalType()->getAsRecordDecl()) {
                            if (!record_contains_union(frd)) continue;
                            PathKey fkey;
                            fkey.root = nullptr;
                            fkey.fields.push_back(fd->getCanonicalDecl());
                            seed_default_nested_unions(entry_state, fkey, frd, false);
                        }
                    }
                }
            }
        }

        CFG::BuildOptions opts;
        opts.AddImplicitDtors = true;
        opts.AddTemporaryDtors = true;
        opts.AddEHEdges = true;
        opts.AddInitializers = isa<CXXConstructorDecl>(fn);
        std::unique_ptr<CFG> cfg = CFG::buildCFG(fn, fn->getBody(), &context, opts);
        if (!cfg) {
            report(fn->getLocation(),
                   "incomplete type confusion analysis: failed to build CFG");
            return;
        }
        if (cfg->size() > 4096) {
            report(fn->getLocation(),
                   "incomplete type confusion analysis: CFG exceeds block limit");
            return;
        }

        llvm::DenseSet<const Stmt*> cfg_stmts;
        for (const CFGBlock* block : *cfg) {
            if (!block) continue;
            for (const CFGElement& elem : *block) {
                if (auto cs = elem.getAs<CFGStmt>()) {
                    if (const Stmt* s = cs->getStmt()) cfg_stmts.insert(s);
                }
            }
        }

        const unsigned nblocks = cfg->getNumBlockIDs();
        std::vector<FlowState> in_states(nblocks);
        std::vector<bool> visited(nblocks, false);
        std::vector<unsigned> visits(nblocks, 0);
        std::deque<const CFGBlock*> worklist;

        const CFGBlock* entry = &cfg->getEntry();
        in_states[entry->getBlockID()] = entry_state;
        visited[entry->getBlockID()] = true;
        worklist.push_back(entry);

        auto is_eh_target = [](const CFGBlock* b) {
            const Stmt* lbl = b ? b->getLabel() : nullptr;
            return lbl && (isa<CXXTryStmt>(lbl) || isa<CXXCatchStmt>(lbl));
        };

        bool hit_cap = false;
        auto propagate_edges = [&](const CFGBlock* block,
                                   const FlowState& state,
                                   const FlowState* eh_state_ptr) {
            const Stmt* term = block->getTerminatorStmt();
            unsigned succ_idx = 0;
            for (const CFGBlock::AdjacentBlock& adj : block->succs()) {
                const unsigned cur_idx = succ_idx++;
                const CFGBlock* succ = adj.getReachableBlock();
                if (!succ) continue;
                FlowState edge_state = state;
                if (term) {
                    if (const auto* sw = dyn_cast<SwitchStmt>(term)) {
                        PathKey obj_key;
                        const Expr* sw_cond = sw->getCond();
                        if (const auto* cv = sw->getConditionVariable(); cv && cv->getInit()) {
                            sw_cond = cv->getInit();
                        }
                        if (const auto* cs = dyn_cast_or_null<CaseStmt>(succ->getLabel())) {
                            if (!cs->getRHS()) {
                                const EnumConstantDecl* ecd = nullptr;
                                if (extract_enum_const(cs->getLHS(), ecd) &&
                                    extract_tag_object(sw_cond, state, context, obj_key, ecd)) {
                                    edge_state.proven_tags[obj_key].insert(ecd);
                                }
                            }
                        }
                    } else if (const auto* bo = dyn_cast<BinaryOperator>(term);
                               bo && (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr)) {
                        const Expr* peeled = strip_trivial(bo->getLHS());
                        while (const auto* lbo = dyn_cast_or_null<BinaryOperator>(peeled)) {
                            if (lbo->getOpcode() == BO_LAnd || lbo->getOpcode() == BO_LOr) {
                                peeled = strip_trivial(lbo->getRHS());
                            } else {
                                break;
                            }
                        }
                        if (cur_idx == 0) {
                            apply_condition(edge_state, peeled, true);
                        } else if (cur_idx == 1) {
                            apply_condition(edge_state, peeled, false);
                        }
                    } else if (isa<IfStmt>(term) || isa<WhileStmt>(term) || isa<ForStmt>(term) ||
                               isa<DoStmt>(term) || isa<ConditionalOperator>(term)) {
                        const Expr* cond = dyn_cast_or_null<Expr>(block->getTerminatorCondition());
                        // Clang's CFG already splits top-level `&&` / `||` into preceding
                        // terminator blocks; peel down to the final RHS operand so a mutation
                        // inside the RHS cannot be overwritten by a stale LHS guard.
                        const Expr* peeled = strip_trivial(cond);
                        while (const auto* lbo = dyn_cast_or_null<BinaryOperator>(peeled)) {
                            if (lbo->getOpcode() == BO_LAnd || lbo->getOpcode() == BO_LOr) {
                                peeled = strip_trivial(lbo->getRHS());
                            } else {
                                break;
                            }
                        }
                        if (cur_idx == 0) {
                            apply_condition(edge_state, peeled, true);
                        } else if (cur_idx == 1) {
                            apply_condition(edge_state, peeled, false);
                        }
                    }
                }
                if (is_eh_target(succ)) {
                    // An exception can unwind from block entry, any intermediate statement,
                    // or block exit; join all reachable intra-block states and clear
                    // externally reachable facts.
                    if (eh_state_ptr) {
                        merge_state_into(edge_state, *eh_state_ptr, /*first=*/false);
                    } else {
                        merge_state_into(edge_state, in_states[block->getBlockID()],
                                         /*first=*/false);
                    }
                    edge_state.invalidate_all_deref_unions();
                    edge_state.invalidate_all_deref_guards();
                }
                const unsigned sid = succ->getBlockID();
                const bool first = !visited[sid];
                if (merge_state_into(in_states[sid], edge_state, first)) {
                    visited[sid] = true;
                    if (visits[sid] < 64) {
                        ++visits[sid];
                        worklist.push_back(succ);
                    } else {
                        hit_cap = true;
                        in_states[sid].widen_all();
                    }
                }
            }
        };

        unsigned steps = 0;
        while (!worklist.empty() && steps < 65536) {
            ++steps;
            const CFGBlock* block = worklist.front();
            worklist.pop_front();
            bool has_eh_succ = false;
            for (const CFGBlock::AdjacentBlock& adj : block->succs()) {
                if (is_eh_target(adj.getReachableBlock())) {
                    has_eh_succ = true;
                    break;
                }
            }
            FlowState state = in_states[block->getBlockID()];
            FlowState eh_state;
            if (has_eh_succ) eh_state = state;
            for (const CFGElement& elem : *block) {
                if (auto cs = elem.getAs<CFGStmt>()) {
                    const Stmt* s = cs->getStmt();
                    if (!s || pre.unevaluated.count(s) != 0) continue;
                    StmtFlow flow(*this, fn, state, /*diagnose=*/false, cfg_stmts, pre, s);
                    flow.TraverseStmt(const_cast<Stmt*>(s));
                    if (has_eh_succ) merge_state_into(eh_state, state, /*first=*/false);
                } else if (auto ci_elem = elem.getAs<CFGInitializer>()) {
                    apply_ctor_initializer(ci_elem->getInitializer(), state, /*diagnose=*/false,
                                           cfg_stmts);
                    if (has_eh_succ) merge_state_into(eh_state, state, /*first=*/false);
                } else if (auto dtor_elem = elem.getAs<CFGImplicitDtor>()) {
                    const CXXDestructorDecl* dtor = dtor_elem->getDestructorDecl(context);
                    if (dtor && !dtor->isTrivial()) {
                        state.invalidate_all_deref_unions();
                        state.invalidate_all_deref_guards();
                        if (has_eh_succ) merge_state_into(eh_state, state, /*first=*/false);
                    }
                }
            }
            propagate_edges(block, state, has_eh_succ ? &eh_state : nullptr);
        }
        if (!worklist.empty()) {
            hit_cap = true;
            for (unsigned bid = 0; bid < nblocks; ++bid) {
                if (visited[bid]) in_states[bid].widen_all();
            }
        }
        if (hit_cap) {
            report(fn->getLocation(),
                   "incomplete type confusion analysis: CFG dataflow did not converge");
        }

        // Second pass: diagnose with converged states.
        for (const CFGBlock* block : *cfg) {
            if (!block || !visited[block->getBlockID()]) continue;
            FlowState state = in_states[block->getBlockID()];
            for (const CFGElement& elem : *block) {
                if (auto cs = elem.getAs<CFGStmt>()) {
                    const Stmt* s = cs->getStmt();
                    if (!s || pre.unevaluated.count(s) != 0) continue;
                    StmtFlow flow(*this, fn, state, /*diagnose=*/true, cfg_stmts, pre, s);
                    flow.TraverseStmt(const_cast<Stmt*>(s));
                } else if (auto ci_elem = elem.getAs<CFGInitializer>()) {
                    apply_ctor_initializer(ci_elem->getInitializer(), state, /*diagnose=*/true,
                                           cfg_stmts);
                } else if (auto dtor_elem = elem.getAs<CFGImplicitDtor>()) {
                    const CXXDestructorDecl* dtor = dtor_elem->getDestructorDecl(context);
                    if (dtor && !dtor->isTrivial()) {
                        state.invalidate_all_deref_unions();
                        state.invalidate_all_deref_guards();
                    }
                }
            }
        }
    }

public:
    static constexpr llvm::StringLiteral gate_name = "type";
    UafWarnings warnings;

    TypeConfusionVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

#if LLVM_VERSION_MAJOR >= 23
    bool TraverseExplicitInstantiationDecl(ExplicitInstantiationDecl*) { return true; }
#endif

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
        return RecursiveASTVisitor<TypeConfusionVisitor>::TraverseCallExpr(call);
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
        return RecursiveASTVisitor<TypeConfusionVisitor>::TraverseIfStmt(stmt);
    }

    bool VisitVarDecl(VarDecl* v) {
        if (!v || v->isLocalVarDeclOrParm() || !v->hasInit() ||
            v->getDeclContext()->isDependentContext() || v->getType()->isDependentType() ||
            v->getInit()->isValueDependent() || v->getInit()->isTypeDependent())
            return true;
        if (!in_scope(v->getLocation())) return true;
        FlowState empty_state;
        llvm::DenseSet<const Stmt*> empty_cfg;
        PreScan pre(context);
        pre.TraverseStmt(v->getInit());
        const QualType vtype = v->getType().getCanonicalType();
        if (vtype->isReferenceType() && expr_contains_glvalue_combinator(v->getInit())) {
            pre.record_glvalue_read_leaves(v->getInit(), is_const_ref_param(vtype));
        }
        StmtFlow flow(*this, nullptr, empty_state, /*diagnose=*/true, empty_cfg, pre, v->getInit());
        const RecordDecl* init_rd = vtype->getAsRecordDecl();
        if (init_rd && !init_rd->isUnion() && record_contains_union(init_rd)) {
            PathKey prefix;
            prefix.root = v->getCanonicalDecl();
            flow.set_aggregate_prefix(std::move(prefix));
        }
        flow.TraverseStmt(v->getInit());
        flow.process_reference_binding(v->getInit(), vtype);
        return true;
    }

    bool VisitFunctionDecl(FunctionDecl* fn) {
        if (fn->isThisDeclarationADefinition()) analyze_function(fn);
        return true;
    }

    bool VisitLambdaExpr(LambdaExpr* le) {
        if (!le) return true;
        CXXMethodDecl* call_op = le->getCallOperator();
        if (call_op) analyze_function(call_op);
        if (const CXXRecordDecl* lambda_cls = le->getLambdaClass(); lambda_cls && call_op) {
            const DeclarationName call_name = call_op->getDeclName();
            for (const Decl* d : lambda_cls->decls()) {
                if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(d);
                    ftd && ftd->getDeclName() == call_name) {
                    for (FunctionDecl* spec : ftd->specializations()) {
                        if (spec && spec->isThisDeclarationADefinition()) {
                            analyze_function(spec);
                        }
                    }
                }
            }
        }
        return true;
    }
};
