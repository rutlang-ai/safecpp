// Object lifetime and byte-operation gate (roadmap #5):
// - Rejects memcpy/memmove/memset/bcopy/bzero (including std:: and __builtin_
//   variants) on non-trivially-copyable or polymorphic object pointers, even
//   when routed through explicit void*/byte-pointer casts.
// - Rejects constant-size bytewise overruns of known objects or arrays.
// - Rejects reinterpreting raw byte storage (char/signed char/unsigned char/
//   std::byte arrays or pointers, including casts through void* from raw byte
//   storage) as a non-implicit-lifetime type, or from under-aligned / undersized
//   byte arrays (including constant byte offsets such as `buf + 1` or `&buf[k]`).
// - Avoids false positives on opaque C callback `void*` context pointers.
class ObjectLifetimeVisitor : public RecursiveASTVisitor<ObjectLifetimeVisitor> {
    ASTContext& context;
    std::string checkout;
    std::set<std::pair<unsigned, std::string>> reported;

    bool in_scope(SourceLocation loc) const {
        const auto& source = context.getSourceManager();
        loc = source.getExpansionLoc(loc);
        if (loc.isInvalid() || source.isInSystemHeader(loc)) return false;
        const auto file = source.getFileEntryRefForID(source.getFileID(loc));
        if (!file) return false;
        const llvm::StringRef name = file->getName();
        const llvm::StringRef real = file->getFileEntry().tryGetRealPathName();
        // Narrow TCB for reviewed safecpp byte/lifetime primitives.
        if (name.ends_with("/safecpp/object_lifetime.h") ||
            real.ends_with("/safecpp/object_lifetime.h") ||
            name.ends_with("/safecpp/bounded_io.h") ||
            real.ends_with("/safecpp/bounded_io.h"))
            return false;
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
        warnings.report(context, loc, ("[lifetime] " + reason).c_str(), sm.getExpansionRange(range));
    }

    // Strict raw byte element types (excludes opaque `void`).
    static bool is_strict_byte_type(QualType type) {
        type = type.getCanonicalType().getUnqualifiedType();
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

    static bool is_raw_byte_or_void(QualType type) {
        type = type.getCanonicalType().getUnqualifiedType();
        return type->isVoidType() || is_strict_byte_type(type);
    }

    static const Expr* unwrap_to_pre_void_ptr(const Expr* expr) {
        while (expr) {
            expr = expr->IgnoreParens();
            if (const auto* cast = dyn_cast<ImplicitCastExpr>(expr)) {
                const auto kind = cast->getCastKind();
                if (kind == CK_BitCast || kind == CK_NoOp || kind == CK_LValueToRValue ||
                    kind == CK_ArrayToPointerDecay) {
                    expr = cast->getSubExpr();
                    continue;
                }
            }
            if (const auto* cast = dyn_cast<ExplicitCastExpr>(expr)) {
                const QualType dst = cast->getType().getCanonicalType();
                if (dst->isPointerType() && is_raw_byte_or_void(dst->getPointeeType())) {
                    expr = cast->getSubExpr();
                    continue;
                }
            }
            if (const auto* cleanups = dyn_cast<ExprWithCleanups>(expr)) {
                expr = cleanups->getSubExpr();
                continue;
            }
            break;
        }
        return expr;
    }

    static QualType underlying_object_type(const Expr* expr) {
        const Expr* inner = unwrap_to_pre_void_ptr(expr);
        if (!inner) return {};
        QualType t = inner->getType().getCanonicalType();
        if (t->isConstantArrayType() || t->isIncompleteArrayType()) {
            const auto* arr = t->getAsArrayTypeUnsafe();
            return arr ? arr->getElementType() : QualType{};
        }
        if (t->isPointerType()) return t->getPointeeType();
        return {};
    }

    bool known_storage_size(const Expr* expr, uint64_t& bytes) const {
        const Expr* inner = unwrap_to_pre_void_ptr(expr);
        if (!inner) return false;
        QualType t = inner->getType().getCanonicalType();
        if (t->isConstantArrayType()) {
            if (t->isDependentType()) return false;
            bytes = context.getTypeSizeInChars(t).getQuantity();
            return true;
        }
        if (const auto* op = dyn_cast<UnaryOperator>(inner); op && op->getOpcode() == UO_AddrOf) {
            QualType sub = op->getSubExpr()->getType().getCanonicalType();
            if (!sub->isDependentType() && !sub->isIncompleteType() && !sub->isVoidType()) {
                bytes = context.getTypeSizeInChars(sub).getQuantity();
                return true;
            }
        }
        return false;
    }

    static bool is_nontrivial_or_polymorphic(const ASTContext& ctx, QualType type,
                                             bool check_polymorphic) {
        type = type.getCanonicalType().getUnqualifiedType();
        if (type.isNull() || type->isDependentType() || type->isIncompleteType() ||
            is_raw_byte_or_void(type))
            return false;
        if (!type.isTriviallyCopyableType(ctx)) return true;
        if (check_polymorphic) {
            if (const auto* rd = type->getAsCXXRecordDecl(); rd && rd->hasDefinition()) {
                if (rd->isPolymorphic() || rd->getNumVBases() > 0) return true;
            }
        }
        return false;
    }

    // Resolve a direct byte-array storage declaration plus any constant byte offset
    // (supports `buf`, `&buf[k]`, `buf + k`, and `k + buf`).
    const ValueDecl* direct_storage_decl(const Expr* expr, int64_t& byte_offset) const {
        byte_offset = 0;
        expr = unwrap_to_pre_void_ptr(expr);
        if (!expr) return nullptr;

        if (const auto* bin = dyn_cast<BinaryOperator>(expr);
            bin && (bin->getOpcode() == BO_Add || bin->getOpcode() == BO_Sub)) {
            const Expr* lhs = bin->getLHS()->IgnoreParenImpCasts();
            const Expr* rhs = bin->getRHS()->IgnoreParenImpCasts();
            if (bin->getOpcode() == BO_Add) {
                if (auto val = rhs->getIntegerConstantExpr(context);
                    val && val->isSignedIntN(63)) {
                    int64_t base_off = 0;
                    if (const auto* decl = direct_storage_decl(lhs, base_off)) {
                        byte_offset = base_off + val->getSExtValue();
                        return decl;
                    }
                }
                if (auto val = lhs->getIntegerConstantExpr(context);
                    val && val->isSignedIntN(63)) {
                    int64_t base_off = 0;
                    if (const auto* decl = direct_storage_decl(rhs, base_off)) {
                        byte_offset = base_off + val->getSExtValue();
                        return decl;
                    }
                }
            }
            return nullptr;
        }

        if (const auto* op = dyn_cast<UnaryOperator>(expr); op && op->getOpcode() == UO_AddrOf)
            expr = op->getSubExpr()->IgnoreParens();
        if (const auto* arr = dyn_cast<ArraySubscriptExpr>(expr)) {
            if (const auto* idx = arr->getIdx()) {
                if (auto val = idx->getIntegerConstantExpr(context);
                    val && val->isSignedIntN(63)) {
                    byte_offset = val->getSExtValue();
                    expr = arr->getBase()->IgnoreParenImpCasts();
                } else {
                    return nullptr;
                }
            }
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(expr))
            return dyn_cast<ValueDecl>(ref->getDecl());
        if (const auto* mem = dyn_cast<MemberExpr>(expr))
            return dyn_cast<ValueDecl>(mem->getMemberDecl());
        return nullptr;
    }

    static bool is_byte_op_name(llvm::StringRef name, bool& is_fill, bool& is_bzero,
                                bool& is_bcopy) {
        is_fill = false;
        is_bzero = false;
        is_bcopy = false;
        if (name == "memcpy" || name == "memmove" || name == "__builtin_memcpy" ||
            name == "__builtin_memmove")
            return true;
        if (name == "bcopy" || name == "__builtin_bcopy") {
            is_bcopy = true;
            return true;
        }
        if (name == "memset" || name == "__builtin_memset") {
            is_fill = true;
            return true;
        }
        if (name == "bzero" || name == "__builtin_bzero") {
            is_fill = true;
            is_bzero = true;
            return true;
        }
        return false;
    }

    void check_byte_arg(const CallExpr* call, const Expr* arg, bool is_fill) {
        QualType pointee = underlying_object_type(arg);
        if (pointee.isNull()) return;
        if (is_nontrivial_or_polymorphic(context, pointee, is_fill)) {
            std::string name = pointee.getUnqualifiedType().getAsString();
            report(call->getSourceRange(),
                   std::string(is_fill ? "bytewise fill of non-trivially-copyable or polymorphic type '"
                                       : "bytewise copy of non-trivially-copyable type '") +
                       name + "'");
        }
    }

    static uint64_t effective_alignment(uint64_t base_align, uint64_t offset) {
        if (offset == 0) return base_align;
        const uint64_t lowbit = offset & (~offset + 1);
        return lowbit < base_align ? lowbit : base_align;
    }

    void check_raw_storage_cast(const ExplicitCastExpr* cast) {
        const QualType dst_type = cast->getType().getCanonicalType();
        if (!dst_type->isPointerType()) return;
        const QualType target = dst_type->getPointeeType().getCanonicalType().getUnqualifiedType();
        if (target->isDependentType() || target->isIncompleteType() || target->isFunctionType() ||
            is_raw_byte_or_void(target))
            return;

        // Unwrap casts to void* so `reinterpret_cast<T*>(static_cast<void*>(byte_buf))`
        // is inspected, while genuinely opaque `void* ctx` callback pointers are NOT
        // falsely treated as raw byte buffers.
        const Expr* src = unwrap_to_pre_void_ptr(cast->getSubExpr());
        if (!src) return;
        const QualType src_ptr_type = src->getType().getCanonicalType();
        if (!src_ptr_type->isPointerType() && !src_ptr_type->isArrayType()) return;
        const QualType src_pointee =
            src_ptr_type->isPointerType()
                ? src_ptr_type->getPointeeType()
                : src_ptr_type->getAsArrayTypeUnsafe()->getElementType();
        if (!is_strict_byte_type(src_pointee)) return;

        const bool is_implicit_lifetime =
            target.isTriviallyCopyableType(context) &&
            (!target->getAsCXXRecordDecl() ||
             !target->getAsCXXRecordDecl()->hasDefinition() ||
             target->getAsCXXRecordDecl()->hasTrivialDestructor());

        if (!is_implicit_lifetime) {
            report(cast->getSourceRange(),
                   "raw storage cast to non-implicit-lifetime type '" +
                       target.getAsString() + "'");
            return;
        }

        int64_t byte_offset = 0;
        if (const auto* storage_decl = direct_storage_decl(src, byte_offset)) {
            const QualType storage_type = storage_decl->getType().getCanonicalType();
            if (storage_type->isConstantArrayType() && !storage_type->isDependentType()) {
                const QualType elem = storage_type->getAsArrayTypeUnsafe()->getElementType();
                if (is_strict_byte_type(elem)) {
                    const uint64_t storage_size =
                        context.getTypeSizeInChars(storage_type).getQuantity();
                    const uint64_t target_size =
                        context.getTypeSizeInChars(target).getQuantity();
                    if (byte_offset < 0 || static_cast<uint64_t>(byte_offset) > storage_size ||
                        storage_size - static_cast<uint64_t>(byte_offset) < target_size) {
                        report(cast->getSourceRange(),
                               "raw storage cast from undersized storage to '" +
                                   target.getAsString() + "'");
                        return;
                    }
                    const uint64_t storage_align =
                        context.getDeclAlign(storage_decl).getQuantity();
                    const uint64_t eff_align =
                        effective_alignment(storage_align, static_cast<uint64_t>(byte_offset));
                    const uint64_t target_align =
                        context.getTypeAlignInChars(target).getQuantity();
                    if (eff_align < target_align) {
                        report(cast->getSourceRange(),
                               "raw storage cast from under-aligned storage to '" +
                                   target.getAsString() + "'");
                    }
                }
            }
        }
    }

public:
    static constexpr llvm::StringLiteral gate_name = "lifetime";
    UafWarnings warnings;

    ObjectLifetimeVisitor(ASTContext& context, std::string checkout)
        : context(context), checkout(std::move(checkout)) {}

    bool shouldVisitTemplateInstantiations() const { return true; }

    bool VisitCallExpr(const CallExpr* call) {
        const auto* fn = call->getDirectCallee();
        if (!fn || isa<CXXMethodDecl>(fn) || !fn->getIdentifier()) return true;
        if (!in_scope(call->getExprLoc())) return true;
        bool is_fill = false, is_bzero = false, is_bcopy = false;
        if (!is_byte_op_name(fn->getName(), is_fill, is_bzero, is_bcopy)) return true;

        if (is_bzero) {
            if (call->getNumArgs() < 2) return true;
            check_byte_arg(call, call->getArg(0), true);
            if (auto count = call->getArg(1)->getIntegerConstantExpr(context);
                count && !count->isNegative()) {
                uint64_t cap = 0;
                if (known_storage_size(call->getArg(0), cap) &&
                    count->getZExtValue() > cap) {
                    report(call->getSourceRange(),
                           "bytewise operation size exceeds object storage");
                }
            }
            return true;
        }

        if (call->getNumArgs() < 3) return true;
        const Expr* dst = is_bcopy ? call->getArg(1) : call->getArg(0);
        const Expr* src = is_fill ? nullptr : (is_bcopy ? call->getArg(0) : call->getArg(1));
        const Expr* len = call->getArg(2);

        check_byte_arg(call, dst, is_fill);
        if (src) check_byte_arg(call, src, false);

        if (auto count = len->getIntegerConstantExpr(context); count && !count->isNegative()) {
            const uint64_t bytes = count->getZExtValue();
            uint64_t dst_cap = 0;
            if (known_storage_size(dst, dst_cap) && bytes > dst_cap) {
                report(call->getSourceRange(),
                       "bytewise operation size exceeds destination storage");
            }
            uint64_t src_cap = 0;
            if (src && known_storage_size(src, src_cap) && bytes > src_cap) {
                report(call->getSourceRange(),
                       "bytewise operation size exceeds source storage");
            }
        }
        return true;
    }

    bool VisitCXXReinterpretCastExpr(const CXXReinterpretCastExpr* cast) {
        if (in_scope(cast->getExprLoc())) check_raw_storage_cast(cast);
        return true;
    }

    bool VisitCStyleCastExpr(const CStyleCastExpr* cast) {
        if (in_scope(cast->getExprLoc())) check_raw_storage_cast(cast);
        return true;
    }
};
