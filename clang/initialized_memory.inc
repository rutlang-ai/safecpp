// Included inside the plugin's anonymous namespace. This is a must analysis:
// a set bit means the byte was initialized on every incoming path.
class InitializedMemoryCheck {
    ASTContext& context;
    UafWarnings& warnings;
    const VarDecl* array;
    unsigned capacity = 0;

    struct Access {
        unsigned first;
        unsigned end;
        bool write;
    };
    llvm::DenseMap<const Stmt*, Access> accesses;

    void reject(SourceRange range, const char* reason) {
        auto& source = context.getSourceManager();
        warnings.report(context, source.getExpansionLoc(range.getBegin()), reason,
                        source.getExpansionRange(range));
    }

    const Stmt* parent(const Stmt* stmt) const {
        const auto parents = context.getParents(*stmt);
        return parents.size() == 1 ? parents[0].get<Stmt>() : nullptr;
    }

    const Stmt* skip_parens(const Stmt* stmt) const {
        while (isa_and_nonnull<ParenExpr>(stmt))
            stmt = parent(stmt);
        return stmt;
    }

    bool constant(const Expr* expr, unsigned limit, unsigned& result) const {
        if (expr->isValueDependent()) return false;
        auto value = expr->getIntegerConstantExpr(context);
        if (!value || value->isNegative() || value->getLimitedValue() > limit) return false;
        result = value->getZExtValue();
        return true;
    }

    bool prefix(const CallExpr* call, const DeclRefExpr* ref) {
        const auto* fn = call->getDirectCallee();
        if (!fn || isa<CXXOperatorCallExpr>(call)) return false;
        for (unsigned i = 0; i + 1 < fn->getNumParams() && i + 1 < call->getNumArgs(); ++i) {
            if (call->getArg(i)->IgnoreParenImpCasts() != ref) continue;
            const auto* param = fn->getParamDecl(i);
            const auto type = param->getType();
            if (!type->isPointerType() || !type->getPointeeType().isConstQualified() ||
                !fn->getParamDecl(i + 1)->getType()->isIntegerType())
                return false;
            for (const auto* attr : param->specific_attrs<AnnotateAttr>()) {
                if (attr->getAnnotation() != "safecpp.reads") continue;
                unsigned count;
                if (!constant(call->getArg(i + 1), capacity, count)) return false;
                accesses[ref] = {0, count, false};
                return true;
            }
        }
        return false;
    }

    bool classify(const DeclRefExpr* ref) {
        const Stmt* use = skip_parens(parent(ref));
        if (isa_and_nonnull<UnaryExprOrTypeTraitExpr>(use)) return true;
        while (const auto* cast = dyn_cast_or_null<ImplicitCastExpr>(use)) {
            if (cast->getCastKind() != CK_ArrayToPointerDecay && cast->getCastKind() != CK_NoOp &&
                cast->getCastKind() != CK_BitCast)
                return false;
            use = skip_parens(parent(cast));
        }
        if (const auto* call = dyn_cast_or_null<CallExpr>(use)) return prefix(call, ref);
        const auto* sub = dyn_cast_or_null<ArraySubscriptExpr>(use);
        if (!sub || sub->getBase()->IgnoreParenImpCasts() != ref) return false;
        unsigned index;
        if (!constant(sub->getIdx(), capacity - 1, index)) return false;
        use = skip_parens(parent(sub));
        if (const auto* cast = dyn_cast_or_null<ImplicitCastExpr>(use)) {
            if (cast->getCastKind() != CK_LValueToRValue) return false;
            accesses[ref] = {index, index + 1, false};
            return true;
        }
        const auto* assign = dyn_cast_or_null<BinaryOperator>(use);
        if (!assign || assign->getOpcode() != BO_Assign || assign->getLHS()->IgnoreParens() != sub)
            return false;
        // Only credit standalone stores. Nested assignments could expose an
        // lvalue or depend on unspecified evaluation order between arguments.
        const auto* outer = skip_parens(parent(assign));
        if (!isa_and_nonnull<CompoundStmt, IfStmt, ForStmt, WhileStmt, DoStmt>(outer)) return false;
        accesses[assign] = {index, index + 1, true};
        return true;
    }

    void collect(const Stmt* stmt) {
        if (!stmt) return;
        if (const auto* lambda = dyn_cast<LambdaExpr>(stmt)) {
            for (const auto& capture : lambda->captures()) {
                if (capture.capturesVariable() && capture.getCapturedVar() == array)
                    return reject(stmt->getSourceRange(),
                                  "tracked byte array cannot escape into a lambda");
            }
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(stmt);
            ref && ref->getDecl() == array && !classify(ref))
            reject(ref->getSourceRange(), "cannot prove access to tracked byte array");
        for (const auto* child : stmt->children())
            collect(child);
    }

public:
    InitializedMemoryCheck(ASTContext& context, UafWarnings& warnings, const VarDecl* array)
        : context(context), warnings(warnings), array(array) {}

    void run() {
        const auto* fn = dyn_cast<FunctionDecl>(array->getDeclContext());
        if (fn && fn->isDependentContext()) return; // Analyze concrete instantiations.
        const auto* type = context.getAsConstantArrayType(array->getType());
        if (!fn || !fn->hasBody() || !array->hasLocalStorage() || !type ||
            !type->getElementType()->isAnyCharacterType() ||
            context.getTypeSize(type->getElementType()) != 8 || type->getSize().isZero() ||
            type->getSize().getLimitedValue() > 65536) {
            reject(array->getSourceRange(),
                   "SAFECPP_TRACK_INIT requires a local byte array of 1..65536 bytes");
            return;
        }
        capacity = type->getSize().getZExtValue();
        if (array->hasInit() && !array->getInit()->isConstantInitializer(context, false)) {
            reject(array->getSourceRange(),
                   "tracked byte array requires a constant initializer or no initializer");
            return;
        }
        collect(fn->getBody());
        CFG::BuildOptions options;
        options.setAllAlwaysAdd();
        auto graph = CFG::buildCFG(fn, fn->getBody(), &context, options);
        if (!graph || graph->getNumBlockIDs() > 4096) {
            reject(array->getSourceRange(), "cannot build bounded CFG for tracked byte array");
            return;
        }

        // Some AST contexts (for example nested function bodies) are absent
        // from this graph. Never silently approve a read we cannot place.
        llvm::DenseSet<const Stmt*> represented;
        for (const auto* block : *graph) {
            for (const auto& element : *block) {
                if (auto item = element.getAs<CFGStmt>()) represented.insert(item->getStmt());
            }
        }
        for (const auto& [stmt, access] : accesses) {
            if (!access.write && !represented.contains(stmt))
                reject(stmt->getSourceRange(), "cannot locate tracked byte read in control flow");
        }

        // Clear facts at each declaration, including loop-local lifetimes.
        const auto transfer = [&](const CFGBlock* block, llvm::BitVector& bits, bool diagnose) {
            for (const auto& element : *block) {
                auto item = element.getAs<CFGStmt>();
                if (!item) continue;
                const auto* stmt = item->getStmt();
                if (const auto* decl = dyn_cast<DeclStmt>(stmt)) {
                    for (const auto* d : decl->decls()) {
                        if (d != array) continue;
                        if (array->hasInit())
                            bits.set();
                        else
                            bits.reset();
                    }
                }
                auto it = accesses.find(stmt);
                if (it == accesses.end()) continue;
                const auto& access = it->second;
                if (access.write)
                    bits.set(access.first, access.end);
                else if (diagnose && bits.find_first_unset_in(access.first, access.end) >= 0)
                    reject(stmt->getSourceRange(),
                           "read of byte range not initialized on every path");
            }
        };

        std::map<const CFGBlock*, llvm::BitVector> incoming;
        const auto* entry = &graph->getEntry();
        incoming.emplace(entry, llvm::BitVector(capacity));
        std::deque<const CFGBlock*> pending{entry};
        while (!pending.empty()) {
            const auto* block = pending.front();
            pending.pop_front();
            auto out = incoming.at(block);
            transfer(block, out, false);
            for (const auto& edge : block->succs()) {
                const auto* next = edge.getReachableBlock();
                if (!next) continue;
                auto [it, fresh] = incoming.try_emplace(next, out);
                if (!fresh) {
                    auto merged = it->second;
                    merged &= out;
                    if (merged == it->second) continue;
                    it->second = std::move(merged);
                }
                pending.push_back(next);
            }
        }
        // Wait for the fixed point so loop back edges cannot mask a read.
        for (const auto& [block, state] : incoming) {
            auto bits = state;
            transfer(block, bits, true);
        }
    }
};
