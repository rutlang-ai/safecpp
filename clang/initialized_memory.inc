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
        unsigned proof = 0;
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
        while (isa_and_nonnull<ParenExpr, ExprWithCleanups>(stmt))
            stmt = parent(stmt);
        return stmt;
    }

    bool constant(const Expr* expr, unsigned limit, unsigned& result) const {
        if (expr->isValueDependent() || !expr->getType()->isIntegralOrEnumerationType())
            return false;
        auto value = expr->getIntegerConstantExpr(context);
        if (!value || value->isNegative() || value->getLimitedValue() > limit) return false;
        result = value->getZExtValue();
        return true;
    }

    // Views share the array's CFG facts. A binding has one immutable
    // origin in this analysis. Reassignment and escapes are unsupported.
    struct View {
        unsigned offset;
        unsigned length;
    };
    llvm::DenseMap<const VarDecl*, View> views;

    static const ClassTemplateSpecializationDecl* span_type(QualType type) {
        const auto* record =
            dyn_cast_or_null<ClassTemplateSpecializationDecl>(type->getAsCXXRecordDecl());
        if (!record || !record->isInStdNamespace() || !record->getIdentifier() ||
            record->getName() != "span")
            return nullptr;
        return record;
    }

    static bool extent_matches(QualType type, unsigned length) {
        const auto* span = span_type(type);
        if (!span || span->getTemplateArgs().size() != 2) return false;
        const auto& arg = span->getTemplateArgs()[1];
        if (arg.getKind() != TemplateArgument::Integral) return false;
        const auto& extent = arg.getAsIntegral();
        return extent.isAllOnes() || extent == length;
    }

    bool slice(const CXXMemberCallExpr* call, View& view) const {
        const auto* method = call->getMethodDecl();
        if (!method || !method->getIdentifier()) return false;
        const auto name = method->getName();
        if (name != "first" && name != "last" && name != "subspan") return false;
        const auto argument = [&](unsigned i, unsigned limit, unsigned& result) {
            if (i < call->getNumArgs()) {
                const auto* arg = call->getArg(i);
                if (i == 1 && isa<CXXDefaultArgExpr>(arg)) {
                    result = limit;
                    return true;
                }
                return constant(arg, limit, result);
            }
            const auto* args = method->getTemplateSpecializationArgs();
            if (!args || i >= args->size() || args->get(i).getKind() != TemplateArgument::Integral)
                return false;
            const auto& n = args->get(i).getAsIntegral();
            if (i == 1 && n.isAllOnes()) {
                result = limit;
                return true;
            }
            if (n.getLimitedValue() > limit) return false;
            result = n.getZExtValue();
            return true;
        };
        unsigned first;
        if (!argument(0, view.length, first)) return false;
        if (name == "subspan") {
            view.offset += first;
            if (!argument(1, view.length - first, view.length)) return false;
        } else {
            if (name == "last") view.offset += view.length - first;
            view.length = first;
        }
        return extent_matches(call->getType(), view.length);
    }

    bool read_count(const Expr* expr, const Expr* data, View view, unsigned& count) const {
        if (constant(expr, view.length, count)) return true;
        const auto* size = dyn_cast<CXXMemberCallExpr>(expr->IgnoreParenImpCasts());
        const auto* ptr = dyn_cast<CXXMemberCallExpr>(data);
        if (!ptr || !size || !size->getMethodDecl() || !size->getMethodDecl()->getIdentifier())
            return false;
        auto name = size->getMethodDecl()->getName();
        if (name != "size" && name != "size_bytes") return false;
        const auto* owner = variable(ptr->getImplicitObjectArgument());
        if (!owner || variable(size->getImplicitObjectArgument()) != owner) return false;
        // An implicit conversion of size() must preserve the full count.
        const unsigned width = context.getIntWidth(expr->getType());
        const unsigned digits = width - expr->getType()->isSignedIntegerType();
        if (digits < 32 && view.length >= (1u << digits)) return false;
        count = view.length;
        return true;
    }

    bool prefix(const CallExpr* call, const Expr* data, const DeclRefExpr* ref, View view) {
        const auto* fn = call->getDirectCallee();
        if (!fn || isa<CXXOperatorCallExpr>(call)) return false;
        for (unsigned i = 0; i + 1 < fn->getNumParams() && i + 1 < call->getNumArgs(); ++i) {
            if (call->getArg(i)->IgnoreParenImpCasts() != data) continue;
            const auto* param = fn->getParamDecl(i);
            const auto type = param->getType();
            if (!type->isPointerType() || !type->getPointeeType().isConstQualified() ||
                !fn->getParamDecl(i + 1)->getType()->isIntegerType())
                return false;
            for (const auto* attr : param->specific_attrs<AnnotateAttr>()) {
                if (attr->getAnnotation() != "safecpp.reads") continue;
                unsigned count;
                const auto* length = call->getArg(i + 1);
                if (read_count(length, data, view, count)) {
                    accesses[ref] = {view.offset, view.offset + count, false};
                    return true;
                }
                // A symbolic prefix is usable only with the same stable count
                // and storage origin. It never proves a fixed byte was stored.
                for (const auto& sweep : sweeps) {
                    if (!sweep.length || sweep.length != variable(length) ||
                        sweep.first != view.offset || sweep.end > view.offset + view.length)
                        continue;
                    const auto type = length->getType();
                    if (context.getIntWidth(type) - type->isSignedIntegerType() <
                        context.getIntWidth(sweep.length->getType()))
                        return false;
                    accesses[ref] = {sweep.first, sweep.end, false, sweep.prefix};
                    return true;
                }
                return false;
            }
        }
        return false;
    }

    bool classify(const DeclRefExpr* ref, View view) {
        const Expr* current = ref;
        const Stmt* use = nullptr;
        bool span = span_type(ref->getType());
        for (;;) {
            const auto parents = context.getParents(*current);
            if (parents.size() != 1) return false;
            if (const auto* local = parents[0].get<VarDecl>()) {
                if (!span || !local->hasLocalStorage() ||
                    local->getDeclContext() != array->getDeclContext() ||
                    !extent_matches(local->getType(), view.length))
                    return false;
                views[local] = view;
                return true;
            }
            use = parents[0].get<Stmt>();
            if (!use) return false;
            if (isa<UnaryExprOrTypeTraitExpr>(use)) return true;
            if (isa<ParenExpr, MaterializeTemporaryExpr, ExprWithCleanups>(use)) {
                current = cast<Expr>(use);
                continue;
            }
            if (const auto* conversion = dyn_cast<ImplicitCastExpr>(use)) {
                const auto kind = conversion->getCastKind();
                if (kind != CK_ArrayToPointerDecay && kind != CK_NoOp && kind != CK_BitCast &&
                    kind != CK_ConstructorConversion)
                    return false;
                current = conversion;
                continue;
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(use)) {
                if (!span_type(ctor->getType()) || !ctor->getNumArgs() ||
                    ctor->getArg(0) != current || ctor->getNumArgs() > 2)
                    return false;
                if (ctor->getNumArgs() == 2 && !constant(ctor->getArg(1), view.length, view.length))
                    return false;
                if (!extent_matches(ctor->getType(), view.length)) return false;
                current = ctor;
                span = true;
                continue;
            }
            if (!span) break;
            if (const auto* op = dyn_cast<CXXOperatorCallExpr>(use)) {
                if (op->getOperator() != OO_Subscript || op->getNumArgs() != 2 ||
                    op->getArg(0) != current)
                    return false;
                return element(op, op->getArg(1), ref, view);
            }
            if (!isa<MemberExpr>(use)) return false;
            const auto* call = dyn_cast_or_null<CXXMemberCallExpr>(parent(use));
            if (!call || !call->getMethodDecl() || !call->getMethodDecl()->getIdentifier())
                return false;
            auto name = call->getMethodDecl()->getName();
            if (name == "size" || name == "size_bytes" || name == "empty") return true;
            if (name == "front" || name == "back") {
                if (!view.length) return false;
                const unsigned index = view.offset + (name == "front" ? 0 : view.length - 1);
                return element(call, index, ref);
            }
            if (name == "data")
                span = false;
            else if (!slice(call, view))
                return false;
            current = call;
        }
        if (const auto* call = dyn_cast<CallExpr>(use))
            return prefix(call, current->IgnoreParenImpCasts(), ref, view);
        const auto* sub = dyn_cast<ArraySubscriptExpr>(use);
        if (!sub || sub->getBase() != current) return false;
        return element(sub, sub->getIdx(), ref, view);
    }

    // For each (loop, storage offset) reserve two compiler-only facts:
    // current = this iteration stored element i, complete = every iteration
    // reaching the increment so far stored it. Both merge by intersection.
    struct Sweep {
        const ForStmt* loop;
        const VarDecl* counter;
        unsigned offset;
        unsigned first;
        unsigned end;
        unsigned current;
        unsigned complete;
        const ParmVarDecl* length;
        unsigned prefix;
    };
    llvm::SmallVector<Sweep, 4> sweeps;
    const ForStmt* active_loop = nullptr;

    bool only_reads(const Stmt* stmt, const VarDecl* counter) const {
        if (!stmt) return true;
        if (const auto* ref = dyn_cast<DeclRefExpr>(stmt); ref && ref->getDecl() == counter) {
            const auto* cast = dyn_cast_or_null<ImplicitCastExpr>(skip_parens(parent(ref)));
            return cast && cast->getCastKind() == CK_LValueToRValue;
        }
        if (isa<LambdaExpr, AsmStmt, GotoStmt, IndirectGotoStmt>(stmt)) return false;
        for (const auto* child : stmt->children())
            if (!only_reads(child, counter)) return false;
        return true;
    }

    bool loop_limit(const Expr* bound, unsigned& end) const {
        if (constant(bound, capacity, end)) return true;
        const auto* size = dyn_cast<CXXMemberCallExpr>(bound->IgnoreParenImpCasts());
        if (!size || !size->getMethodDecl() || !size->getMethodDecl()->getIdentifier())
            return false;
        const auto name = size->getMethodDecl()->getName();
        if (name != "size" && name != "size_bytes") return false;
        auto it = views.find(variable(size->getImplicitObjectArgument()));
        if (it == views.end()) return false;
        end = it->second.length;
        return true;
    }

    const Sweep* sweep_for(const Expr* idx, View view) {
        const auto* loop = active_loop;
        if (!loop || !loop->getCond() || !loop->getInc()) return nullptr;
        const auto* init = dyn_cast_or_null<DeclStmt>(loop->getInit());
        if (!init || !init->isSingleDecl()) return nullptr;
        const auto* counter = dyn_cast<VarDecl>(init->getSingleDecl());
        if (!counter || !counter->hasLocalStorage() || !counter->hasInit() ||
            !counter->getType()->isIntegerType() || counter->getType().isVolatileQualified() ||
            variable(idx) != counter)
            return nullptr;
        for (const auto& sweep : sweeps) {
            if (sweep.loop != loop) continue;
            if (sweep.offset == view.offset)
                return sweep.end <= view.offset + view.length ? &sweep : nullptr;
        }
        const auto* cmp = dyn_cast<BinaryOperator>(loop->getCond()->IgnoreParens());
        const auto* step = dyn_cast<UnaryOperator>(loop->getInc()->IgnoreParens());
        if (!cmp ||
            (cmp->getOpcode() != BO_LT && cmp->getOpcode() != BO_LE && cmp->getOpcode() != BO_NE) ||
            variable(cmp->getLHS()) != counter || !step || !step->isIncrementOp() ||
            variable(step->getSubExpr()) != counter || !only_reads(loop->getBody(), counter))
            return nullptr;
        unsigned begin, end;
        if (!constant(counter->getInit(), view.length, begin)) return nullptr;
        const ParmVarDecl* length = nullptr;
        if (!loop_limit(cmp->getRHS(), end)) {
            // Use the parameter type's entire domain as a capacity proof.
            // A by-value argument cannot change through an external alias.
            length = dyn_cast_or_null<ParmVarDecl>(variable(cmp->getRHS()));
            if (!length || begin != 0 || cmp->getOpcode() != BO_LT ||
                length->getDeclContext() != array->getDeclContext() ||
                !length->getType()->isUnsignedIntegerType() || length->getType()->isBooleanType() ||
                length->getType().isVolatileQualified())
                return nullptr;
            const unsigned width = context.getIntWidth(length->getType());
            if (width > 16 ||
                !only_reads(cast<FunctionDecl>(length->getDeclContext())->getBody(), length))
                return nullptr;
            end = (1u << width) - 1;
        }
        if (cmp->getOpcode() == BO_LE) ++end;
        if (begin > end || end > view.length) return nullptr;
        // The final increment must reach the exclusive bound without wrapping.
        const auto type = counter->getType();
        const unsigned digits = context.getIntWidth(type) - type->isSignedIntegerType();
        if (digits < 32 && end >= (1u << digits)) return nullptr;
        const unsigned bit = capacity + 3 * sweeps.size();
        sweeps.push_back({loop, counter, view.offset, view.offset + begin, view.offset + end, bit,
                          bit + 1, length, bit + 2});
        return &sweeps.back();
    }

    bool element(const Expr* sub, const Expr* idx, const DeclRefExpr* ref, View view) {
        unsigned index;
        if (view.length && constant(idx, view.length - 1, index))
            return element(sub, view.offset + index, ref);
        const auto* sweep = sweep_for(idx, view);
        if (!sweep) return false;
        return element(sub, sweep->current, ref, sweep);
    }

    bool element(const Expr* sub, unsigned index, const DeclRefExpr* ref,
                 const Sweep* sweep = nullptr) {
        const auto* use = skip_parens(parent(sub));
        if (const auto* cast = dyn_cast_or_null<ImplicitCastExpr>(use)) {
            if (cast->getCastKind() != CK_LValueToRValue) return false;
            if (sweep)
                accesses[ref] = {sweep->first, sweep->end, false, sweep->current};
            else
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
                if (capture.capturesVariable() &&
                    views.contains(dyn_cast<VarDecl>(capture.getCapturedVar())))
                    return reject(stmt->getSourceRange(),
                                  "tracked byte array cannot escape into a lambda");
            }
        }
        if (const auto* ref = dyn_cast<DeclRefExpr>(stmt)) {
            auto it = views.find(dyn_cast<VarDecl>(ref->getDecl()));
            if (it != views.end() && !classify(ref, it->second))
                reject(ref->getSourceRange(), "cannot prove access to tracked byte array");
        }
        for (const auto* child : stmt->children()) {
            const auto* loop = dyn_cast<ForStmt>(stmt);
            llvm::SaveAndRestore<const ForStmt*> scope(
                active_loop, loop && child == loop->getBody() ? loop : active_loop);
            collect(child);
        }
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
        views[array] = {0, capacity};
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
                        if (d == array) {
                            bits.reset();
                            if (array->hasInit()) bits.set(0, capacity);
                        }
                        for (const auto& sweep : sweeps) {
                            if (d != sweep.counter) continue;
                            bits.set(sweep.complete);
                            bits.reset(sweep.current);
                        }
                    }
                }
                for (const auto& sweep : sweeps) {
                    if (stmt != sweep.loop->getInc()->IgnoreParens()) continue;
                    if (!bits.test(sweep.current)) bits.reset(sweep.complete);
                    bits.reset(sweep.current);
                }
                auto it = accesses.find(stmt);
                if (it == accesses.end()) continue;
                const auto& access = it->second;
                if (access.write)
                    bits.set(access.first, access.end);
                else if (diagnose && (!access.proof || !bits.test(access.proof)) &&
                         bits.find_first_unset_in(access.first, access.end) >= 0)
                    reject(stmt->getSourceRange(),
                           "read of byte range not initialized on every path");
            }
        };

        std::map<const CFGBlock*, llvm::BitVector> incoming;
        const auto* entry = &graph->getEntry();
        incoming.emplace(entry, llvm::BitVector(capacity + 3 * sweeps.size()));
        std::deque<const CFGBlock*> pending{entry};
        while (!pending.empty()) {
            const auto* block = pending.front();
            pending.pop_front();
            auto out = incoming.at(block);
            transfer(block, out, false);
            unsigned successor = 0;
            for (const auto& edge : block->succs()) {
                const bool exit = successor++ == 1 && block->succ_size() == 2;
                const auto* next = edge.getReachableBlock();
                if (!next) continue;
                // Clang orders the for-condition successors as body, exit.
                // A break bypasses this edge and contributes its own facts.
                auto edge_bits = out;
                if (exit) {
                    for (const auto& sweep : sweeps) {
                        if (block->getTerminatorStmt() != sweep.loop || !out.test(sweep.complete))
                            continue;
                        if (sweep.length)
                            edge_bits.set(sweep.prefix);
                        else
                            edge_bits.set(sweep.first, sweep.end);
                    }
                }
                auto [it, fresh] = incoming.try_emplace(next, edge_bits);
                if (!fresh) {
                    auto merged = it->second;
                    merged &= edge_bits;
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
