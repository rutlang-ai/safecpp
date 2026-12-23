// One CFG per function. Concrete intervals are half-open. A symbolic interval
// starts at first and has the length of a stable symbol, bounded by limit.
class InitializedMemoryCheck {
    ASTContext& context;
    UafWarnings& warnings;
    const FunctionDecl* fn;
    static constexpr unsigned max_capacity = 65536;

    struct Range {
        const VarDecl* owner = nullptr;
        unsigned first = 0;
        unsigned limit = 0;
        const VarDecl* length = nullptr;
    };
    struct Access {
        Range range;
        bool write;
        unsigned current = 0;
    };
    struct Copy {
        Range source;
        Range destination;
        bool move = false;
        bool literal = false;
    };
    llvm::DenseMap<const Stmt*, Access> accesses;
    llvm::DenseMap<const Stmt*, Copy> copies;

    // Disjoint sorted ranges. Consecutive writes coalesce, including across
    // different views of the same array. Holes must survive a join.
    struct Intervals {
        using Segment = std::pair<unsigned, unsigned>;
        llvm::SmallVector<Segment, 4> fixed;
        std::set<std::pair<unsigned, const VarDecl*>> symbolic;

        bool operator==(const Intervals& b) const {
            return fixed == b.fixed && symbolic == b.symbolic;
        }

        void insert(unsigned first, unsigned end) {
            if (first == end) return;
            auto it = fixed.begin();
            while (it != fixed.end() && it->second < first)
                ++it;
            auto last = it;
            while (last != fixed.end() && last->first <= end) {
                first = std::min(first, last->first);
                end = std::max(end, last->second);
                ++last;
            }
            if (it == last)
                fixed.insert(it, {first, end});
            else {
                *it = {first, end};
                fixed.erase(it + 1, last);
            }
        }

        bool covers(unsigned first, unsigned end) const {
            if (first == end) return true;
            for (auto [lo, hi] : fixed) {
                if (lo > first) break;
                if (hi >= end) return true;
            }
            return false;
        }

        void intersect(const Intervals& other) {
            decltype(fixed) common;
            auto b = other.fixed.begin();
            for (auto [lo, hi] : fixed) {
                while (b != other.fixed.end() && b->second <= lo)
                    ++b;
                for (auto j = b; j != other.fixed.end() && j->first < hi; ++j)
                    common.emplace_back(std::max(lo, j->first), std::min(hi, j->second));
            }
            fixed = std::move(common);
        }
    };

    // Saturate at one beyond the largest supported buffer. Negative signed
    // lengths remain unproven until a guard establishes a lower bound.
    struct Bounds {
        int lo;
        unsigned hi;
        bool operator==(const Bounds& b) const { return lo == b.lo && hi == b.hi; }
    };
    struct State {
        std::map<const VarDecl*, Intervals> initialized;
        std::map<const VarDecl*, Bounds> lengths;
        using Relation = std::pair<const VarDecl*, const VarDecl*>;
        std::set<Relation> at_most;
        llvm::BitVector loop;

        bool operator==(const State& b) const {
            return initialized == b.initialized && lengths == b.lengths && at_most == b.at_most &&
                   loop == b.loop;
        }

        void join(const State& b) {
            for (auto& [owner, ranges] : initialized) {
                const auto& other = b.initialized.at(owner);
                // A full fixed write on one path can satisfy the other
                // path's symbolic prefix. Test before joining length bounds.
                auto common = ranges.symbolic;
                common.insert(other.symbolic.begin(), other.symbolic.end());
                for (auto it = common.begin(); it != common.end();) {
                    Range r{owner, it->first, 0, it->second};
                    if (!contains(r) || !b.contains(r))
                        it = common.erase(it);
                    else
                        ++it;
                }
                ranges.symbolic = std::move(common);
                ranges.intersect(other);
            }
            for (auto it = at_most.begin(); it != at_most.end();) {
                if (!b.at_most.count(*it))
                    it = at_most.erase(it);
                else
                    ++it;
            }
            for (auto& [length, bounds] : lengths) {
                const auto& other = b.lengths.at(length);
                bounds.lo = std::min(bounds.lo, other.lo);
                bounds.hi = std::max(bounds.hi, other.hi);
            }
            loop &= b.loop;
        }

        Bounds bounds(const Range& r) const {
            if (r.length) return lengths.at(r.length);
            return {int(r.limit - r.first), r.limit - r.first};
        }

        bool fits(const Range& r) const {
            auto n = bounds(r);
            return n.lo >= 0 && unsigned(n.lo) <= n.hi && n.hi <= r.limit - r.first;
        }

        bool contains(const Range& r) const {
            const auto& set = initialized.at(r.owner);
            if (r.length) {
                for (auto [start, symbol] : set.symbolic) {
                    if (start == r.first &&
                        (symbol == r.length || at_most.count({r.length, symbol})))
                        return true;
                }
            }
            return set.covers(r.first, r.first + bounds(r).hi);
        }

        void materialize(const VarDecl* length) {
            const auto n = lengths.at(length);
            if (n.lo <= 0 || unsigned(n.lo) > n.hi) return;
            for (auto& [owner, set] : initialized) {
                for (auto [first, symbol] : set.symbolic)
                    if (symbol == length) set.insert(first, first + n.lo);
            }
        }

        void mark(const Range& r) {
            auto& set = initialized.at(r.owner);
            if (r.length) set.symbolic.emplace(r.first, r.length);
            set.insert(r.first, r.first + bounds(r).lo);
        }
    };
    State entry;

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
        const VarDecl* owner;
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

    // A symbol must denote the same value throughout this function. Check
    // both direct writes and reference escapes. Loop-local initializers
    // could produce a different value each iteration.
    const VarDecl* symbol(const Expr* expr) {
        const auto* v = variable(expr);
        if (!v || v->getDeclContext() != fn || !v->getType()->isIntegerType() ||
            v->getType()->isBooleanType() || v->getType().isVolatileQualified() ||
            !expr->getType()->isIntegerType() || expr->getType()->isBooleanType())
            return nullptr;
        const auto type = v->getType();
        const unsigned digits = context.getIntWidth(type) - type->isSignedIntegerType();
        if (!entry.lengths.count(v)) {
            if (!isa<ParmVarDecl>(v)) {
                const auto parents = context.getParents(*v);
                const auto* decl = parents.size() == 1 ? parents[0].get<DeclStmt>() : nullptr;
                if (!v->hasInit() || !v->hasLocalStorage() || !decl ||
                    parent(decl) != fn->getBody())
                    return nullptr;
            }
            if (!only_reads(fn->getBody(), v)) return nullptr;
            entry.lengths[v] = {type->isSignedIntegerType() ? -1 : 0,
                                digits > 16 ? max_capacity + 1 : (1u << digits) - 1};
        }
        return v;
    }

    bool range(const Expr* count, View view, Range& out) {
        unsigned n;
        if (known_size(count, n)) {
            if (n > view.length) return false;
            out = {view.owner, view.offset, view.offset + n};
            return true;
        }
        const auto* length = symbol(count);
        if (!length) return false;
        // A guarded length can also establish that conversion to the sink's
        // count parameter is lossless, even for a narrower parameter.
        const auto type = count->getType();
        const unsigned digits = context.getIntWidth(type) - type->isSignedIntegerType();
        const unsigned limit =
            digits > 16 ? view.length : std::min(view.length, (1u << digits) - 1);
        out = {view.owner, view.offset, view.offset + limit, length};
        return true;
    }

    bool prefix(const CallExpr* call, const Expr* data, const DeclRefExpr* ref, View view) {
        const auto* callee = call->getDirectCallee();
        if (!callee || isa<CXXOperatorCallExpr>(call)) return false;
        const auto id = callee->getBuiltinID();
        const bool fill = id == Builtin::BImemset || id == Builtin::BI__builtin_memset;
        const bool move = id == Builtin::BImemmove || id == Builtin::BI__builtin_memmove;
        const bool copy = id == Builtin::BImemcpy || id == Builtin::BI__builtin_memcpy;
        if ((fill || copy || move) && call->getNumArgs() == 3) {
            const bool dest = call->getArg(0)->IgnoreParenImpCasts() == data;
            if (!dest && (fill || call->getArg(1)->IgnoreParenImpCasts() != data)) return false;
            Range r;
            if (!range(call->getArg(2), view, r)) return false;
            // The returned destination pointer must not become an untracked alias.
            if (dest && !standalone(call)) return false;
            if (fill)
                accesses[call] = {r, true};
            else {
                auto& op = copies[call];
                op.move = move;
                if (dest) {
                    op.destination = r;
                    const auto* literal =
                        dyn_cast<StringLiteral>(call->getArg(1)->IgnoreParenImpCasts());
                    if (literal && literal->getCharByteWidth() == 1) {
                        op.literal = true;
                        op.source.limit =
                            std::min<uint64_t>(literal->getLength() + 1ULL, max_capacity);
                    }
                } else
                    op.source = r;
            }
            return true;
        }
        for (unsigned i = 0; i + 1 < callee->getNumParams() && i + 1 < call->getNumArgs(); ++i) {
            if (call->getArg(i)->IgnoreParenImpCasts() != data) continue;
            const auto* param = callee->getParamDecl(i);
            const auto type = param->getType();
            if (!type->isPointerType() || !type->getPointeeType().isConstQualified() ||
                !callee->getParamDecl(i + 1)->getType()->isIntegerType())
                return false;
            for (const auto* attr : param->specific_attrs<AnnotateAttr>()) {
                if (attr->getAnnotation() != "safecpp.reads") continue;
                Range r;
                if (!range(call->getArg(i + 1), view, r)) return false;
                accesses[ref] = {r, false};
                return true;
            }
        }
        return false;
    }

    bool standalone(const Stmt* stmt) const {
        const auto* outer = skip_parens(parent(stmt));
        if (isa_and_nonnull<CompoundStmt, CaseStmt, DefaultStmt>(outer)) return true;
        if (const auto* branch = dyn_cast_or_null<IfStmt>(outer))
            return branch->getThen() == stmt || branch->getElse() == stmt;
        if (const auto* loop = dyn_cast_or_null<ForStmt>(outer)) return loop->getBody() == stmt;
        if (const auto* loop = dyn_cast_or_null<WhileStmt>(outer)) return loop->getBody() == stmt;
        if (const auto* loop = dyn_cast_or_null<DoStmt>(outer)) return loop->getBody() == stmt;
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
                if (!span || !local->hasLocalStorage() || local->getDeclContext() != fn ||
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
            if (!span) {
                const auto* add = dyn_cast<BinaryOperator>(use);
                if (!add || add->getOpcode() != BO_Add || !add->getType()->isPointerType()) break;
                const auto* step = add->getLHS() == current ? add->getRHS() : add->getLHS();
                unsigned offset;
                if (!constant(step, view.length, offset)) return false;
                view.offset += offset;
                view.length -= offset;
                current = add;
                continue;
            }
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
                return element(call, {view.owner, index, index + 1}, ref);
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
        Range range;
        unsigned current;
        unsigned complete;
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

    bool known_size(const Expr* bound, unsigned& end) const {
        if (constant(bound, max_capacity, end)) return true;
        const auto* size = dyn_cast<CXXMemberCallExpr>(bound->IgnoreParenImpCasts());
        if (!size || !size->getMethodDecl() || !size->getMethodDecl()->getIdentifier())
            return false;
        const auto name = size->getMethodDecl()->getName();
        if (name != "size" && name != "size_bytes") return false;
        auto it = views.find(variable(size->getImplicitObjectArgument()));
        if (it == views.end()) return false;
        end = it->second.length;
        const auto type = bound->getType();
        if (!type->isIntegerType() || type->isBooleanType()) return false;
        const unsigned width = context.getIntWidth(type) - type->isSignedIntegerType();
        return width > 16 || end < (1u << width);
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
        const auto* cmp = dyn_cast<BinaryOperator>(loop->getCond()->IgnoreParens());
        const auto* step = dyn_cast<UnaryOperator>(loop->getInc()->IgnoreParens());
        if (!cmp ||
            (cmp->getOpcode() != BO_LT && cmp->getOpcode() != BO_LE && cmp->getOpcode() != BO_NE) ||
            variable(cmp->getLHS()) != counter || !step || !step->isIncrementOp() ||
            variable(step->getSubExpr()) != counter || !only_reads(loop->getBody(), counter))
            return nullptr;
        unsigned begin, end;
        if (!constant(counter->getInit(), view.length, begin)) return nullptr;
        const auto type = counter->getType();
        const unsigned digits = context.getIntWidth(type) - type->isSignedIntegerType();
        const unsigned maximum = digits > 16 ? max_capacity : (1u << digits) - 1;
        Range r{view.owner, view.offset + begin, 0};
        if (known_size(cmp->getRHS(), end)) {
            if (cmp->getOpcode() == BO_LE) ++end;
            if (begin > end || end > view.length || end > maximum) return nullptr;
            r.limit = view.offset + end;
        } else {
            r.length = symbol(cmp->getRHS());
            if (!r.length || begin != 0 || cmp->getOpcode() != BO_LT) return nullptr;
            r.limit = view.offset + std::min(view.length, maximum);
        }
        for (auto& sweep : sweeps) {
            if (sweep.loop == loop && sweep.range.owner == r.owner &&
                sweep.range.first == r.first) {
                sweep.range.limit = std::min(sweep.range.limit, r.limit);
                return &sweep;
            }
        }
        const unsigned bit = 1 + 2 * sweeps.size();
        sweeps.push_back({loop, counter, r, bit, bit + 1});
        return &sweeps.back();
    }

    bool element(const Expr* sub, const Expr* idx, const DeclRefExpr* ref, View view) {
        unsigned index;
        if (view.length && constant(idx, view.length - 1, index))
            return element(sub, {view.owner, view.offset + index, view.offset + index + 1}, ref);
        const auto* sweep = sweep_for(idx, view);
        if (!sweep) return false;
        return element(sub, sweep->range, ref, sweep->current);
    }

    bool element(const Expr* sub, Range r, const DeclRefExpr* ref, unsigned current = 0) {
        const auto* use = skip_parens(parent(sub));
        if (const auto* cast = dyn_cast_or_null<ImplicitCastExpr>(use)) {
            if (cast->getCastKind() != CK_LValueToRValue) return false;
            accesses[ref] = {r, false, current};
            return true;
        }
        const auto* assign = dyn_cast_or_null<BinaryOperator>(use);
        if (!assign || assign->getOpcode() != BO_Assign ||
            assign->getLHS()->IgnoreParens() != sub || !standalone(assign))
            return false;
        accesses[assign] = {r, true, current};
        return true;
    }

    void track(const VarDecl* array) {
        if (array->getDeclContext() != fn) return;
        bool tracked = false;
        for (const auto* attr : array->specific_attrs<AnnotateAttr>())
            tracked |= attr->getAnnotation() == "safecpp.track_init";
        if (!tracked) return;
        const auto* type = context.getAsConstantArrayType(array->getType());
        if (!array->hasLocalStorage() || !type || !type->getElementType()->isAnyCharacterType() ||
            context.getTypeSize(type->getElementType()) != 8 || type->getSize().isZero() ||
            type->getSize().getLimitedValue() > max_capacity) {
            reject(array->getSourceRange(),
                   "SAFECPP_TRACK_INIT requires a local byte array of 1..65536 bytes");
            return;
        }
        const unsigned capacity = type->getSize().getZExtValue();
        if (array->hasInit() && !array->getInit()->isConstantInitializer(context, false)) {
            reject(array->getSourceRange(),
                   "tracked byte array requires a constant initializer or no initializer");
            return;
        }
        views[array] = {0, capacity, array};
        entry.initialized.try_emplace(array);
    }

    void collect(const Stmt* stmt) {
        if (!stmt) return;
        if (const auto* decl = dyn_cast<DeclStmt>(stmt))
            for (const auto* d : decl->decls())
                if (const auto* var = dyn_cast<VarDecl>(d)) track(var);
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

    // Refine a stable symbol on a comparison edge. Leave complex expressions
    // unknown. At a merge the hull must include both incoming possibilities.
    void refine(State& state, const BinaryOperator* cmp, bool truth) const {
        if (!cmp || !cmp->isComparisonOp() || cmp->getOpcode() == BO_Cmp) return;
        auto op = cmp->getOpcode();
        const Expr* lhs = cmp->getLHS();
        const Expr* rhs = cmp->getRHS();
        if (!state.lengths.count(variable(lhs))) {
            std::swap(lhs, rhs);
            op = BinaryOperator::reverseComparisonOp(op);
        }
        const auto* v = variable(lhs);
        auto it = state.lengths.find(v);
        unsigned n;
        if (it == state.lengths.end() || !lhs->getType()->isIntegerType()) return;
        if (!truth) op = BinaryOperator::negateComparisonOp(op);
        if (auto* other = variable(rhs); other && state.lengths.count(other)) {
            // Record direct comparisons only when signedness cannot reverse
            // the order. No arithmetic on unknown values is needed.
            if (it->second.lo < 0 || state.lengths.at(other).lo < 0) return;
            if (op == BO_GE || op == BO_GT) {
                std::swap(v, other);
                op = BinaryOperator::reverseComparisonOp(op);
            }
            if (op != BO_LT && op != BO_LE && op != BO_EQ) return;
            auto& smaller = state.lengths.at(v);
            auto& larger = state.lengths.at(other);
            state.at_most.emplace(v, other);
            smaller.hi = std::min(smaller.hi, larger.hi);
            larger.lo = std::max(smaller.lo, larger.lo);
            state.materialize(other);
            if (op == BO_EQ) {
                state.at_most.emplace(other, v);
                smaller = larger = {larger.lo, smaller.hi};
                state.materialize(v);
            }
            return;
        }
        if (!known_size(rhs, n)) return;
        auto& b = it->second;
        const unsigned width = context.getIntWidth(lhs->getType());
        const bool converted =
            v->getType()->isSignedIntegerType() && lhs->getType()->isUnsignedIntegerType();
        if (converted && width <= 17) return;
        switch (op) {
        case BO_EQ:
            b.lo = std::max(b.lo, int(n));
            b.hi = std::min(b.hi, n);
            break;
        case BO_GE:
        case BO_GT:
            if (!converted) b.lo = std::max(b.lo, int(n) + (op == BO_GT));
            break;
        case BO_LT:
        case BO_LE:
            if (converted) b.lo = std::max(b.lo, 0);
            b.hi = std::min(b.hi, n - (op == BO_LT && n != 0));
            break;
        default:
            break;
        }
        state.materialize(v);
    }

    const char* transfer_copy(State& state, const Copy& op) const {
        const auto& src = op.source;
        const auto& dst = op.destination;
        if (dst.owner && !state.fits(dst)) return "cannot prove copy destination bounds";
        if (!src.owner) {
            if (!op.literal || !dst.owner || state.bounds(dst).hi > src.limit)
                return "cannot prove initialized copy source";
        } else {
            // Validate the pre-copy snapshot before updating the destination.
            if (!state.fits(src)) return "cannot prove copy source bounds";
            if (!state.contains(src)) return "read of byte range not initialized on every path";
            if (src.owner == dst.owner && !op.move) {
                const unsigned gap =
                    std::max(src.first, dst.first) - std::min(src.first, dst.first);
                if (state.bounds(src).hi > gap) return "cannot prove memcpy ranges are disjoint";
            }
        }
        if (dst.owner) state.mark(dst);
        return nullptr;
    }

    void transfer(const CFGBlock* block, State& state, bool diagnose) {
        for (const auto& element : *block) {
            auto item = element.getAs<CFGStmt>();
            if (!item) continue;
            const auto* stmt = item->getStmt();
            if (const auto* decl = dyn_cast<DeclStmt>(stmt)) {
                for (const auto* d : decl->decls()) {
                    const auto* var = dyn_cast<VarDecl>(d);
                    auto found = state.initialized.find(var);
                    if (found != state.initialized.end()) {
                        found->second = {};
                        if (var->hasInit()) found->second.insert(0, views.lookup(var).length);
                    }
                    for (const auto& sweep : sweeps) {
                        if (var == sweep.counter) {
                            state.loop.set(sweep.complete);
                            state.loop.reset(sweep.current);
                        }
                        if (var == sweep.range.owner) {
                            state.loop.reset(sweep.complete);
                            state.loop.reset(sweep.current);
                        }
                    }
                }
            }
            for (const auto& sweep : sweeps) {
                if (stmt != sweep.loop->getInc()->IgnoreParens()) continue;
                if (!state.loop.test(sweep.current)) state.loop.reset(sweep.complete);
                state.loop.reset(sweep.current);
            }
            if (auto it = copies.find(stmt); it != copies.end()) {
                if (auto* error = transfer_copy(state, it->second); error && diagnose)
                    reject(stmt->getSourceRange(), error);
            }
            auto it = accesses.find(stmt);
            if (it == accesses.end()) continue;
            const auto& a = it->second;
            if (!state.fits(a.range)) {
                if (diagnose)
                    reject(stmt->getSourceRange(), "cannot prove access to tracked byte array");
            } else if (a.write) {
                if (a.current)
                    state.loop.set(a.current);
                else
                    state.mark(a.range);
            } else if (diagnose && (!a.current || !state.loop.test(a.current)) &&
                       !state.contains(a.range)) {
                reject(stmt->getSourceRange(), "read of byte range not initialized on every path");
            }
        }
    }

public:
    InitializedMemoryCheck(ASTContext& context, UafWarnings& warnings, const FunctionDecl* fn)
        : context(context), warnings(warnings), fn(fn) {}

    void run() {
        collect(fn->getBody());
        if (entry.initialized.empty()) return;
        CFG::BuildOptions options;
        options.setAllAlwaysAdd();
        auto graph = CFG::buildCFG(fn, fn->getBody(), &context, options);
        if (!graph || graph->getNumBlockIDs() > 4096) {
            reject(fn->getSourceRange(), "cannot build bounded CFG for tracked byte array");
            return;
        }
        llvm::DenseSet<const Stmt*> represented;
        for (const auto* block : *graph) {
            for (const auto& element : *block)
                if (auto item = element.getAs<CFGStmt>()) represented.insert(item->getStmt());
        }
        for (const auto& [stmt, access] : accesses)
            if (!represented.contains(stmt))
                reject(stmt->getSourceRange(), "cannot locate tracked byte access in control flow");
        for (const auto& [stmt, op] : copies)
            if (!represented.contains(stmt))
                reject(stmt->getSourceRange(), "cannot locate tracked copy in control flow");

        entry.loop.resize(1 + 2 * sweeps.size());
        std::map<const CFGBlock*, State> incoming;
        incoming.emplace(&graph->getEntry(), entry);
        std::deque<const CFGBlock*> pending{&graph->getEntry()};
        while (!pending.empty()) {
            const auto* block = pending.front();
            pending.pop_front();
            auto out = incoming.at(block);
            transfer(block, out, false);
            unsigned successor = 0;
            for (const auto& edge : block->succs()) {
                const bool first = successor++ == 0;
                const auto* next = edge.getReachableBlock();
                if (!next) continue;
                auto path = out;
                if (block->succ_size() == 2) {
                    const auto* term = block->getTerminatorStmt();
                    if (isa_and_nonnull<IfStmt, BinaryOperator>(term))
                        refine(path, dyn_cast_or_null<BinaryOperator>(block->getLastCondition()),
                               first);
                    // Clang orders the for-condition successors as body, exit.
                    // A break bypasses the normal exit and contributes its own facts.
                    if (!first) {
                        for (const auto& sweep : sweeps) {
                            if (term == sweep.loop && out.loop.test(sweep.complete) &&
                                out.fits(sweep.range))
                                path.mark(sweep.range);
                        }
                    }
                }
                auto [it, fresh] = incoming.try_emplace(next, path);
                if (!fresh) {
                    auto merged = it->second;
                    merged.join(path);
                    if (merged == it->second) continue;
                    it->second = std::move(merged);
                }
                pending.push_back(next);
            }
        }
        for (const auto& [block, state] : incoming) {
            auto snapshot = state;
            transfer(block, snapshot, true);
        }
    }
};
