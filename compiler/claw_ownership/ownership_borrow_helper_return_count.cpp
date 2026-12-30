#include "claw_ownership/ownership_borrow_helper_store_walker.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>

// Helper return-count summary (integrasi65
// residual): a local callee whose every return
// path proves the result's element count -- an
// exact count from literals and counted
// operations, a nonempty lower bound, or a
// forward of one parameter place (`return xs`,
// `return xs.span()`) -- lets a scan over a
// local bound from the call (or over the call
// result directly) prove exactly as a scan
// over a literal or that parameter place does.
// The summary walk is a bounded grammar over
// the callee body alone, in the same spirit as
// the store proof: anything it does not list
// is unproven, never guessed. A side closure
// handing back one place is the same forward
// without a callee body.
namespace claw::frontend {

using namespace ownership_detail;

using ProofState = helper_store_detail::ProofState;
using ReturnCountInfo =
    helper_store_detail::ReturnCountInfo;
using CountMap = ownership_detail::HelperCountMap;

namespace {

using Key = std::vector<std::string>;
using CountState = std::map<Key, ReturnCountInfo>;

bool isCollectionName(const std::string& name) {
    return name == "Vec" || name == "Span" ||
           name == "Set" || name == "Map" ||
           name == "Queue" || name == "String" ||
           name == "Str" || name == "Array";
}

Key keyOf(
    const std::pair<std::string,
                    std::vector<std::string>>& place) {
    Key key{place.first};
    key.insert(key.end(), place.second.begin(),
               place.second.end());
    return key;
}

void eraseAtUnder(CountState& state, const Key& key) {
    for (auto it = state.begin(); it != state.end();) {
        bool under = it->first.size() >= key.size() &&
                     std::equal(key.begin(), key.end(),
                                it->first.begin());
        it = under ? state.erase(it) : std::next(it);
    }
}

// Merge return infos from several paths: exact
// only on agreement, nonempty only when every
// path proves it, a forward only when every
// path forwards the same parameter place.
ReturnCountInfo mergeInfos(
    const std::vector<ReturnCountInfo>& infos) {
    ReturnCountInfo out;
    if (infos.empty()) {
        return out;
    }
    bool allExact = true;
    bool allNonempty = true;
    bool allForward = true;
    for (const ReturnCountInfo& info : infos) {
        allExact = allExact && info.exact.has_value() &&
                   *info.exact == *infos.front().exact;
        allNonempty =
            allNonempty &&
            (info.nonempty ||
             (info.exact.has_value() &&
              *info.exact >= 1));
        allForward =
            allForward && info.forward.has_value() &&
            info.forward == infos.front().forward;
        out.view = out.view || info.view;
    }
    if (allExact) {
        out.exact = infos.front().exact;
        out.nonempty = *out.exact >= 1;
        out.view = false;
        return out;
    }
    if (allNonempty) {
        out.nonempty = true;
        out.view = false;
        return out;
    }
    if (allForward) {
        out.forward = infos.front().forward;
        return out;
    }
    return ReturnCountInfo{};
}

// Merge branch exit states key by key; a key
// proven on only some paths is unproven after.
CountState mergeStates(
    const std::vector<CountState>& states) {
    CountState out;
    if (states.empty()) {
        return out;
    }
    for (const auto& [key, info] : states.front()) {
        std::vector<ReturnCountInfo> infos{info};
        bool everywhere = true;
        for (size_t i = 1; i < states.size(); ++i) {
            const auto found = states[i].find(key);
            if (found == states[i].end()) {
                everywhere = false;
                break;
            }
            infos.push_back(found->second);
        }
        if (!everywhere) {
            continue;
        }
        ReturnCountInfo merged = mergeInfos(infos);
        if (merged.proven()) {
            out[key] = merged;
        }
    }
    return out;
}

struct SummaryWalk {
    const OwnershipChecker& checker;
    std::map<const FnDecl*, ReturnCountInfo>& cache;
    // Checker-private state the walker hands in:
    // the semantic analyzer for signatures and
    // the declaration lookup by identity.
    const SemanticAnalyzer* semantic = nullptr;
    std::function<FnDecl*(const std::string&)> declOf;
    std::function<ResolvedType(const Expr*)> typeOf;
    std::function<std::optional<MethodSignature>(
        const Expr*)>
        resolveMethod;
    std::function<const FunctionSignature*(const Expr*)>
        resolveCall;
    std::set<const FnDecl*> visiting;
    std::vector<ReturnCountInfo> returns;
    std::vector<std::vector<CountState>*> loopExits;
    bool failed = false;

    ReturnCountInfo summaryOf(FnDecl* fn, int depth);

    // The proven count of one expression in a
    // summary state. Branch expressions walk
    // their blocks from a copy of the state and
    // record any returns inside them.
    ReturnCountInfo infoOf(const Expr* expr,
                           const CountState& state,
                           int depth) {
        ReturnCountInfo out;
        if (!expr || failed) {
            return out;
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(expr)) {
            if (array->isMap) {
                const size_t pairs =
                    array->elements.size() / 2;
                if (pairs <= 1) {
                    out.exact = pairs;
                }
                out.nonempty = pairs >= 1;
                return out;
            }
            if (array->isSet) {
                if (array->elements.size() <= 1) {
                    out.exact = array->elements.size();
                }
                out.nonempty = !array->elements.empty();
                return out;
            }
            out.exact = array->elements.size();
            out.nonempty = !array->elements.empty();
            return out;
        }
        if (const auto* string =
                dynamic_cast<const StringExpr*>(expr)) {
            out.nonempty = !string->value.empty();
            if (string->value.empty()) {
                out.exact = 0;
            }
            return out;
        }
        if (const auto* fstring =
                dynamic_cast<const FStringExpr*>(expr)) {
            for (const FStringPart& part :
                 fstring->parts) {
                out.nonempty = out.nonempty ||
                               !part.text.empty();
            }
            return out;
        }
        if (const auto* borrow =
                dynamic_cast<const BorrowExpr*>(expr)) {
            out = infoOf(borrow->target.get(), state,
                         depth);
            out.view = out.proven();
            return out;
        }
        if (const auto* range =
                dynamic_cast<const BinaryExpr*>(expr);
            range && (range->op == ".." ||
                      range->op == "..=")) {
            const auto* start =
                dynamic_cast<const IntExpr*>(
                    range->left.get());
            const auto* end =
                dynamic_cast<const IntExpr*>(
                    range->right.get());
            if (start && end) {
                long long startValue = 0;
                long long endValue = 0;
                try {
                    startValue = std::stoll(start->value);
                    endValue = std::stoll(end->value);
                } catch (...) {
                    return out;
                }
                const long long count =
                    endValue - startValue +
                    (range->op == "..=" ? 1 : 0);
                if (count >= 0) {
                    out.exact =
                        static_cast<size_t>(count);
                    out.nonempty = count >= 1;
                }
            }
            return out;
        }
        if (const auto place = placeRootAndPath(expr)) {
            const Key key = keyOf(*place);
            const auto found = state.find(key);
            if (found != state.end()) {
                return found->second;
            }
            // A subplace of a forwarded parameter
            // forwards that subplace.
            for (size_t len = key.size(); len-- > 1;) {
                const Key prefix(
                    key.begin(),
                    key.begin() +
                        static_cast<std::ptrdiff_t>(len));
                const auto parent = state.find(prefix);
                if (parent != state.end() &&
                    parent->second.forward.has_value()) {
                    out.forward =
                        parent->second.forward;
                    out.forward->second.insert(
                        out.forward->second.end(),
                        key.begin() +
                            static_cast<std::ptrdiff_t>(
                                len),
                        key.end());
                    out.view = parent->second.view;
                    return out;
                }
            }
            const ResolvedType type =
                typeOf(expr);
            if (type.name == "Array" &&
                type.params.size() == 2 &&
                !type.params[1].name.empty() &&
                std::all_of(
                    type.params[1].name.begin(),
                    type.params[1].name.end(),
                    [](char c) {
                        return c >= '0' && c <= '9';
                    })) {
                out.exact = static_cast<size_t>(
                    std::stoul(type.params[1].name));
                out.nonempty = *out.exact >= 1;
            }
            return out;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(expr)) {
            const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            if (member && call->args.empty() &&
                (member->member == "span" ||
                 member->member == "clone")) {
                out = infoOf(member->object.get(),
                             state, depth);
                out.view =
                    member->member == "span" &&
                    out.proven();
                return out;
            }
            if (member && call->args.empty() &&
                (member->member == "to_string" ||
                 member->member == "as_str")) {
                out = infoOf(member->object.get(),
                             state, depth);
                out.view = false;
                return out;
            }
            if (member && call->args.empty() &&
                (member->member == "default" ||
                 member->member == "new")) {
                const ResolvedType type =
                    typeOf(expr);
                if (isCollectionName(type.name) &&
                    type.name != "Array") {
                    out.exact = 0;
                }
                return out;
            }
            // A local helper call: its summary,
            // with a forwarded parameter resolved
            // against this call's argument.
            const auto method =
                resolveMethod(
                    call->callee.get());
            const FunctionSignature* sig =
                method.has_value()
                    ? &method->function
                    : resolveCall(
                          call->callee.get());
            if (!sig || sig->identity.empty() ||
                (method.has_value() &&
                 method->isBuiltin)) {
                return out;
            }
            FnDecl* innerDecl =
                declOf ? declOf(sig->identity) : nullptr;
            if (!innerDecl) {
                return out;
            }
            std::vector<const Expr*> inputs;
            if (method.has_value() && member) {
                inputs.push_back(member->object.get());
            }
            for (const auto& arg : call->args) {
                inputs.push_back(arg.get());
            }
            const ReturnCountInfo inner =
                summaryOf(innerDecl, depth + 1);
            if (!inner.forward.has_value()) {
                return inner;
            }
            if (inner.forward->first >= inputs.size()) {
                return out;
            }
            out = infoOf(inputs[inner.forward->first],
                         state, depth);
            if (out.forward.has_value()) {
                out.forward->second.insert(
                    out.forward->second.end(),
                    inner.forward->second.begin(),
                    inner.forward->second.end());
            }
            out.view = inner.view || out.view;
            if (!out.proven()) {
                out.view = false;
            }
            return out;
        }
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(expr)) {
            std::vector<ReturnCountInfo> infos;
            for (const BlockStmt* branch :
                 {ifExpr->thenBlock.get(),
                  ifExpr->elseBlock.get()}) {
                if (!branch) {
                    infos.push_back(ReturnCountInfo{});
                    continue;
                }
                CountState branchState = state;
                applyEffects(ifExpr->condition.get(),
                             branchState);
                if (const auto info = tailInfoOf(
                        branch, branchState, depth)) {
                    infos.push_back(*info);
                }
            }
            return mergeInfos(infos);
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(expr)) {
            std::vector<ReturnCountInfo> infos;
            for (const PickBranch& branch :
                 pick->branches) {
                CountState branchState = state;
                applyEffects(pick->value.get(),
                             branchState);
                for (const std::string& binding :
                     branch.bindings) {
                    eraseAtUnder(branchState, {binding});
                }
                if (const auto info = tailInfoOf(
                        branch.body.get(), branchState,
                        depth)) {
                    infos.push_back(*info);
                }
            }
            return mergeInfos(infos);
        }
        return out;
    }

    // Walk a branch block and judge its tail
    // expression in the exit state. Nullopt
    // when every path through the block already
    // returned (those returns are recorded):
    // the branch contributes no fallthrough
    // value to merge. A tail `return` is the
    // branch value itself, judged here rather
    // than recorded a second time.
    std::optional<ReturnCountInfo> tailInfoOf(
        const BlockStmt* block, CountState state,
        int depth) {
        if (!block || block->statements.empty()) {
            return ReturnCountInfo{};
        }
        std::vector<CountState> states{state};
        const size_t last = block->statements.size() - 1;
        for (size_t i = 0; i < last; ++i) {
            states = walkStmt(
                block->statements[i].get(), states,
                depth, false);
            if (failed) {
                return ReturnCountInfo{};
            }
            if (states.empty()) {
                return std::nullopt;
            }
        }
        const Stmt* tail = block->statements[last].get();
        if (const auto* exprStmt =
                dynamic_cast<const ExprStmt*>(tail)) {
            std::vector<ReturnCountInfo> infos;
            for (const CountState& exit : states) {
                infos.push_back(infoOf(
                    exprStmt->expr.get(), exit, depth));
            }
            return mergeInfos(infos);
        }
        if (const auto* ret =
                dynamic_cast<const ReturnStmt*>(tail)) {
            std::vector<ReturnCountInfo> infos;
            for (const CountState& exit : states) {
                infos.push_back(
                    ret->value
                        ? infoOf(ret->value.get(), exit,
                                 depth)
                        : ReturnCountInfo{});
            }
            return mergeInfos(infos);
        }
        states = walkStmt(tail, states, depth, false);
        if (!failed && states.empty()) {
            return std::nullopt;
        }
        return ReturnCountInfo{};
    }

    // Counted mutation effects and conservative
    // erasures of one evaluated expression.
    // `conditional` marks a position that may
    // not run (a branch/closure body): a counted
    // mutation there erases instead of counting.
    void applyEffects(const Expr* expr,
                      CountState& state,
                      bool conditional = false) {
        if (!expr) {
            return;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(expr)) {
            const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            const auto method =
                resolveMethod(
                    call->callee.get());
            const bool builtin =
                method.has_value() && method->isBuiltin;
            if (member && builtin &&
                (method->name == "push" ||
                 method->name == "alloc" ||
                 method->name == "insert" ||
                 method->name == "try_push" ||
                 method->name == "replace" ||
                 method->name == "pop" ||
                 method->name == "remove")) {
                if (const auto place = placeRootAndPath(
                        member->object.get())) {
                    const Key key = keyOf(*place);
                    if (conditional) {
                        eraseAtUnder(state, key);
                    } else {
                        applyEffect(state, key,
                                    method->name);
                    }
                }
                for (const auto& arg : call->args) {
                    applyEffects(arg.get(), state,
                                 conditional);
                }
                return;
            }
            if (member && !builtin) {
                // A user method may mutate its
                // receiver place.
                if (const auto place = placeRootAndPath(
                        member->object.get())) {
                    eraseAtUnder(state, keyOf(*place));
                }
            }
            applyEffects(call->callee.get(), state,
                         conditional);
            for (const auto& arg : call->args) {
                applyEffects(arg.get(), state,
                             conditional);
            }
            return;
        }
        if (const auto* borrow =
                dynamic_cast<const BorrowExpr*>(expr)) {
            if (borrow->isMutable) {
                if (const auto place = placeRootAndPath(
                        borrow->target.get())) {
                    eraseAtUnder(state, keyOf(*place));
                }
                return;
            }
            applyEffects(borrow->target.get(), state,
                         conditional);
            return;
        }
        if (const auto* closure =
                dynamic_cast<const ClosureExpr*>(expr)) {
            // Creating a closure mutates nothing;
            // a later call of it is an unknown
            // call here and erases through its
            // captures only if spelled as a
            // borrow/method above. A closure body
            // mutating a tracked place keeps the
            // summary conservative.
            if (closure->bodyExpr) {
                applyEffects(closure->bodyExpr.get(),
                             state, true);
            }
            return;
        }
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(expr)) {
            applyEffects(member->object.get(), state,
                         conditional);
            return;
        }
        if (const auto* index =
                dynamic_cast<const IndexExpr*>(expr)) {
            applyEffects(index->object.get(), state,
                         conditional);
            applyEffects(index->index.get(), state,
                         conditional);
            return;
        }
        if (const auto* binary =
                dynamic_cast<const BinaryExpr*>(expr)) {
            applyEffects(binary->left.get(), state,
                         conditional);
            applyEffects(binary->right.get(), state,
                         conditional);
            return;
        }
        if (const auto* unary =
                dynamic_cast<const UnaryExpr*>(expr)) {
            applyEffects(unary->operand.get(), state,
                         conditional);
            return;
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(expr)) {
            for (const auto& element : array->elements) {
                applyEffects(element.get(), state,
                             conditional);
            }
            return;
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(expr)) {
            for (const auto& element : tuple->elements) {
                applyEffects(element.get(), state,
                             conditional);
            }
            return;
        }
        if (const auto* shape =
                dynamic_cast<const ShapeInitExpr*>(expr)) {
            for (const ShapeInitField& field :
                 shape->fields) {
                applyEffects(field.value.get(), state,
                             conditional);
            }
            return;
        }
        if (const auto* fstring =
                dynamic_cast<const FStringExpr*>(expr)) {
            for (const FStringPart& part :
                 fstring->parts) {
                applyEffects(part.expr.get(), state,
                             conditional);
            }
            return;
        }
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(expr)) {
            applyEffects(ifExpr->condition.get(), state,
                         conditional);
            for (const BlockStmt* branch :
                 {ifExpr->thenBlock.get(),
                  ifExpr->elseBlock.get()}) {
                if (!branch) {
                    continue;
                }
                for (const auto& stmt :
                     branch->statements) {
                    applyStmtEffects(stmt.get(), state);
                }
            }
            return;
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(expr)) {
            applyEffects(pick->value.get(), state,
                         conditional);
            for (const PickBranch& branch :
                 pick->branches) {
                for (const std::string& binding :
                     branch.bindings) {
                    eraseAtUnder(state, {binding});
                }
                if (branch.body) {
                    for (const auto& stmt :
                         branch.body->statements) {
                        applyStmtEffects(stmt.get(),
                                         state);
                    }
                }
            }
            return;
        }
    }

    void applyStmtEffects(const Stmt* stmt,
                          CountState& state) {
        if (!stmt) {
            return;
        }
        if (const auto* exprStmt =
                dynamic_cast<const ExprStmt*>(stmt)) {
            applyEffects(exprStmt->expr.get(), state,
                         true);
        } else if (const auto* bind =
                       dynamic_cast<const BindingStmt*>(
                           stmt)) {
            applyEffects(bind->value.get(), state, true);
            eraseAtUnder(state, {bind->name});
        } else if (const auto* assign =
                       dynamic_cast<const AssignStmt*>(
                           stmt)) {
            applyEffects(assign->value.get(), state,
                         true);
            if (const auto place = placeRootAndPath(
                    assign->target.get())) {
                eraseAtUnder(state, keyOf(*place));
            }
        } else if (const auto* ret =
                       dynamic_cast<const ReturnStmt*>(
                           stmt)) {
            applyEffects(ret->value.get(), state, true);
        }
    }

    void applyEffect(CountState& state, const Key& key,
                     const std::string& name) {
        const auto found = state.find(key);
        ReturnCountInfo before =
            found == state.end() ? ReturnCountInfo{}
                                 : found->second;
        eraseAtUnder(state, key);
        ReturnCountInfo after;
        if (name == "push" || name == "alloc") {
            if (before.exact.has_value()) {
                after.exact = *before.exact + 1;
            }
            after.nonempty = true;
        } else if (name == "insert" ||
                   name == "replace") {
            if (before.exact.has_value() &&
                *before.exact == 0 &&
                name == "insert") {
                after.exact = 1;
            } else {
                after.exact = before.exact;
            }
            after.nonempty =
                before.nonempty ||
                (before.exact.has_value() &&
                 *before.exact >= 1) ||
                name == "insert";
        } else if (name == "try_push") {
            after.nonempty =
                before.nonempty ||
                (before.exact.has_value() &&
                 *before.exact >= 1);
        } else if (name == "pop" || name == "remove") {
            if (before.exact.has_value()) {
                after.exact =
                    *before.exact == 0
                        ? 0
                        : *before.exact - 1;
                after.nonempty = *after.exact >= 1;
            }
        }
        if (after.proven()) {
            state[key] = after;
        }
    }

    std::vector<CountState> walkBlock(
        const BlockStmt* block,
        std::vector<CountState> states, int depth,
        bool tailAsReturn) {
        if (!block) {
            failed = true;
            return {};
        }
        for (size_t i = 0; i < block->statements.size();
             ++i) {
            const bool last =
                i + 1 == block->statements.size();
            states = walkStmt(
                block->statements[i].get(), states,
                depth, tailAsReturn && last);
            if (failed || states.empty()) {
                return states;
            }
            if (states.size() > 16) {
                states = {mergeStates(states)};
            }
        }
        return states;
    }

    std::vector<CountState> walkStmt(
        const Stmt* stmt, std::vector<CountState> states,
        int depth, bool tailAsReturn) {
        std::vector<CountState> next;
        const auto collect =
            [&](std::vector<CountState> produced) {
                next.insert(next.end(), produced.begin(),
                            produced.end());
            };
        if (const auto* exprStmt =
                dynamic_cast<const ExprStmt*>(stmt)) {
            for (CountState state : states) {
                if (tailAsReturn) {
                    returns.push_back(infoOf(
                        exprStmt->expr.get(), state,
                        depth));
                    continue;
                }
                applyEffects(exprStmt->expr.get(),
                             state);
                next.push_back(std::move(state));
            }
            return next;
        }
        if (const auto* bind =
                dynamic_cast<const BindingStmt*>(stmt)) {
            if (bind->tuplePattern) {
                // Destructured counts are not
                // tracked; the bound names start
                // unproven.
                for (CountState state : states) {
                    applyEffects(bind->value.get(),
                                 state);
                    next.push_back(std::move(state));
                }
                return next;
            }
            for (CountState state : states) {
                ReturnCountInfo info;
                if (bind->value) {
                    info = infoOf(bind->value.get(),
                                  state, depth);
                    applyEffects(bind->value.get(),
                                 state);
                }
                eraseAtUnder(state, {bind->name});
                if (info.proven()) {
                    state[{bind->name}] = info;
                }
                next.push_back(std::move(state));
            }
            return next;
        }
        if (const auto* assign =
                dynamic_cast<const AssignStmt*>(stmt)) {
            const auto place =
                placeRootAndPath(assign->target.get());
            if (!place.has_value() || assign->op != "=") {
                failed = true;
                return {};
            }
            for (CountState state : states) {
                ReturnCountInfo info = infoOf(
                    assign->value.get(), state, depth);
                applyEffects(assign->value.get(),
                             state);
                const Key key = keyOf(*place);
                eraseAtUnder(state, key);
                if (info.proven()) {
                    state[key] = info;
                }
                next.push_back(std::move(state));
            }
            return next;
        }
        if (const auto* ret =
                dynamic_cast<const ReturnStmt*>(stmt)) {
            for (const CountState& state : states) {
                returns.push_back(
                    ret->value
                        ? infoOf(ret->value.get(), state,
                                 depth)
                        : ReturnCountInfo{});
            }
            return next;
        }
        if (const auto* ifStmt =
                dynamic_cast<const IfStmt*>(stmt)) {
            for (CountState state : states) {
                applyEffects(ifStmt->condition.get(),
                             state);
                collect(walkBlock(ifStmt->thenBlock.get(),
                                  {state}, depth, false));
                if (ifStmt->elseBlock) {
                    collect(walkBlock(
                        ifStmt->elseBlock.get(), {state},
                        depth, false));
                } else {
                    next.push_back(state);
                }
            }
            return next;
        }
        if (const auto* pick =
                dynamic_cast<const PickStmt*>(stmt)) {
            for (CountState state : states) {
                applyEffects(pick->value.get(), state);
                for (const PickBranch& branch :
                     pick->branches) {
                    CountState branchState = state;
                    for (const std::string& binding :
                         branch.bindings) {
                        eraseAtUnder(branchState,
                                     {binding});
                    }
                    collect(walkBlock(branch.body.get(),
                                      {branchState},
                                      depth, false));
                }
            }
            return next;
        }
        if (const auto* inner =
                dynamic_cast<const BlockStmt*>(stmt)) {
            return walkBlock(inner, states, depth,
                             false);
        }
        if (const auto* loop =
                dynamic_cast<const LoopStmt*>(stmt)) {
            for (CountState state : states) {
                applyEffects(loop->condition.get(),
                             state);
                std::vector<CountState> exits;
                loopExits.push_back(&exits);
                auto bodyExits = walkBlock(
                    loop->body.get(), {state}, depth,
                    false);
                loopExits.pop_back();
                exits.insert(exits.end(),
                             bodyExits.begin(),
                             bodyExits.end());
                exits.push_back(state);
                next.push_back(mergeStates(exits));
            }
            return next;
        }
        if (const auto* scan =
                dynamic_cast<const ScanStmt*>(stmt)) {
            for (CountState state : states) {
                applyEffects(scan->iterable.get(),
                             state);
                eraseAtUnder(state, {scan->itemName});
                if (!scan->indexName.empty()) {
                    eraseAtUnder(state,
                                 {scan->indexName});
                }
                std::vector<CountState> exits;
                loopExits.push_back(&exits);
                auto bodyExits = walkBlock(
                    scan->body.get(), {state}, depth,
                    false);
                loopExits.pop_back();
                exits.insert(exits.end(),
                             bodyExits.begin(),
                             bodyExits.end());
                exits.push_back(state);
                next.push_back(mergeStates(exits));
            }
            return next;
        }
        if (dynamic_cast<const StopStmt*>(stmt) ||
            dynamic_cast<const SkipStmt*>(stmt)) {
            if (loopExits.empty()) {
                failed = true;
                return {};
            }
            loopExits.back()->insert(
                loopExits.back()->end(), states.begin(),
                states.end());
            return next;
        }
        // Try, scope, raw: unlisted forms keep the
        // summary unproven.
        failed = true;
        return {};
    }
};

ReturnCountInfo SummaryWalk::summaryOf(FnDecl* fn,
                                       int depth) {
    ReturnCountInfo out;
    if (!fn || !fn->body || depth > 4 ||
        visiting.count(fn)) {
        return out;
    }
    const auto cached = cache.find(fn);
    if (cached != cache.end()) {
        return cached->second;
    }
    const FunctionSignature* sig =
        semantic
            ? semantic->lookupFunctionSignature(fn)
            : nullptr;
    if (!sig || !isCollectionName(sig->returnType.name)) {
        cache[fn] = out;
        return out;
    }
    SummaryWalk walk{checker, cache};
    walk.semantic = semantic;
    walk.declOf = declOf;
    walk.typeOf = typeOf;
    walk.resolveMethod = resolveMethod;
    walk.resolveCall = resolveCall;
    walk.visiting = visiting;
    walk.visiting.insert(fn);
    CountState entry;
    const bool hasSelf =
        !fn->params.empty() && fn->params.front().isSelf;
    for (size_t i = 0; i < fn->params.size(); ++i) {
        ReturnCountInfo forward;
        forward.forward = std::pair{
            i, std::vector<std::string>{}};
        const size_t plain = i - (hasSelf ? 1 : 0);
        if (i == 0 && hasSelf &&
            sig->receiverType.has_value()) {
            forward.view =
                sig->receiverType->name == "Span" ||
                !sig->receiverType->viewKind.empty();
        } else if (plain < sig->paramTypes.size()) {
            forward.view =
                sig->paramTypes[plain].name == "Span" ||
                !sig->paramTypes[plain].viewKind.empty();
        }
        entry[{fn->params[i].name}] = forward;
    }
    auto exits = walk.walkBlock(fn->body.get(), {entry},
                                depth, true);
    if (walk.failed || walk.returns.empty()) {
        cache[fn] = out;
        return out;
    }
    // Falling off the end without a tail value
    // is a Unit return: not a proven count.
    if (!exits.empty()) {
        cache[fn] = out;
        return out;
    }
    out = mergeInfos(walk.returns);
    cache[fn] = out;
    return out;
}

} // namespace

ReturnCountInfo
OwnershipChecker::HelperStoreProofWalker::
    callReturnCountInfo(const Expr* expr,
                        const ProofState& state) {
    ReturnCountInfo out;
    if (!expr) {
        return out;
    }
    // A `span()` / borrow spelling of the call
    // result views the same elements.
    bool viewSpelling = false;
    const Expr* inner = expr;
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(inner)) {
        viewSpelling = true;
        inner = borrow->target.get();
    } else if (const auto* call =
                   dynamic_cast<const CallExpr*>(inner)) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            member && call->args.empty() &&
            (member->member == "span" ||
             member->member == "clone")) {
            viewSpelling = member->member == "span";
            inner = member->object.get();
        }
    }
    const auto* call =
        dynamic_cast<const CallExpr*>(inner);
    if (!call) {
        return out;
    }
    const auto resolvePlace =
        [&](const std::pair<std::string,
                            std::vector<std::string>>&
                place,
            bool view) {
            ReturnCountInfo resolved;
            std::vector<std::string> key{place.first};
            key.insert(key.end(), place.second.begin(),
                       place.second.end());
            if (state.nonemptyPlaces.count(key)) {
                resolved.nonempty = true;
                return resolved;
            }
            if (const auto precondition =
                    preconditionForPlace(place, state)) {
                resolved.forward = precondition;
                resolved.view = view || viewSpelling;
            }
            return resolved;
        };
    // A side closure handing back one place:
    // the call result holds that place's
    // elements (integrasi65 residual).
    if (const auto* callee =
            dynamic_cast<const IdentExpr*>(
                call->callee.get())) {
        const auto viewPlace =
            ctx.sideClosureViewPlaces.find(callee->name);
        if (viewPlace != ctx.sideClosureViewPlaces.end()) {
            const auto& place = viewPlace->second.first;
            // An exact local count of the place
            // decides before the precondition.
            std::vector<std::string> key{place.first};
            key.insert(key.end(), place.second.begin(),
                       place.second.end());
            for (const auto& [path, count] :
                 state.localCounts) {
                if (path == key) {
                    out.exact = count;
                    out.nonempty = count >= 1;
                    return out;
                }
            }
            return resolvePlace(place,
                                viewPlace->second.second);
        }
    }
    const auto method =
        checker.resolveMethodSignature(call->callee.get());
    const FunctionSignature* sig =
        method.has_value()
            ? &method->function
            : checker.resolveCallSignature(
                  call->callee.get());
    if (!sig || sig->identity.empty() ||
        (method.has_value() && method->isBuiltin)) {
        return out;
    }
    const auto declIt =
        checker.fnDeclsByIdentity.find(sig->identity);
    if (declIt == checker.fnDeclsByIdentity.end()) {
        return out;
    }
    std::vector<const Expr*> inputs;
    if (method.has_value()) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get())) {
            inputs.push_back(member->object.get());
        }
    }
    for (const auto& arg : call->args) {
        inputs.push_back(arg.get());
    }
    SummaryWalk walk{checker, ctx.returnCountCache};
    walk.semantic = checker.semantic;
    walk.typeOf = [this](const Expr* expr) {
        return checker.typeOfExpr(expr);
    };
    walk.resolveMethod = [this](const Expr* callee) {
        return checker.resolveMethodSignature(callee);
    };
    walk.resolveCall = [this](const Expr* callee) {
        return checker.resolveCallSignature(callee);
    };
    walk.declOf = [this](const std::string& identity) {
        const auto it =
            checker.fnDeclsByIdentity.find(identity);
        return it == checker.fnDeclsByIdentity.end()
                   ? nullptr
                   : it->second;
    };
    const ReturnCountInfo summary =
        walk.summaryOf(declIt->second, ctx.depth);
    if (!summary.forward.has_value()) {
        out = summary;
        out.view = viewSpelling && out.proven();
        return out;
    }
    if (summary.forward->first >= inputs.size()) {
        return out;
    }
    const Expr* arg = inputs[summary.forward->first];
    // The forwarded argument's own proven count
    // decides first; a parameter place (or its
    // alias) records the precondition.
    const CountMap argCounts = localCountsOf(arg, state);
    const auto argRoot = argCounts.find(
        summary.forward->second);
    if (argRoot != argCounts.end()) {
        out.exact = argRoot->second;
        out.nonempty = *out.exact >= 1;
        return out;
    }
    const auto place = unwrappedPlace(arg);
    if (!place.has_value()) {
        // A nested call forwarding again
        // (`pass_xs(make_xs())`).
        out = callReturnCountInfo(arg, state);
        if (out.forward.has_value()) {
            out.forward->second.insert(
                out.forward->second.end(),
                summary.forward->second.begin(),
                summary.forward->second.end());
        }
        out.view = summary.view || out.view;
        if (!out.proven()) {
            out.view = false;
        }
        return out;
    }
    std::pair<std::string, std::vector<std::string>>
        full = *place;
    full.second.insert(full.second.end(),
                       summary.forward->second.begin(),
                       summary.forward->second.end());
    return resolvePlace(full, summary.view);
}

void OwnershipChecker::HelperStoreProofWalker::
    noteCallResultCount(
        const std::vector<std::string>& key,
        const Expr* value, const ProofState& before,
        ProofState& done) {
    const ReturnCountInfo info =
        callReturnCountInfo(value, before);
    if (!info.proven()) {
        return;
    }
    if (info.exact.has_value()) {
        done.localCounts[key] = *info.exact;
        if (*info.exact >= 1) {
            done.nonemptyPlaces.insert(key);
        }
        return;
    }
    if (info.nonempty) {
        done.nonemptyPlaces.insert(key);
        return;
    }
    if (info.forward.has_value() && key.size() == 1 &&
        !paramIndexOf(key.front()).has_value() &&
        key.front() != ctx.valueName) {
        done.placeAliases[key.front()] = {
            *info.forward, info.view};
    }
}

} // namespace claw::frontend
