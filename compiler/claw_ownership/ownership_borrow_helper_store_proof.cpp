#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

// Helper-store proof (integrasi60 residual, split
// from ownership_borrow_sibling_transfers.cpp): a
// local callee body stores its value parameter into
// a `ref mut` parameter place on every path --
// directly, in both branches of a branch store,
// through a forwarding helper, or as a bound-result
// store whose result the body returns intact --
// beside harmless side expressions (a compute call,
// an f-string, a println, a header read), and never
// drops, extracts, calls, or escapes the value or
// the stored element. The extraction form proves
// every return path hands an element extracted from
// one `ref mut` parameter place back intact.
// Anything else keeps the ordinary conflict; the
// proof never guesses a body is clean.
namespace claw::frontend {

using namespace ownership_detail;

namespace {

struct ProofState {
    bool stored = false;
    // Local binding holding a bound-result /
    // extraction result not yet returned: dropping
    // it would drop the handed-back element, so
    // every return must carry it and it must not
    // fall out of its block.
    std::string boundResult;
    int boundDepth = 0;
    // Whether the pending bound result may hand the
    // incoming or the replaced old element back:
    // carried with the pending result until a return
    // (or an assign into a parameter place) decides
    // the caller classification.
    bool boundIncoming = false;
    bool boundOld = false;
    // The pending result is the old element of a
    // bound store of another element into a
    // parameter place: it may be the guarded
    // element already stored there, or the value
    // just stored and replaced back out
    // (integrasi62 audit).
    bool boundOtherOld = false;
    // Exact element counts of local places in this
    // body (root name plus field/index path), proven
    // from literals and counted stores/extractions
    // in the walk: a scan over a place whose count
    // is proven nonempty runs its body, exactly as
    // a scan over a nonempty literal does
    // (integrasi62 residual).
    std::map<std::vector<std::string>, size_t>
        localCounts;
};

enum class ExprContext {
    Discard,
    Return,
    Bind,
    Assign,
    Tail,
};

struct ProofContext {
    FnDecl* fn = nullptr;
    std::string valueName;
    bool extractionMode = false;
    int depth = 0;
    std::set<std::pair<const FnDecl*, size_t>>*
        visitingStore = nullptr;
    std::set<const FnDecl*>* visitingExtraction =
        nullptr;
    std::optional<std::pair<size_t,
                            std::vector<std::string>>>
        target;
    std::string targetName;
    bool handBackIncoming = false;
    bool handBackOld = false;
    std::optional<size_t> paramPlaceParam;
    // Side expressions and assign targets, scanned
    // once the target is known: the target may be
    // mentioned only as a header read's receiver,
    // and never as an assign target.
    std::vector<const Expr*> sideExprs;
    std::vector<const Expr*> assignTargets;
    // Local closure bindings proven side beside the
    // store (integrasi61 residual): defined in this
    // body from a closure literal capturing only
    // body locals or parameter places, with a side
    // body. Scoped by
    // proveBlock save/restore, so a shadowing inner
    // definition never leaks out.
    std::set<std::string> sideClosures;
    // Captures of each registered side closure, so
    // calling one ends the local-count proof of
    // every place it may mutate.
    std::map<std::string, std::set<std::string>>
        sideClosureCaptures;
    // Exit-state collectors of enclosing exactly-once
    // loop/scan bodies: a `stop` appends its states
    // to the innermost collector, a `skip` (and a
    // falling-through body) appends to the innermost
    // continue collector and re-enters the body.
    std::vector<std::vector<ProofState>*> loopExits;
    std::vector<std::vector<ProofState>*>
        loopContinues;
    // Scan item/index values known exactly while
    // unrolling a literal/count-proven scan, so a
    // condition on the item (`if n == 1 { skip }`
    // over `vec[1, 2]`) decides per element. An
    // assign or shadowing binding of the name ends
    // the proof for the rest of the walk.
    std::map<std::string, long long> literalBindings;
    bool countUnproven = false;
    bool failed = false;
};

} // namespace

std::optional<OwnershipChecker::HelperStoreProof>
OwnershipChecker::proveHelperStore(FnDecl* fn,
                                   size_t valueIndex) const {
    const auto key = std::pair{fn, valueIndex};
    const auto cached = helperStoreProofCache.find(key);
    if (cached != helperStoreProofCache.end()) {
        return cached->second;
    }
    std::set<std::pair<const FnDecl*, size_t>> visiting;
    auto result =
        proveHelperStoreInner(fn, valueIndex, 0, visiting);
    helperStoreProofCache.emplace(key, result);
    return result;
}

std::optional<OwnershipChecker::HelperStoreProof>
OwnershipChecker::proveHelperExtraction(FnDecl* fn) const {
    const auto cached =
        helperExtractionProofCache.find(fn);
    if (cached != helperExtractionProofCache.end()) {
        return cached->second;
    }
    std::set<const FnDecl*> visiting;
    auto result =
        proveHelperExtractionInner(fn, 0, visiting);
    helperExtractionProofCache.emplace(fn, result);
    return result;
}

// The shared body walk for the store and extraction
// proofs. Returns the proof, or nullopt when any
// path drops, escapes, or fails to store/extract.
std::optional<OwnershipChecker::HelperStoreProof>
OwnershipChecker::proveHelperBody(FnDecl* fn,
                const std::string& valueName,
                bool extractionMode, int depth,
                std::set<std::pair<const FnDecl*, size_t>>&
                    visitingStore,
                std::set<const FnDecl*>&
                    visitingExtraction) const {
    if (!fn || !fn->body || depth > 4) {
        return std::nullopt;
    }
    const FunctionSignature* fnSig =
        semantic
            ? semantic->lookupFunctionSignature(fn)
            : nullptr;
    if (!fnSig) {
        return std::nullopt;
    }
    const bool hasSelf = !fn->params.empty() &&
        fn->params.front().isSelf;
    const auto paramType =
        [&](size_t index) -> std::optional<ResolvedType> {
        if (index == 0 && hasSelf) {
            return fnSig->receiverType;
        }
        const size_t plain = index - (hasSelf ? 1 : 0);
        if (plain < fnSig->paramTypes.size()) {
            return fnSig->paramTypes[plain];
        }
        return std::nullopt;
    };
    const auto paramIndexOf =
        [&](const std::string& name)
        -> std::optional<size_t> {
        for (size_t i = 0; i < fn->params.size(); ++i) {
            if (fn->params[i].name == name) {
                return i;
            }
        }
        return std::nullopt;
    };

    ProofContext ctx;
    ctx.fn = fn;
    ctx.valueName = valueName;
    ctx.extractionMode = extractionMode;
    ctx.depth = depth;
    ctx.visitingStore = &visitingStore;
    ctx.visitingExtraction = &visitingExtraction;

    const auto noteTarget =
        [&](size_t targetIndex,
            std::vector<std::string> path) {
            if (targetIndex >= fn->params.size()) {
                return false;
            }
            const auto targetType = paramType(targetIndex);
            if (!targetType.has_value() ||
                targetType->viewKind != "ref mut") {
                return false;
            }
            if (ctx.target.has_value()) {
                return ctx.target->first == targetIndex &&
                    ctx.target->second == path;
            }
            ctx.target = std::pair{targetIndex,
                                   std::move(path)};
            ctx.targetName = fn->params[targetIndex].name;
            return true;
        };

    // Register a local closure binding as side when
    // its literal captures only body locals or
    // parameter places (never the value or a pending
    // bound result; a capture of the proven target
    // is decided by the target scan over the side
    // expressions) and its body is a side expression
    // or side statements: calling it beside the
    // store then reaches neither the value nor the
    // target, and a captured parameter that aliases
    // the target at the call site conflicts at that
    // call's own borrow exactly as the direct
    // method-on-parameter form does (integrasi61
    // residual, parameter captures integrasi62). A
    // closure parameter itself is never registered:
    // the caller's closure could capture the
    // container. Any other definition of the name
    // unregisters it.
    const auto noteSideClosure =
        [&](const std::string& name, const Expr* value,
            const std::vector<ProofState>& states) {
            ctx.sideClosures.erase(name);
            ctx.sideClosureCaptures.erase(name);
            const auto* closure =
                dynamic_cast<const ClosureExpr*>(value);
            if (!closure || name == valueName ||
                paramIndexOf(name).has_value()) {
                return;
            }
            for (const ClosureCapture& capture :
                 closure->captures) {
                if (capture.name == valueName) {
                    return;
                }
                for (const ProofState& state : states) {
                    if (!state.boundResult.empty() &&
                        capture.name ==
                            state.boundResult) {
                        return;
                    }
                }
            }
            const std::string boundName =
                states.empty()
                    ? std::string{}
                    : states.front().boundResult;
            bool side = false;
            if (closure->bodyExpr) {
                side = harmlessHelperSideExpr(
                    closure->bodyExpr.get(), valueName,
                    boundName, &ctx.sideClosures);
            } else if (closure->bodyBlock) {
                side = true;
                for (const auto& stmt :
                     closure->bodyBlock->statements) {
                    const Expr* stmtExpr = nullptr;
                    if (const auto* exprStmt =
                            dynamic_cast<
                                const ExprStmt*>(
                                stmt.get())) {
                        stmtExpr = exprStmt->expr.get();
                    } else if (const auto* bind =
                                   dynamic_cast<
                                       const BindingStmt*>(
                                       stmt.get())) {
                        if (bind->tuplePattern ||
                            paramIndexOf(bind->name)
                                .has_value() ||
                            bind->name == valueName) {
                            side = false;
                            break;
                        }
                        stmtExpr = bind->value.get();
                    } else if (const auto* ret =
                                   dynamic_cast<
                                       const ReturnStmt*>(
                                       stmt.get())) {
                        stmtExpr = ret->value.get();
                    } else if (const auto* assign =
                                   dynamic_cast<
                                       const AssignStmt*>(
                                       stmt.get())) {
                        const auto place =
                            placeRootAndPath(
                                assign->target.get());
                        if (!place.has_value() ||
                            place->first == valueName ||
                            paramIndexOf(place->first)
                                .has_value()) {
                            side = false;
                            break;
                        }
                        stmtExpr = assign->value.get();
                    } else {
                        side = false;
                        break;
                    }
                    if (stmtExpr &&
                        !harmlessHelperSideExpr(
                            stmtExpr, valueName,
                            boundName,
                            &ctx.sideClosures)) {
                        side = false;
                        break;
                    }
                }
            }
            if (side) {
                ctx.sideClosures.insert(name);
                std::set<std::string> captures;
                for (const ClosureCapture& capture :
                     closure->captures) {
                    captures.insert(capture.name);
                }
                ctx.sideClosureCaptures[name] =
                    std::move(captures);
                ctx.sideExprs.push_back(value);
            }
        };


    // Local exact-count helpers live in
    // ownership_borrow_helper_counts.cpp; these
    // wrappers bind the checker callbacks.
    using CountMap =
        ownership_detail::HelperCountMap;
    const auto eraseCountsAtUnder =
        [](ProofState& state,
           const std::vector<std::string>& key) {
            ownership_detail::
                helperEraseCountsAtUnder(
                    state.localCounts, key);
        };
    const auto localCountsOf =
        [this](const Expr* expr,
               const ProofState& state) {
            return ownership_detail::
                helperLocalCountsOf(
                    expr, state.localCounts,
                    [this](const Expr* inner) {
                        return typeOfExpr(inner);
                    });
        };
    const auto applyCountEffect =
        [](ProofState& state,
           const std::vector<std::string>& key,
           const std::string& effect) {
            ownership_detail::
                helperApplyCountEffect(
                    state.localCounts, key, effect);
        };
    const auto eraseSideEffects =
        [this, &ctx](const Expr* expr,
                     ProofState& state) {
            ownership_detail::
                helperEraseSideEffects(
                    expr, state.localCounts,
                    ctx.sideClosureCaptures,
                    [this](const Expr* callee) {
                        return resolveCallSignature(
                            callee);
                    },
                    [this](const Expr* callee) {
                        return resolveMethodSignature(
                            callee);
                    });
        };
    const auto evalLiteralInt =
        [&ctx](const Expr* expr) {
            return ownership_detail::
                helperEvalLiteralInt(
                    expr, ctx.literalBindings);
        };
    const auto evalLiteralCondition =
        [&ctx](const Expr* expr) {
            return ownership_detail::
                helperEvalLiteralCondition(
                    expr, ctx.literalBindings);
        };
    std::vector<ProofState> returns;

    std::function<std::optional<std::vector<ProofState>>(
        const BlockStmt*, std::vector<ProofState>, int,
        std::optional<ExprContext>, const std::string&)>
        proveBlock;
    std::function<std::optional<std::vector<ProofState>>(
        const BlockStmt*, std::vector<ProofState>, int,
        std::optional<ExprContext>, const std::string&)>
        proveBlockInner;
    std::function<std::optional<std::vector<ProofState>>(
        const Expr*, ProofState, ExprContext,
        const std::string&, int)>
        classifyExpr;
    classifyExpr =
            [&](const Expr* expr, ProofState state,
                ExprContext context,
                const std::string& bindName,
                int blockDepth)
        -> std::optional<std::vector<ProofState>> {
        if (!expr || ctx.failed) {
            return std::nullopt;
        }
        // Apply the receiving context to a bound
        // result this expression produced.
        const auto applyBound =
            [&](ProofState next, bool incoming, bool old,
                bool otherOld = false)
            -> std::optional<ProofState> {
            if (!next.boundResult.empty()) {
                return std::nullopt;
            }
            if (context == ExprContext::Discard) {
                return std::nullopt;
            }
            if (context == ExprContext::Assign &&
                bindName.rfind("\x1fparamplace", 0) ==
                    0) {
                if (otherOld || next.boundOtherOld) {
                    // The old element of another
                    // element's bound store kept in a
                    // parameter place beside the
                    // value's own handed-back result
                    // needs a second keeping place
                    // the summary does not carry:
                    // stay conservative rather than
                    // clone the guard to the wrong
                    // place (integrasi62 audit).
                    return std::nullopt;
                }
                // Kept in a parameter place the
                // caller owns (`holder =
                // kept.try_push(bag)`): that place
                // holds the handed-back element, so
                // the caller result context does not
                // decide it.
                const size_t paramIndex =
                    static_cast<size_t>(std::stoul(
                        bindName.substr(11)));
                if (ctx.paramPlaceParam.has_value() &&
                    *ctx.paramPlaceParam != paramIndex) {
                    return std::nullopt;
                }
                ctx.paramPlaceParam = paramIndex;
                next.boundIncoming = false;
                next.boundOld = false;
                return next;
            }
            if (context == ExprContext::Return) {
                ctx.handBackIncoming =
                    ctx.handBackIncoming || incoming ||
                    next.boundIncoming;
                ctx.handBackOld = ctx.handBackOld ||
                    old || otherOld || next.boundOld ||
                    next.boundOtherOld;
                next.boundIncoming = false;
                next.boundOld = false;
                next.boundOtherOld = false;
                return next;
            }
            next.boundIncoming =
                next.boundIncoming || incoming;
            next.boundOld = next.boundOld || old;
            next.boundOtherOld =
                next.boundOtherOld || otherOld;
            if (context == ExprContext::Tail) {
                next.boundResult = "\x1ftail";
                next.boundDepth = blockDepth;
                return next;
            }
            next.boundResult = bindName;
            next.boundDepth =
                context == ExprContext::Assign
                    ? 0
                    : blockDepth;
            return next;
        };
        // The value store transition: exactly once
        // on this path.
        const auto storeTransition =
            [&](ProofState next) -> std::optional<ProofState> {
            if (next.stored) {
                return std::nullopt;
            }
            next.stored = true;
            return next;
        };

        if (const auto* call =
                dynamic_cast<const CallExpr*>(expr)) {
            const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            const auto method =
                resolveMethodSignature(
                    call->callee.get());
            const bool builtinMethod =
                method.has_value() && method->isBuiltin;
            // Growth / bound-result / extraction
            // builtin on a place.
            if (member && builtinMethod &&
                (method->name == "push" ||
                 method->name == "alloc" ||
                 method->name == "try_push" ||
                 method->name == "insert" ||
                 method->name == "replace" ||
                 method->name == "pop" ||
                 method->name == "remove")) {
                const bool growth =
                    method->name == "push" ||
                    method->name == "alloc";
                const bool bound =
                    method->name == "try_push" ||
                    method->name == "insert" ||
                    method->name == "replace";
                const bool extraction =
                    method->name == "pop" ||
                    method->name == "remove";
                if (extraction &&
                    !((method->name == "pop" &&
                       (method->receiverType.name ==
                            "Vec" ||
                        method->receiverType.name ==
                            "Queue")) ||
                      (method->name == "remove" &&
                       method->receiverType.name ==
                           "Map"))) {
                    return std::nullopt;
                }
                const size_t valueArg =
                    method->name == "insert" ||
                            method->name == "replace"
                        ? 1
                        : 0;
                const bool storesValue =
                    !extractionMode && !extraction &&
                    valueArg < call->args.size() &&
                    aggregateMovesValueOnce(
                        call->args[valueArg].get(),
                        valueName);
                const auto place = placeRootAndPath(
                    member->object.get());
                if (!place.has_value() ||
                    place->first == valueName ||
                    (!state.boundResult.empty() &&
                     place->first == state.boundResult)) {
                    return std::nullopt;
                }
                // Other arguments are side expressions
                // (an insert key, a replace index, a
                // remove key borrow of a plain key).
                for (size_t i = 0; i < call->args.size();
                     ++i) {
                    if (!extraction && i == valueArg &&
                        storesValue) {
                        continue;
                    }
                    const Expr* arg = call->args[i].get();
                    if (const auto* borrow =
                            dynamic_cast<const BorrowExpr*>(
                                arg)) {
                        // `table.remove(ref key)`: a
                        // shared borrow of a side place.
                        if (borrow->isMutable ||
                            !harmlessHelperSideExpr(
                                     borrow->target.get(),
                                     valueName,
                                     state.boundResult,
                                     &ctx.sideClosures)) {
                            return std::nullopt;
                        }
                        ctx.sideExprs.push_back(
                            borrow->target.get());
                        continue;
                    }
                    if (!harmlessHelperSideExpr(
                            arg, valueName,
                            state.boundResult,
                            &ctx.sideClosures)) {
                        return std::nullopt;
                    }
                    ctx.sideExprs.push_back(arg);
                }
                if (extraction) {
                    if (!extractionMode) {
                        // Extracting beside the store
                        // could drop the stored
                        // element: never a side form.
                        return std::nullopt;
                    }
                    const auto targetIndex =
                        paramIndexOf(place->first);
                    if (!targetIndex.has_value() ||
                        !noteTarget(*targetIndex,
                                    place->second)) {
                        return std::nullopt;
                    }
                    auto next = storeTransition(state);
                    if (!next.has_value()) {
                        return std::nullopt;
                    }
                    {
                        std::vector<std::string> key{
                            place->first};
                        key.insert(
                            key.end(),
                            place->second.begin(),
                            place->second.end());
                        applyCountEffect(*next, key,
                                         "shrink");
                    }
                    auto applied =
                        applyBound(*next, false, false);
                    if (!applied.has_value()) {
                        return std::nullopt;
                    }
                    return std::vector{*applied};
                }
                if (storesValue) {
                    const auto targetIndex =
                        paramIndexOf(place->first);
                    if (!targetIndex.has_value() ||
                        !noteTarget(*targetIndex,
                                    place->second)) {
                        return std::nullopt;
                    }
                    auto next = storeTransition(state);
                    if (!next.has_value()) {
                        return std::nullopt;
                    }
                    {
                        std::vector<std::string> key{
                            place->first};
                        key.insert(
                            key.end(),
                            place->second.begin(),
                            place->second.end());
                        applyCountEffect(
                            *next, key,
                            growth ? "grow"
                            : method->name ==
                                    "try_push"
                                ? "unknown"
                                : "insert");
                    }
                    if (growth) {
                        // `kept.push(bag)` /
                        // `id = kept.alloc(bag)` /
                        // `return kept.alloc(bag)`.
                        return std::vector{*next};
                    }
                    auto applied = applyBound(
                        *next,
                        method->name == "try_push",
                        method->name != "try_push");
                    if (!applied.has_value()) {
                        return std::nullopt;
                    }
                    return std::vector{*applied};
                }
                // Another element stored beside the
                // value (`kept.push(other)`,
                // `val r = kept.try_push(other)`):
                // growth drops nothing; a bound
                // result must be kept exactly as the
                // value's own would, or the old /
                // handed-back element could be the
                // guarded one. The receiver place is
                // scanned as a side expression, so a
                // store into the proven target is
                // admitted only through this arm's
                // bound-keeping rule, never as a
                // plain side mention.
                if (exprMentionsName(member->object.get(),
                                     valueName)) {
                    return std::nullopt;
                }
                // Another element stored into a
                // parameter place beside the value
                // store changes that place's exact
                // count beyond the value store's own
                // effect, and a bound insert/replace
                // of it hands back an old element
                // that may be the guarded one already
                // stored there or the value just
                // stored and replaced back out: the
                // summary must say both, or the
                // caller assigned over that old
                // element, or dropped the container
                // after a pop the count claimed
                // emptied it, while the carrier read
                // after (integrasi62 audit). A store
                // into a body-local container reaches
                // neither and stays exact; its local
                // count is still tracked for scans
                // over it (integrasi62 residual).
                const bool receiverParam =
                    paramIndexOf(place->first)
                        .has_value();
                if (receiverParam) {
                    ctx.countUnproven = true;
                }
                {
                    ProofState counted = state;
                    if (const auto receiverPlace =
                            placeRootAndPath(
                                member->object.get())) {
                        std::vector<std::string> key{
                            receiverPlace->first};
                        key.insert(
                            key.end(),
                            receiverPlace->second
                                .begin(),
                            receiverPlace->second
                                .end());
                        applyCountEffect(
                            counted, key,
                            growth ? "grow"
                            : method->name ==
                                    "try_push"
                                ? "unknown"
                                : "insert");
                    }
                    if (growth) {
                        return std::vector{counted};
                    }
                    auto applied = applyBound(
                        counted, false, false,
                        receiverParam &&
                            (method->name == "insert" ||
                             method->name == "replace"));
                    if (!applied.has_value()) {
                        return std::nullopt;
                    }
                    return std::vector{*applied};
                }
            }
            // Forwarding through a proven helper, or
            // a plain-`fn` side call.
            const auto innerMethod =
                resolveMethodSignature(
                    call->callee.get());
            const FunctionSignature* innerSig =
                innerMethod.has_value()
                    ? &innerMethod->function
                    : resolveCallSignature(
                          call->callee.get());
            if (innerSig && !innerSig->identity.empty() &&
                !(innerMethod.has_value() &&
                  innerMethod->isBuiltin)) {
                const auto innerDeclIt =
                    fnDeclsByIdentity.find(
                        innerSig->identity);
                FnDecl* innerDecl =
                    innerDeclIt == fnDeclsByIdentity.end()
                        ? nullptr
                        : innerDeclIt->second;
                if (innerDecl) {
                    std::vector<const Expr*> inputs;
                    if (innerMethod.has_value()) {
                        if (const auto* innerMember =
                                dynamic_cast<
                                    const MemberExpr*>(
                                    call->callee.get())) {
                            inputs.push_back(
                                innerMember->object.get());
                        }
                    }
                    for (const auto& input : call->args) {
                        inputs.push_back(input.get());
                    }
                    // Extraction forwarding.
                    if (extractionMode) {
                        if (auto inner = proveHelperExtractionInner(
                                    innerDecl, depth + 1,
                                    visitingExtraction);
                            inner.has_value() &&
                            inner->targetParam <
                                inputs.size()) {
                            const auto place =
                                placeRootAndPath(
                                    inputs[inner
                                               ->targetParam]);
                            if (place.has_value()) {
                                const auto targetIndex =
                                    paramIndexOf(
                                        place->first);
                                std::vector<std::string>
                                    path = place->second;
                                path.insert(
                                    path.end(),
                                    inner->path.begin(),
                                    inner->path.end());
                                if (targetIndex
                                        .has_value() &&
                                    noteTarget(*targetIndex,
                                               path)) {
                                    auto next =
                                        storeTransition(
                                            state);
                                    if (!next.has_value()) {
                                        return std::nullopt;
                                    }
                                    {
                                        std::vector<
                                            std::string>
                                            key{place->first};
                                        key.insert(
                                            key.end(),
                                            path.begin(),
                                            path.end());
                                        applyCountEffect(
                                            *next, key,
                                            "shrink");
                                    }
                                    ctx.countUnproven =
                                        ctx.countUnproven ||
                                        inner->countUnproven;
                                    if (inner
                                            ->paramPlaceParam
                                            .has_value()) {
                                        if (*inner
                                                 ->paramPlaceParam >=
                                            inputs.size()) {
                                            return std::nullopt;
                                        }
                                        const auto holder =
                                            placeRootAndPath(
                                                inputs[*inner
                                                           ->paramPlaceParam]);
                                        const auto holderIndex =
                                            holder.has_value()
                                                ? paramIndexOf(
                                                      holder
                                                          ->first)
                                                : std::nullopt;
                                        if (!holderIndex
                                                 .has_value() ||
                                            (ctx.paramPlaceParam
                                                 .has_value() &&
                                             *ctx.paramPlaceParam !=
                                                 *holderIndex)) {
                                            return std::nullopt;
                                        }
                                        ctx.paramPlaceParam =
                                            holderIndex;
                                        return std::vector{
                                            *next};
                                    }
                                    auto applied =
                                        applyBound(
                                            *next, false,
                                            false);
                                    if (!applied
                                             .has_value()) {
                                        return std::nullopt;
                                    }
                                    return std::vector{
                                        *applied};
                                }
                            }
                        }
                    }
                    // Value forwarding.
                    if (!extractionMode) {
                        for (size_t i = 0;
                             i < inputs.size(); ++i) {
                            if (!aggregateMovesValueOnce(
                                    inputs[i], valueName)) {
                                continue;
                            }
                            auto inner = proveHelperStoreInner(
                                    innerDecl, i, depth + 1,
                                    visitingStore);
                            if (!inner.has_value() ||
                                inner->targetParam >=
                                    inputs.size()) {
                                continue;
                            }
                            const auto place =
                                placeRootAndPath(
                                    inputs[inner
                                               ->targetParam]);
                            if (!place.has_value()) {
                                continue;
                            }
                            const auto targetIndex =
                                paramIndexOf(place->first);
                            if (!targetIndex.has_value()) {
                                continue;
                            }
                            std::vector<std::string> path =
                                place->second;
                            path.insert(
                                path.end(),
                                inner->path.begin(),
                                inner->path.end());
                            if (!noteTarget(*targetIndex,
                                            path)) {
                                return std::nullopt;
                            }
                            // Every other input is a
                            // side expression; the
                            // target input is the
                            // proven place itself.
                            for (size_t j = 0;
                                 j < inputs.size(); ++j) {
                                if (j == i ||
                                    j == inner
                                             ->targetParam) {
                                    continue;
                                }
                                if (!harmlessHelperSideExpr(
                                             inputs[j],
                                             valueName,
                                             state
                                                 .boundResult, &ctx.sideClosures)) {
                                    return std::nullopt;
                                }
                                ctx.sideExprs.push_back(
                                    inputs[j]);
                            }
                            auto next =
                                storeTransition(state);
                            if (!next.has_value()) {
                                return std::nullopt;
                            }
                            {
                                std::vector<std::string>
                                    key{place->first};
                                key.insert(key.end(),
                                           path.begin(),
                                           path.end());
                                applyCountEffect(
                                    *next, key,
                                    inner
                                            ->handBackIncoming
                                        ? "unknown"
                                    : inner->handBackOld ||
                                              inner
                                                  ->paramPlaceParam
                                                  .has_value()
                                        ? "insert"
                                        : "grow");
                            }
                            ctx.countUnproven =
                                ctx.countUnproven ||
                                inner->countUnproven;
                            if (inner->paramPlaceParam
                                    .has_value()) {
                                if (*inner
                                         ->paramPlaceParam >=
                                    inputs.size()) {
                                    return std::nullopt;
                                }
                                const auto holder =
                                    placeRootAndPath(
                                        inputs[*inner
                                                   ->paramPlaceParam]);
                                const auto holderIndex =
                                    holder.has_value()
                                        ? paramIndexOf(
                                              holder->first)
                                        : std::nullopt;
                                if (!holderIndex
                                         .has_value() ||
                                    (ctx.paramPlaceParam
                                         .has_value() &&
                                     *ctx.paramPlaceParam !=
                                         *holderIndex)) {
                                    return std::nullopt;
                                }
                                ctx.paramPlaceParam =
                                    holderIndex;
                                if (!inner
                                         ->handBackIncoming &&
                                    !inner->handBackOld) {
                                    return std::vector{
                                        *next};
                                }
                            } else if (!inner
                                            ->handBackIncoming &&
                                       !inner
                                            ->handBackOld) {
                                return std::vector{*next};
                            }
                            auto applied = applyBound(
                                *next,
                                inner->handBackIncoming,
                                inner->handBackOld);
                            if (!applied.has_value()) {
                                return std::nullopt;
                            }
                            return std::vector{*applied};
                        }
                    }
                    // Another value stored or extracted
                    // through a helper beside the
                    // store, result kept: the same
                    // bound-keeping rule as the direct
                    // other-element store. A plain
                    // growth forward drops nothing.
                    for (size_t i = 0; i < inputs.size();
                         ++i) {
                        auto inner = proveHelperStoreInner(
                                innerDecl, i, depth + 1,
                                visitingStore);
                        if (!inner.has_value() ||
                            inner->targetParam >=
                                inputs.size()) {
                            continue;
                        }
                        // The stored argument and the
                        // target place mention neither
                        // the value nor the pending
                        // bound result.
                        if (exprMentionsName(inputs[i],
                                             valueName) ||
                            (!state.boundResult.empty() &&
                             exprMentionsName(
                                 inputs[i],
                                 state.boundResult)) ||
                            exprMentionsName(
                                inputs[inner->targetParam],
                                valueName)) {
                            continue;
                        }
                        for (size_t j = 0;
                             j < inputs.size(); ++j) {
                            if (j == i ||
                                j == inner->targetParam) {
                                continue;
                            }
                            if (!harmlessHelperSideExpr(
                                         inputs[j],
                                         valueName,
                                         state
                                             .boundResult, &ctx.sideClosures)) {
                                return std::nullopt;
                            }
                            ctx.sideExprs.push_back(
                                inputs[j]);
                        }
                        ProofState counted = state;
                        if (const auto place =
                                placeRootAndPath(
                                    inputs[inner
                                               ->targetParam])) {
                            std::vector<std::string>
                                key{place->first};
                            key.insert(
                                key.end(),
                                place->second.begin(),
                                place->second.end());
                            key.insert(
                                key.end(),
                                inner->path.begin(),
                                inner->path.end());
                            applyCountEffect(
                                counted, key,
                                inner->handBackIncoming
                                    ? "unknown"
                                : inner->handBackOld ||
                                          inner
                                              ->paramPlaceParam
                                              .has_value()
                                    ? "insert"
                                    : "grow");
                        }
                        // The other element's store
                        // into a parameter place is an
                        // other store beside this
                        // proof's value store: same
                        // count and old-element
                        // summary as the direct form.
                        if (const auto innerPlace =
                                placeRootAndPath(
                                    inputs[inner
                                               ->targetParam]);
                            innerPlace.has_value() &&
                            paramIndexOf(innerPlace->first)
                                .has_value()) {
                            ctx.countUnproven = true;
                        }
                        ctx.countUnproven =
                            ctx.countUnproven ||
                            inner->countUnproven;
                        if (inner->paramPlaceParam
                                .has_value()) {
                            if (*inner
                                     ->paramPlaceParam >=
                                inputs.size()) {
                                return std::nullopt;
                            }
                            const auto holder =
                                placeRootAndPath(
                                    inputs[*inner
                                               ->paramPlaceParam]);
                            const auto holderIndex =
                                holder.has_value()
                                    ? paramIndexOf(
                                          holder->first)
                                    : std::nullopt;
                            if (!holderIndex
                                     .has_value() ||
                                (ctx.paramPlaceParam
                                     .has_value() &&
                                 *ctx.paramPlaceParam !=
                                     *holderIndex)) {
                                return std::nullopt;
                            }
                            ctx.paramPlaceParam =
                                holderIndex;
                            if (!inner
                                     ->handBackIncoming &&
                                !inner->handBackOld) {
                                return std::vector{counted};
                            }
                        } else if (!inner
                                        ->handBackIncoming &&
                                   !inner->handBackOld) {
                            return std::vector{counted};
                        }
                        auto applied = applyBound(
                            counted,
                            inner->handBackIncoming,
                            false, inner->handBackOld);
                        if (!applied.has_value()) {
                            return std::nullopt;
                        }
                        return std::vector{*applied};
                    }
                }
            }
        }
        // Aggregate / wrapper carrying a bound store,
        // the pending bound result, or side parts.
        const auto classifyParts =
            [&](const std::vector<const Expr*>& parts)
            -> std::optional<std::vector<ProofState>> {
            std::vector<ProofState> states{state};
            for (const Expr* part : parts) {
                std::vector<ProofState> next;
                for (const ProofState& current : states) {
                    auto classified = classifyExpr(
                        part, current, ExprContext::Tail,
                        "", blockDepth);
                    if (!classified.has_value()) {
                        return std::nullopt;
                    }
                    next.insert(next.end(),
                                classified->begin(),
                                classified->end());
                }
                states = std::move(next);
            }
            std::vector<ProofState> out;
            for (ProofState current : states) {
                if (current.boundResult == "\x1ftail") {
                    current.boundResult.clear();
                    auto applied =
                        applyBound(current, false, false);
                    if (!applied.has_value()) {
                        return std::nullopt;
                    }
                    out.push_back(*applied);
                } else {
                    out.push_back(current);
                }
            }
            return out;
        };
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(expr)) {
            std::vector<const Expr*> parts;
            for (const auto& element : tuple->elements) {
                parts.push_back(element.get());
            }
            return classifyParts(parts);
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(expr)) {
            std::vector<const Expr*> parts;
            for (const auto& element : array->elements) {
                parts.push_back(element.get());
            }
            return classifyParts(parts);
        }
        if (const auto* shape =
                dynamic_cast<const ShapeInitExpr*>(expr)) {
            std::vector<const Expr*> parts;
            for (const auto& field : shape->fields) {
                parts.push_back(field.value.get());
            }
            return classifyParts(parts);
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(expr)) {
            const auto* calleeIdent =
                dynamic_cast<const IdentExpr*>(
                    call->callee.get());
            const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            const auto* memberObject =
                member ? dynamic_cast<const IdentExpr*>(
                             member->object.get())
                       : nullptr;
            const bool wrapper =
                (calleeIdent &&
                 !calleeIdent->name.empty() &&
                 calleeIdent->name.front() >= 'A' &&
                 calleeIdent->name.front() <= 'Z') ||
                (member && member->member == "new" &&
                 memberObject &&
                 memberObject->name == "Anchor");
            if (wrapper) {
                std::vector<const Expr*> parts;
                for (const auto& arg : call->args) {
                    parts.push_back(arg.get());
                }
                return classifyParts(parts);
            }
        }
        // Pending bound result carried intact.
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(expr)) {
            if (!state.boundResult.empty() &&
                ident->name == state.boundResult) {
                if (context == ExprContext::Discard) {
                    return std::nullopt;
                }
                ProofState next = state;
                next.boundResult.clear();
                auto applied =
                    applyBound(next, false, false);
                if (!applied.has_value()) {
                    return std::nullopt;
                }
                return std::vector{*applied};
            }
        }
        // Branch expression: every branch proves the
        // same store/extract and tail value.
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(expr)) {
            if (!harmlessHelperSideExpr(
                    ifExpr->condition.get(), valueName,
                    state.boundResult,
                                     &ctx.sideClosures)) {
                return std::nullopt;
            }
            ctx.sideExprs.push_back(
                ifExpr->condition.get());
            ProofState conditioned = state;
            eraseSideEffects(ifExpr->condition.get(),
                             conditioned);
            const auto knownCondition =
                evalLiteralCondition(
                    ifExpr->condition.get());
            auto thenStates =
                knownCondition.has_value() &&
                        !*knownCondition
                    ? std::optional<
                          std::vector<ProofState>>(
                          std::vector<ProofState>{})
                    : proveBlock(
                          ifExpr->thenBlock.get(),
                          std::vector{conditioned},
                          blockDepth + 1,
                          ExprContext::Tail, "");
            // No else block: the false path falls
            // through unchanged (a `skip`/`stop` in
            // the then block leaves through its
            // collector, integrasi62 residual).
            auto elseStates =
                knownCondition.has_value() &&
                        *knownCondition
                    ? std::optional<
                          std::vector<ProofState>>(
                          std::vector<ProofState>{})
                    : ifExpr->elseBlock
                          ? proveBlock(
                                ifExpr->elseBlock
                                    .get(),
                                std::vector{
                                    conditioned},
                                blockDepth + 1,
                                ExprContext::Tail,
                                "")
                          : std::optional<
                                std::vector<
                                    ProofState>>(
                                std::vector{
                                    conditioned});
            if (!thenStates.has_value() ||
                !elseStates.has_value()) {
                return std::nullopt;
            }
            std::vector<ProofState> out;
            for (auto* branchStates :
                 {&*thenStates, &*elseStates}) {
                for (ProofState current : *branchStates) {
                    if (current.boundResult ==
                        "\x1ftail") {
                        current.boundResult.clear();
                        auto applied = applyBound(
                            current, false, false);
                        if (!applied.has_value()) {
                            return std::nullopt;
                        }
                        out.push_back(*applied);
                    } else {
                        out.push_back(current);
                    }
                }
            }
            return out;
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(expr)) {
            if (pick->branches.empty() ||
                !harmlessHelperSideExpr(
                    pick->value.get(), valueName,
                    state.boundResult,
                                     &ctx.sideClosures)) {
                return std::nullopt;
            }
            ctx.sideExprs.push_back(pick->value.get());
            std::vector<ProofState> out;
            for (const PickBranch& branch :
                 pick->branches) {
                for (const std::string& binding :
                     branch.bindings) {
                    if (paramIndexOf(binding)
                            .has_value() ||
                        binding == valueName ||
                        (!state.boundResult.empty() &&
                         binding == state.boundResult)) {
                        return std::nullopt;
                    }
                }
                auto branchStates = proveBlock(
                    branch.body.get(),
                    std::vector{state}, blockDepth + 1,
                    ExprContext::Tail, "");
                if (!branchStates.has_value()) {
                    return std::nullopt;
                }
                for (ProofState current :
                     *branchStates) {
                    if (current.boundResult ==
                        "\x1ftail") {
                        current.boundResult.clear();
                        auto applied = applyBound(
                            current, false, false);
                        if (!applied.has_value()) {
                            return std::nullopt;
                        }
                        out.push_back(*applied);
                    } else {
                        out.push_back(current);
                    }
                }
            }
            return out;
        }
        // Side expression beside the store.
        if (harmlessHelperSideExpr(
                expr, valueName, state.boundResult,
                                     &ctx.sideClosures)) {
            ctx.sideExprs.push_back(expr);
            ProofState next = state;
            eraseSideEffects(expr, next);
            return std::vector{next};
        }
        return std::nullopt;
    };

    const auto dedupStates =
        [](std::vector<ProofState> states) {
            std::vector<ProofState> out;
            for (const ProofState& state : states) {
                bool present = false;
                for (const ProofState& kept : out) {
                    present = present ||
                        (kept.stored == state.stored &&
                         kept.boundResult ==
                             state.boundResult &&
                         kept.boundDepth ==
                             state.boundDepth &&
                         kept.boundIncoming ==
                             state.boundIncoming &&
                         kept.boundOld == state.boundOld &&
                         kept.localCounts ==
                             state.localCounts &&
                         kept.boundOtherOld ==
                             state.boundOtherOld);
                }
                if (!present) {
                    out.push_back(state);
                }
            }
            return out;
        };

    proveBlockInner =
        [&](const BlockStmt* block,
            std::vector<ProofState> states, int blockDepth,
            std::optional<ExprContext> tailContext,
            const std::string& tailBindName)
        -> std::optional<std::vector<ProofState>> {
        if (!block) {
            return std::nullopt;
        }
        // Names bound in this block: their local
        // counts die with the block (an outer place
        // of the same name keeps no proof here,
        // conservatively).
        std::set<std::string> boundRoots;
        for (size_t index = 0;
             index < block->statements.size(); ++index) {
            const Stmt* stmt =
                block->statements[index].get();
            const bool last =
                index + 1 == block->statements.size();
            std::vector<ProofState> next;
            const auto collect =
                [&](std::optional<std::vector<ProofState>>
                        classified) {
                    if (!classified.has_value()) {
                        return false;
                    }
                    next.insert(next.end(),
                                classified->begin(),
                                classified->end());
                    return true;
                };
            if (const auto* exprStmt =
                    dynamic_cast<const ExprStmt*>(stmt)) {
                const ExprContext context =
                    last && tailContext.has_value()
                        ? *tailContext
                        : ExprContext::Discard;
                for (const ProofState& state : states) {
                    if (!collect(classifyExpr(
                            exprStmt->expr.get(), state,
                            context, tailBindName,
                            blockDepth))) {
                        return std::nullopt;
                    }
                }
            } else if (const auto* bind =
                           dynamic_cast<const BindingStmt*>(
                               stmt)) {
                // A binding shadowing a parameter (or
                // the pending bound result) makes
                // every later mention ambiguous.
                if (bind->tuplePattern ||
                    paramIndexOf(bind->name).has_value()) {
                    return std::nullopt;
                }
                boundRoots.insert(bind->name);
                ctx.literalBindings.erase(bind->name);
                for (const ProofState& state : states) {
                    if (!state.boundResult.empty() &&
                        bind->name == state.boundResult) {
                        return std::nullopt;
                    }
                    if (!bind->value) {
                        ProofState uninit = state;
                        eraseCountsAtUnder(
                            uninit, {bind->name});
                        next.push_back(
                            std::move(uninit));
                        continue;
                    }
                    auto classified = classifyExpr(
                        bind->value.get(), state,
                        ExprContext::Bind, bind->name,
                        blockDepth);
                    if (!classified.has_value()) {
                        return std::nullopt;
                    }
                    for (ProofState& done :
                         *classified) {
                        const CountMap valueCounts =
                            localCountsOf(
                                bind->value.get(),
                                state);
                        eraseCountsAtUnder(
                            done, {bind->name});
                        for (const auto& [path,
                                          count] :
                             valueCounts) {
                            std::vector<std::string>
                                key{bind->name};
                            key.insert(key.end(),
                                       path.begin(),
                                       path.end());
                            done.localCounts[key] =
                                count;
                        }
                    }
                    if (!collect(std::move(
                            classified))) {
                        return std::nullopt;
                    }
                }
                if (bind->value) {
                    noteSideClosure(bind->name,
                                    bind->value.get(),
                                    states);
                } else {
                    ctx.sideClosures.erase(bind->name);
                    ctx.sideClosureCaptures.erase(
                        bind->name);
                }
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(
                               stmt)) {
                if (assign->op != "=") {
                    return std::nullopt;
                }
                const auto place = placeRootAndPath(
                    assign->target.get());
                if (!place.has_value() ||
                    place->first == valueName) {
                    return std::nullopt;
                }
                ctx.assignTargets.push_back(
                    assign->target.get());
                ctx.literalBindings.erase(place->first);
                for (const ProofState& state : states) {
                    // Assigning over the pending bound
                    // result drops the handed-back
                    // element unless the value carries
                    // it (classifyExpr decides that
                    // through the transfer arm; a
                    // value that does not mention it
                    // drops it here).
                    if (!state.boundResult.empty() &&
                        place->first ==
                            state.boundResult &&
                        !exprMentionsName(
                            assign->value.get(),
                            state.boundResult)) {
                        return std::nullopt;
                    }
                    auto classified = classifyExpr(
                        assign->value.get(), state,
                        ExprContext::Assign,
                        paramIndexOf(place->first)
                                .has_value()
                            ? "\x1fparamplace" +
                                  std::to_string(
                                      *paramIndexOf(
                                          place->first))
                            : place->first,
                        blockDepth);
                    if (!classified.has_value()) {
                        return std::nullopt;
                    }
                    for (ProofState& done :
                         *classified) {
                        std::vector<std::string> key{
                            place->first};
                        key.insert(
                            key.end(),
                            place->second.begin(),
                            place->second.end());
                        const CountMap valueCounts =
                            localCountsOf(
                                assign->value.get(),
                                state);
                        eraseCountsAtUnder(done, key);
                        if (std::find(
                                key.begin(), key.end(),
                                "[]") == key.end()) {
                            for (const auto& [path,
                                              count] :
                                 valueCounts) {
                                std::vector<
                                    std::string>
                                    landed = key;
                                landed.insert(
                                    landed.end(),
                                    path.begin(),
                                    path.end());
                                done.localCounts
                                    [landed] = count;
                            }
                        }
                    }
                    if (!collect(std::move(
                            classified))) {
                        return std::nullopt;
                    }
                }
                if (place->second.empty()) {
                    noteSideClosure(place->first,
                                    assign->value.get(),
                                    states);
                } else {
                    ctx.sideClosures.erase(place->first);
                    ctx.sideClosureCaptures.erase(
                        place->first);
                }
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(
                               stmt)) {
                for (const ProofState& state : states) {
                    std::vector<ProofState> classified;
                    if (ret->value) {
                        auto result = classifyExpr(
                            ret->value.get(), state,
                            ExprContext::Return, "",
                            blockDepth);
                        if (!result.has_value()) {
                            return std::nullopt;
                        }
                        classified = std::move(*result);
                    } else {
                        classified = {state};
                    }
                    for (const ProofState& done :
                         classified) {
                        // A return before the store
                        // drops the value; a return
                        // that leaves the bound result
                        // behind drops the
                        // handed-back element.
                        if (!done.stored ||
                            !done.boundResult.empty()) {
                            return std::nullopt;
                        }
                        returns.push_back(done);
                    }
                }
                // No fallthrough past a return.
                next.clear();
            } else if (const auto* ifStmt =
                           dynamic_cast<const IfStmt*>(
                               stmt)) {
                for (const ProofState& state : states) {
                    if (!harmlessHelperSideExpr(
                            ifStmt->condition.get(),
                            valueName,
                            state.boundResult,
                            &ctx.sideClosures)) {
                        return std::nullopt;
                    }
                }
                ctx.sideExprs.push_back(
                    ifStmt->condition.get());
                std::vector<ProofState> conditioned =
                    states;
                for (ProofState& state : conditioned) {
                    eraseSideEffects(
                        ifStmt->condition.get(), state);
                }
                const auto knownCondition =
                    evalLiteralCondition(
                        ifStmt->condition.get());
                if (!knownCondition.has_value() ||
                    *knownCondition) {
                    auto thenStates = proveBlock(
                        ifStmt->thenBlock.get(),
                        conditioned, blockDepth + 1,
                        std::nullopt, "");
                    if (!thenStates.has_value()) {
                        return std::nullopt;
                    }
                    next.insert(next.end(),
                                thenStates->begin(),
                                thenStates->end());
                }
                if (!knownCondition.has_value() ||
                    !*knownCondition) {
                    if (ifStmt->elseBlock) {
                        auto elseStates = proveBlock(
                            ifStmt->elseBlock.get(),
                            conditioned,
                            blockDepth + 1,
                            std::nullopt, "");
                        if (!elseStates.has_value()) {
                            return std::nullopt;
                        }
                        next.insert(
                            next.end(),
                            elseStates->begin(),
                            elseStates->end());
                    } else {
                        next.insert(
                            next.end(),
                            conditioned.begin(),
                            conditioned.end());
                    }
                }
            } else if (const auto* pick =
                           dynamic_cast<const PickStmt*>(
                               stmt)) {
                if (pick->branches.empty()) {
                    return std::nullopt;
                }
                for (const ProofState& state : states) {
                    if (!harmlessHelperSideExpr(
                            pick->value.get(), valueName,
                            state.boundResult,
                            &ctx.sideClosures)) {
                        return std::nullopt;
                    }
                }
                ctx.sideExprs.push_back(
                    pick->value.get());
                std::vector<ProofState> conditioned =
                    states;
                for (ProofState& state : conditioned) {
                    eraseSideEffects(pick->value.get(),
                                     state);
                }
                for (const PickBranch& branch :
                     pick->branches) {
                    for (const std::string& binding :
                         branch.bindings) {
                        if (paramIndexOf(binding)
                                .has_value() ||
                            binding == valueName) {
                            return std::nullopt;
                        }
                        for (const ProofState& state :
                             states) {
                            if (!state.boundResult
                                     .empty() &&
                                binding ==
                                    state.boundResult) {
                                return std::nullopt;
                            }
                        }
                    }
                    for (const std::string& binding :
                         branch.bindings) {
                        ctx.sideClosures.erase(binding);
                        ctx.sideClosureCaptures.erase(
                            binding);
                        ctx.literalBindings.erase(
                            binding);
                    }
                    auto branchStates = proveBlock(
                        branch.body.get(), conditioned,
                        blockDepth + 1, std::nullopt,
                        "");
                    if (!branchStates.has_value()) {
                        return std::nullopt;
                    }
                    next.insert(next.end(),
                                branchStates->begin(),
                                branchStates->end());
                }
            } else if (const auto* inner =
                           dynamic_cast<const BlockStmt*>(
                               stmt)) {
                auto innerStates = proveBlock(
                    inner, states, blockDepth + 1,
                    std::nullopt, "");
                if (!innerStates.has_value()) {
                    return std::nullopt;
                }
                next = std::move(*innerStates);
            } else if (dynamic_cast<const StopStmt*>(
                           stmt)) {
                // `stop` leaves the innermost
                // exactly-once loop/scan body with its
                // current states; outside one it proves
                // nothing.
                if (ctx.loopExits.empty()) {
                    return std::nullopt;
                }
                ctx.loopExits.back()->insert(
                    ctx.loopExits.back()->end(),
                    states.begin(), states.end());
                next.clear();
            } else if (dynamic_cast<const SkipStmt*>(
                           stmt)) {
                // `skip` re-enters the innermost
                // loop/scan body with its current
                // states (integrasi62 residual): a
                // skip before the store iterates
                // again and stores on a later pass,
                // a skip after it would store twice
                // and the re-entered body rejects.
                // Outside a loop/scan it proves
                // nothing.
                if (ctx.loopContinues.empty()) {
                    return std::nullopt;
                }
                ctx.loopContinues.back()->insert(
                    ctx.loopContinues.back()->end(),
                    states.begin(), states.end());
                next.clear();
            } else if (const auto* loop =
                           dynamic_cast<const LoopStmt*>(
                               stmt)) {
                // An unconditional loop whose body
                // stores and then stops or returns on
                // every returning path runs the store
                // exactly once (`loop { kept.push(bag)
                // stop }`, integrasi61 residual). A
                // `skip` or a falling-through path
                // before the store re-enters the body
                // (the fixpoint below): it either
                // stores on a later pass or never
                // returns, and a path that would
                // store twice rejects on re-entry
                // (integrasi62 residual). A
                // conditional loop may run zero times
                // and stays conservative.
                const auto* condition =
                    loop->condition
                        ? dynamic_cast<const BoolExpr*>(
                              loop->condition.get())
                        : nullptr;
                if ((loop->condition &&
                     (!condition || !condition->value)) ||
                    !loop->body) {
                    return std::nullopt;
                }
                std::vector<ProofState> exits;
                std::vector<ProofState> entry = states;
                std::vector<ProofState> seen;
                while (!entry.empty()) {
                    seen.insert(seen.end(),
                                entry.begin(),
                                entry.end());
                    std::vector<ProofState> continues;
                    ctx.loopExits.push_back(&exits);
                    ctx.loopContinues.push_back(
                        &continues);
                    auto fallthrough = proveBlock(
                        loop->body.get(), entry,
                        blockDepth + 1, std::nullopt,
                        "");
                    ctx.loopContinues.pop_back();
                    ctx.loopExits.pop_back();
                    if (!fallthrough.has_value()) {
                        return std::nullopt;
                    }
                    continues.insert(
                        continues.end(),
                        fallthrough->begin(),
                        fallthrough->end());
                    entry.clear();
                    for (const ProofState& state :
                         dedupStates(continues)) {
                        // A bound result bound inside
                        // the body drops at the
                        // iteration's end: carrying it
                        // into the next pass would drop
                        // the handed-back element.
                        if (!state.boundResult.empty() &&
                            state.boundResult !=
                                "\x1ftail" &&
                            state.boundDepth >=
                                blockDepth + 1) {
                            return std::nullopt;
                        }
                        bool known = false;
                        for (const ProofState& prior :
                             seen) {
                            known = known ||
                                (prior.stored ==
                                     state.stored &&
                                 prior.boundResult ==
                                     state
                                         .boundResult &&
                                 prior.boundDepth ==
                                     state
                                         .boundDepth &&
                                 prior.boundIncoming ==
                                     state
                                         .boundIncoming &&
                                 prior.boundOld ==
                                     state.boundOld &&
                                 prior.boundOtherOld ==
                                     state.boundOtherOld &&
                                 prior.localCounts ==
                                     state
                                         .localCounts);
                        }
                        if (!known) {
                            entry.push_back(state);
                        }
                    }
                }
                next = dedupStates(std::move(exits));
            } else if (const auto* scan =
                           dynamic_cast<const ScanStmt*>(
                               stmt)) {
                // A scan over a provably nonempty
                // iterable whose body stores and then
                // stops or returns on every returning
                // path runs the store exactly once:
                // a literal, an `Array[T, N]` place or
                // parameter (the type proves the
                // count), or a local place whose exact
                // count the walk proved (integrasi61
                // residual literals, integrasi62
                // residual places/parameters). A
                // known count unrolls the body per
                // element, with the item/index value
                // known where the literal spells it,
                // so a `skip` on an early element
                // stores on a later one; a skip or
                // fallthrough on the last element is
                // an exit and must already have
                // stored. A scan over a place of
                // unknown count (a `Vec` parameter)
                // may run zero times and stays
                // conservative.
                if (!scan->body || !scan->iterable ||
                    paramIndexOf(scan->itemName)
                        .has_value() ||
                    scan->itemName == valueName ||
                    (!scan->indexName.empty() &&
                     (paramIndexOf(scan->indexName)
                          .has_value() ||
                      scan->indexName == valueName))) {
                    return std::nullopt;
                }
                for (const ProofState& state : states) {
                    if (!state.boundResult.empty() &&
                        (scan->itemName ==
                             state.boundResult ||
                         scan->indexName ==
                             state.boundResult)) {
                        return std::nullopt;
                    }
                    if (!harmlessHelperSideExpr(
                            scan->iterable.get(),
                            valueName,
                            state.boundResult,
                            &ctx.sideClosures)) {
                        return std::nullopt;
                    }
                }
                std::optional<size_t> knownCount;
                bool nonempty = false;
                // Literal item values per element,
                // where the iterable spells them.
                std::vector<std::optional<long long>>
                    itemValues;
                if (const auto* array =
                        dynamic_cast<const ArrayExpr*>(
                            scan->iterable.get())) {
                    const size_t count =
                        array->isMap
                            ? array->elements.size() / 2
                            : array->elements.size();
                    nonempty = count >= 1;
                    knownCount = count;
                    if (!array->isMap &&
                        !array->isSet) {
                        for (const auto& element :
                             array->elements) {
                            itemValues.push_back(
                                evalLiteralInt(
                                    element.get()));
                        }
                    }
                } else if (const auto* string =
                               dynamic_cast<
                                   const StringExpr*>(
                                   scan->iterable
                                       .get())) {
                    nonempty = !string->value.empty();
                    if (string->value.size() == 1) {
                        knownCount = 1;
                    }
                } else if (const auto* range =
                               dynamic_cast<
                                   const BinaryExpr*>(
                                   scan->iterable
                                       .get());
                           range &&
                           (range->op == ".." ||
                            range->op == "..=")) {
                    const auto start = evalLiteralInt(
                        range->left.get());
                    const auto end = evalLiteralInt(
                        range->right.get());
                    if (start.has_value() &&
                        end.has_value()) {
                        const long long count =
                            *end - *start +
                            (range->op == "..=" ? 1 : 0);
                        nonempty = count >= 1;
                        if (count >= 0 && count <= 64) {
                            knownCount =
                                static_cast<size_t>(
                                    count);
                            for (long long i = 0;
                                 i < count; ++i) {
                                itemValues.push_back(
                                    *start + i);
                            }
                        }
                    }
                }
                if (!knownCount.has_value()) {
                    // A place/parameter count: the
                    // type (`Array[T, N]`) or the
                    // walk's local exact count, the
                    // same in every entry state.
                    std::optional<size_t> agreed;
                    bool allProven = true;
                    for (const ProofState& state :
                         states) {
                        const CountMap counts =
                            localCountsOf(
                                scan->iterable.get(),
                                state);
                        const auto root =
                            counts.find({});
                        if (root == counts.end()) {
                            allProven = false;
                            break;
                        }
                        if (agreed.has_value() &&
                            *agreed != root->second) {
                            allProven = false;
                            break;
                        }
                        agreed = root->second;
                    }
                    if (allProven &&
                        agreed.has_value()) {
                        knownCount = agreed;
                        nonempty = *agreed >= 1;
                    }
                }
                if (!nonempty) {
                    return std::nullopt;
                }
                ctx.sideExprs.push_back(
                    scan->iterable.get());
                ctx.sideClosures.erase(scan->itemName);
                ctx.sideClosureCaptures.erase(
                    scan->itemName);
                if (!scan->indexName.empty()) {
                    ctx.sideClosures.erase(
                        scan->indexName);
                    ctx.sideClosureCaptures.erase(
                        scan->indexName);
                }
                std::vector<ProofState> entry = states;
                for (ProofState& state : entry) {
                    eraseSideEffects(
                        scan->iterable.get(), state);
                    eraseCountsAtUnder(
                        state, {scan->itemName});
                    if (!scan->indexName.empty()) {
                        eraseCountsAtUnder(
                            state, {scan->indexName});
                    }
                }
                std::vector<ProofState> exits;
                const auto runBody =
                    [&](std::vector<ProofState> bodyEntry,
                        std::optional<size_t>
                            elementIndex)
                    -> std::optional<
                        std::vector<ProofState>> {
                    const auto savedItem =
                        ctx.literalBindings.find(
                            scan->itemName);
                    const std::optional<long long>
                        savedItemValue =
                            savedItem ==
                                    ctx.literalBindings
                                        .end()
                                ? std::nullopt
                                : std::optional<
                                      long long>(
                                      savedItem
                                          ->second);
                    const auto savedIndex =
                        scan->indexName.empty()
                            ? ctx.literalBindings.end()
                            : ctx.literalBindings.find(
                                  scan->indexName);
                    const std::optional<long long>
                        savedIndexValue =
                            savedIndex ==
                                    ctx.literalBindings
                                        .end()
                                ? std::nullopt
                                : std::optional<
                                      long long>(
                                      savedIndex
                                          ->second);
                    ctx.literalBindings.erase(
                        scan->itemName);
                    if (!scan->indexName.empty()) {
                        ctx.literalBindings.erase(
                            scan->indexName);
                    }
                    if (elementIndex.has_value()) {
                        if (*elementIndex <
                                itemValues.size() &&
                            itemValues[*elementIndex]
                                .has_value()) {
                            ctx.literalBindings
                                [scan->itemName] =
                                *itemValues
                                     [*elementIndex];
                        }
                        if (!scan->indexName
                                 .empty()) {
                            ctx.literalBindings
                                [scan->indexName] =
                                static_cast<long long>(
                                    *elementIndex);
                        }
                    }
                    std::vector<ProofState> continues;
                    ctx.loopExits.push_back(&exits);
                    ctx.loopContinues.push_back(
                        &continues);
                    auto fallthrough = proveBlock(
                        scan->body.get(),
                        std::move(bodyEntry),
                        blockDepth + 1, std::nullopt,
                        "");
                    ctx.loopContinues.pop_back();
                    ctx.loopExits.pop_back();
                    ctx.literalBindings.erase(
                        scan->itemName);
                    if (!scan->indexName.empty()) {
                        ctx.literalBindings.erase(
                            scan->indexName);
                    }
                    if (savedItemValue.has_value()) {
                        ctx.literalBindings
                            [scan->itemName] =
                            *savedItemValue;
                    }
                    if (!scan->indexName.empty() &&
                        savedIndexValue.has_value()) {
                        ctx.literalBindings
                            [scan->indexName] =
                            *savedIndexValue;
                    }
                    if (!fallthrough.has_value()) {
                        return std::nullopt;
                    }
                    continues.insert(
                        continues.end(),
                        fallthrough->begin(),
                        fallthrough->end());
                    return dedupStates(
                        std::move(continues));
                };
                const auto boundCarried =
                    [&](const ProofState& state) {
                        return !state.boundResult
                                    .empty() &&
                            state.boundResult !=
                                "\x1ftail" &&
                            state.boundDepth >=
                                blockDepth + 1;
                    };
                if (knownCount.has_value() &&
                    *knownCount <= 16) {
                    // Unroll per element: a continue
                    // state enters the next element,
                    // and after the last element it
                    // is an exit.
                    for (size_t element = 0;
                         element < *knownCount &&
                         !entry.empty();
                         ++element) {
                        auto continues = runBody(
                            entry, element);
                        if (!continues.has_value()) {
                            return std::nullopt;
                        }
                        entry = std::move(*continues);
                        if (element + 1 <
                            *knownCount) {
                            for (const ProofState&
                                     state : entry) {
                                if (boundCarried(
                                        state)) {
                                    return std::nullopt;
                                }
                            }
                        }
                    }
                    exits.insert(exits.end(),
                                 entry.begin(),
                                 entry.end());
                } else {
                    // Nonempty of unknown or large
                    // count: the body may end after
                    // any element, so a continue
                    // state is both a re-entry and
                    // an exit.
                    std::vector<ProofState> seen;
                    while (!entry.empty()) {
                        seen.insert(seen.end(),
                                    entry.begin(),
                                    entry.end());
                        auto continues =
                            runBody(entry, std::nullopt);
                        if (!continues.has_value()) {
                            return std::nullopt;
                        }
                        exits.insert(
                            exits.end(),
                            continues->begin(),
                            continues->end());
                        entry.clear();
                        for (const ProofState& state :
                             *continues) {
                            if (boundCarried(state)) {
                                return std::nullopt;
                            }
                            bool known = false;
                            for (const ProofState&
                                     prior : seen) {
                                known = known ||
                                    (prior.stored ==
                                         state
                                             .stored &&
                                     prior.boundResult ==
                                         state
                                             .boundResult &&
                                     prior.boundDepth ==
                                         state
                                             .boundDepth &&
                                     prior
                                             .boundIncoming ==
                                         state
                                             .boundIncoming &&
                                     prior.boundOld ==
                                         state
                                             .boundOld &&
                                     prior.boundOtherOld ==
                                         state.boundOtherOld &&
                                     prior
                                             .localCounts ==
                                         state
                                             .localCounts);
                            }
                            if (!known) {
                                entry.push_back(state);
                            }
                        }
                    }
                }
                next = dedupStates(std::move(exits));
            } else {
                // Scopes, try, raw: a store inside
                // one is not proven exactly once, so
                // it never proves the unconditional
                // store.
                return std::nullopt;
            }
            states = dedupStates(std::move(next));
            if (states.empty() && !last) {
                // Every path returned; statements
                // after are unreachable. Sema flags
                // them dead; the proof stands on the
                // returns alone.
                return states;
            }
        }
        if (blockDepth > 0) {
            for (ProofState& state : states) {
                for (const std::string& name :
                     boundRoots) {
                    eraseCountsAtUnder(state, {name});
                }
            }
        }
        // A bound result bound in this block drops
        // at its end unless a return carried it out
        // or an assign transferred it to an outer
        // place (boundDepth 0).
        for (const ProofState& state : states) {
            if (!state.boundResult.empty() &&
                state.boundResult != "\x1ftail" &&
                state.boundDepth >= blockDepth &&
                blockDepth > 0) {
                return std::nullopt;
            }
        }
        return states;
    };
    proveBlock =
        [&](const BlockStmt* block,
            std::vector<ProofState> states,
            int blockDepth,
            std::optional<ExprContext> tailContext,
            const std::string& tailBindName)
        -> std::optional<std::vector<ProofState>> {
        // Side-closure registrations are scoped to
        // the block that defines them.
        const std::set<std::string> saved =
            ctx.sideClosures;
        const auto savedCaptures =
            ctx.sideClosureCaptures;
        auto result = proveBlockInner(
            block, std::move(states), blockDepth,
            tailContext, tailBindName);
        ctx.sideClosures = saved;
        ctx.sideClosureCaptures = savedCaptures;
        return result;
    };

    const bool returnsValue =
        fnSig->returnType.name != "Unit";
    auto fallthrough = proveBlock(
        fn->body.get(), std::vector{ProofState{}}, 0,
        returnsValue
            ? std::optional<ExprContext>(
                  ExprContext::Return)
            : std::nullopt,
        "");
    if (!fallthrough.has_value() ||
        !ctx.target.has_value()) {
        return std::nullopt;
    }
    for (const ProofState& state : *fallthrough) {
        // Falling off the end is the Unit return: the
        // value must be stored and no bound result
        // may drop with the frame. A value-returning
        // body falling through has no tail value to
        // carry a bound result out.
        if (!state.stored ||
            !state.boundResult.empty()) {
            return std::nullopt;
        }
    }
    if (returns.empty() && fallthrough->empty()) {
        return std::nullopt;
    }
    // The proven target is mentioned only as a
    // header read's receiver in every side
    // expression, and never as an assign target: any
    // other mention (a pop, a reset, a hand-off, an
    // extraction beside the store) could drop the
    // stored element before the carrier's last use.
    for (const Expr* side : ctx.sideExprs) {
        if (!targetOnlyHeaderRead(side,
                                  ctx.targetName)) {
            return std::nullopt;
        }
    }
    for (const Expr* target : ctx.assignTargets) {
        if (exprMentionsName(target, ctx.targetName)) {
            return std::nullopt;
        }
    }
    HelperStoreProof proof;
    proof.targetParam = ctx.target->first;
    proof.path = ctx.target->second;
    proof.handBackIncoming = ctx.handBackIncoming;
    proof.handBackOld = ctx.handBackOld;
    proof.paramPlaceParam = ctx.paramPlaceParam;
    proof.countUnproven = ctx.countUnproven;
    return proof;
}

std::optional<OwnershipChecker::HelperStoreProof>
OwnershipChecker::proveHelperStoreInner(
    FnDecl* fn, size_t valueIndex, int depth,
    std::set<std::pair<const FnDecl*, size_t>>&
        visiting) const {
    if (!fn || !fn->body || depth > 4 ||
        valueIndex >= fn->params.size() ||
        fn->params[valueIndex].isSelf ||
        !visiting.emplace(fn, valueIndex).second) {
        return std::nullopt;
    }
    const FunctionSignature* fnSig =
        semantic ? semantic->lookupFunctionSignature(fn)
                 : nullptr;
    if (!fnSig) {
        return std::nullopt;
    }
    const bool hasSelf = !fn->params.empty() &&
        fn->params.front().isSelf;
    const size_t plain =
        valueIndex - (hasSelf ? 1 : 0);
    if (plain >= fnSig->paramTypes.size() ||
        !fnSig->paramTypes[plain].viewKind.empty()) {
        return std::nullopt;
    }
    std::set<const FnDecl*> visitingExtraction;
    auto result = proveHelperBody(
        fn, fn->params[valueIndex].name, false, depth,
        visiting, visitingExtraction);
    visiting.erase({fn, valueIndex});
    return result;
}

std::optional<OwnershipChecker::HelperStoreProof>
OwnershipChecker::proveHelperExtractionInner(
    FnDecl* fn, int depth,
    std::set<const FnDecl*>& visiting) const {
    if (!fn || !fn->body || depth > 4 ||
        !visiting.emplace(fn).second) {
        return std::nullopt;
    }
    std::set<std::pair<const FnDecl*, size_t>>
        visitingStore;
    auto result = proveHelperBody(
        fn, "\x1fnone", true, depth, visitingStore,
        visiting);
    visiting.erase(fn);
    return result;
}

} // namespace claw::frontend
