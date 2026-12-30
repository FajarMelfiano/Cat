#include "claw_ownership/ownership_borrow_helper_store_walker.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>

// Helper-store proof block walk (integrasi63
// residual split): statements of the helper body
// threading proof states, including the
// exactly-once loop/scan forms. See
// ownership_borrow_helper_store_proof.cpp for the
// proof grammar.
namespace claw::frontend {

using namespace ownership_detail;

using ProofState = helper_store_detail::ProofState;
using ExprContext = helper_store_detail::ExprContext;
using CountMap = ownership_detail::HelperCountMap;

std::vector<ProofState>
OwnershipChecker::HelperStoreProofWalker::dedupStates(
    std::vector<ProofState> states) {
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
             kept.mutatedPlaces ==
                 state.mutatedPlaces &&
             kept.nonemptyPlaces ==
                 state.nonemptyPlaces &&
             kept.placeAliases ==
                 state.placeAliases &&
             kept.boundOtherOld ==
                 state.boundOtherOld);
        }
        if (!present) {
            out.push_back(state);
        }
    }
    return out;
}

std::optional<std::vector<ProofState>>
OwnershipChecker::HelperStoreProofWalker::proveBlockInner(
    const BlockStmt* block,
    std::vector<ProofState> states, int blockDepth,
    std::optional<ExprContext> tailContext,
    const std::string& tailBindName) {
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
                    // Lower-bound and alias
                    // transfer (integrasi64
                    // residual): a binding from
                    // a proven-nonempty place is
                    // nonempty, and a binding
                    // directly from a parameter
                    // place aliases it for the
                    // conditional scan proof.
                    const auto rootCount =
                        valueCounts.find({});
                    if (rootCount !=
                            valueCounts.end() &&
                        rootCount->second >= 1) {
                        done.nonemptyPlaces.insert(
                            {bind->name});
                    } else if (const auto place =
                                   unwrappedPlace(
                                       bind->value
                                           .get())) {
                        std::vector<std::string>
                            key{place->first};
                        key.insert(
                            key.end(),
                            place->second.begin(),
                            place->second.end());
                        if (state.nonemptyPlaces
                                .count(key)) {
                            done.nonemptyPlaces
                                .insert({bind->name});
                        }
                    }
                    notePlaceAlias(bind->name,
                                   bind->value.get(),
                                   state, done);
                    noteCallResultCount(
                        {bind->name},
                        bind->value.get(), state,
                        done);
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
                ctx.sideClosureViewPlaces.erase(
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
                place->first == ctx.valueName) {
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
                    notePlaceMutated(done, key);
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
                    const auto rootCount =
                        valueCounts.find({});
                    if (rootCount !=
                            valueCounts.end() &&
                        rootCount->second >= 1) {
                        done.nonemptyPlaces.insert(
                            key);
                    } else if (const auto place =
                                   unwrappedPlace(
                                       assign->value
                                           .get())) {
                        std::vector<std::string>
                            from{place->first};
                        from.insert(
                            from.end(),
                            place->second.begin(),
                            place->second.end());
                        if (state.nonemptyPlaces
                                .count(from)) {
                            done.nonemptyPlaces
                                .insert(key);
                        }
                    }
                    if (place->second.empty()) {
                        notePlaceAlias(
                            place->first,
                            assign->value.get(),
                            state, done);
                    }
                    noteCallResultCount(
                        key, assign->value.get(),
                        state, done);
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
                ctx.sideClosureViewPlaces.erase(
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
                if (!checker.harmlessHelperSideExpr(
                        ifStmt->condition.get(),
                        ctx.valueName,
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
                if (!checker.harmlessHelperSideExpr(
                        pick->value.get(), ctx.valueName,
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
                        binding == ctx.valueName) {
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
                    ctx.sideClosureViewPlaces.erase(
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
            size_t rounds = 0;
            while (!entry.empty()) {
                if (++rounds > 16) {
                    return std::nullopt;
                }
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
                                     .localCounts &&
                             prior.mutatedPlaces ==
                                 state
                                     .mutatedPlaces &&
                             prior.nonemptyPlaces ==
                                 state
                                     .nonemptyPlaces &&
                             prior.placeAliases ==
                                 state
                                     .placeAliases);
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
            // stored. A scan over a parameter
            // place of unknown count (a `ref Vec`
            // parameter, integrasi63 residual)
            // may run zero times on an empty
            // container: the proof is conditional
            // on that place holding at least one
            // element at the call, recorded as a
            // nonempty precondition the caller
            // discharges from its exact-count
            // proof. The body walk is then the
            // nonempty-unknown-count walk below: a
            // continue state is both a re-entry
            // and an exit, so a skip that may
            // skip every element, or a fallthrough
            // before the store, still fails. A
            // scan over any other place of unknown
            // count stays conservative.
            if (!scan->body || !scan->iterable ||
                paramIndexOf(scan->itemName)
                    .has_value() ||
                scan->itemName == ctx.valueName ||
                (!scan->indexName.empty() &&
                 (paramIndexOf(scan->indexName)
                      .has_value() ||
                  scan->indexName == ctx.valueName))) {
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
                if (!checker.harmlessHelperSideExpr(
                        scan->iterable.get(),
                        ctx.valueName,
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
            // A scan over a call result whose
            // count the callee summary proves
            // (integrasi65 residual): exact and
            // nonempty decide here, a forwarded
            // parameter place records the same
            // precondition a scan over that
            // place records below. The summary
            // must agree on every entry path.
            std::optional<std::pair<
                size_t, std::vector<std::string>>>
                scanForward;
            if (!knownCount.has_value() && !nonempty) {
                std::vector<
                    helper_store_detail::ReturnCountInfo>
                    infos;
                for (const ProofState& state : states) {
                    infos.push_back(callReturnCountInfo(
                        scan->iterable.get(), state));
                }
                bool allExact = !infos.empty();
                bool allNonempty = !infos.empty();
                bool allForward = !infos.empty();
                for (const auto& info : infos) {
                    allExact =
                        allExact &&
                        info.exact.has_value() &&
                        *info.exact ==
                            *infos.front().exact;
                    allNonempty =
                        allNonempty &&
                        (info.nonempty ||
                         (info.exact.has_value() &&
                          *info.exact >= 1));
                    allForward =
                        allForward &&
                        info.forward.has_value() &&
                        info.forward ==
                            infos.front().forward;
                }
                if (allExact) {
                    knownCount = infos.front().exact;
                    nonempty = *knownCount >= 1;
                } else if (allNonempty) {
                    nonempty = true;
                } else if (allForward) {
                    scanForward = infos.front().forward;
                }
            }
            bool zeroExit = false;
            if (!nonempty &&
                !(knownCount.has_value() &&
                  *knownCount == 0)) {
                // Proven nonempty on every entry
                // path without an agreed exact
                // count (integrasi64 residual):
                // branch counts that disagree but
                // are each at least one, or a
                // lower-bound place (`xs.push(1)`
                // before the scan). No caller
                // precondition is recorded.
                const auto place = unwrappedPlace(
                    scan->iterable.get());
                bool allNonempty = !states.empty();
                for (const ProofState& state :
                     states) {
                    const CountMap counts =
                        localCountsOf(
                            scan->iterable.get(),
                            state);
                    const auto root =
                        counts.find({});
                    if (root != counts.end() &&
                        root->second >= 1) {
                        continue;
                    }
                    bool lowerBound = false;
                    if (place.has_value()) {
                        std::vector<std::string>
                            key{place->first};
                        key.insert(
                            key.end(),
                            place->second.begin(),
                            place->second.end());
                        lowerBound =
                            state.nonemptyPlaces
                                .count(key) != 0;
                    }
                    if (!lowerBound) {
                        allNonempty = false;
                        break;
                    }
                }
                if (allNonempty) {
                    nonempty = true;
                } else if (scanForward.has_value() &&
                           !ctx.zeroScanPass) {
                    // The call result forwards a
                    // parameter place (a helper
                    // returning `xs.span()`, a side
                    // closure handing it back): the
                    // scan is conditional on that
                    // place exactly as a scan over
                    // the place itself is.
                    if (std::find(
                            ctx.nonemptyPreconditions
                                .begin(),
                            ctx.nonemptyPreconditions
                                .end(),
                            *scanForward) ==
                        ctx.nonemptyPreconditions
                            .end()) {
                        ctx.nonemptyPreconditions
                            .push_back(*scanForward);
                    }
                    nonempty = true;
                } else if (ctx.zeroScanPass) {
                    // Zero-scan pass (integrasi64
                    // residual): the scan may run
                    // zero times, so the entry
                    // states are exits beside the
                    // body exits and no
                    // precondition is recorded. A
                    // side scan beside an
                    // unconditional store proves
                    // here; a store that needs
                    // the scan to run fails this
                    // pass and the conditional
                    // walk decides it.
                    zeroExit = true;
                    nonempty = true;
                } else {
                    // Conditional nonempty: a
                    // parameter place (or a local
                    // alias of one, or a `span()`
                    // of one) holding a
                    // collection whose exact
                    // count the caller may prove.
                    const ResolvedType
                        iterableType =
                            checker.typeOfExpr(
                                scan->iterable
                                    .get());
                    const bool collection =
                        iterableType.name ==
                            "Vec" ||
                        iterableType.name ==
                            "Span" ||
                        iterableType.name ==
                            "Set" ||
                        iterableType.name ==
                            "Map" ||
                        iterableType.name ==
                            "Queue";
                    if (!collection ||
                        !place.has_value()) {
                        return std::nullopt;
                    }
                    // Every entry state must
                    // still hold the entry value
                    // at this place (or a
                    // locally proven nonempty
                    // count): a path that
                    // emptied or may have
                    // emptied it before the scan
                    // is not rescued by the
                    // caller's proof.
                    std::optional<std::pair<
                        size_t,
                        std::vector<std::string>>>
                        entry;
                    for (const ProofState& state :
                         states) {
                        const CountMap counts =
                            localCountsOf(
                                scan->iterable
                                    .get(),
                                state);
                        const auto root =
                            counts.find({});
                        if (root != counts.end() &&
                            root->second >= 1) {
                            continue;
                        }
                        std::vector<std::string>
                            key{place->first};
                        key.insert(
                            key.end(),
                            place->second.begin(),
                            place->second.end());
                        if (state.nonemptyPlaces
                                .count(key)) {
                            continue;
                        }
                        const auto precondition =
                            preconditionForPlace(
                                *place, state);
                        if (!precondition
                                 .has_value()) {
                            return std::nullopt;
                        }
                        if (entry.has_value() &&
                            *entry !=
                                *precondition) {
                            return std::nullopt;
                        }
                        entry = precondition;
                    }
                    if (entry.has_value() &&
                        std::find(
                            ctx.nonemptyPreconditions
                                .begin(),
                            ctx.nonemptyPreconditions
                                .end(),
                            *entry) ==
                            ctx.nonemptyPreconditions
                                .end()) {
                        ctx.nonemptyPreconditions
                            .push_back(*entry);
                    }
                    nonempty = true;
                }
            }
            ctx.sideScanIterables.push_back(
                scan->iterable.get());
            ctx.sideClosures.erase(scan->itemName);
            ctx.sideClosureCaptures.erase(
                scan->itemName);
            ctx.sideClosureViewPlaces.erase(
                scan->itemName);
            if (!scan->indexName.empty()) {
                ctx.sideClosures.erase(
                    scan->indexName);
                ctx.sideClosureCaptures.erase(
                    scan->indexName);
                ctx.sideClosureViewPlaces.erase(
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
                *knownCount == 0) {
                // A provably empty scan never
                // runs its body (integrasi64
                // residual): the entry states
                // are the exits, whatever the
                // body spells.
                exits = entry;
            } else if (knownCount.has_value() &&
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
                if (zeroExit) {
                    exits.insert(exits.end(),
                                 entry.begin(),
                                 entry.end());
                }
                std::vector<ProofState> seen;
                size_t rounds = 0;
                while (!entry.empty()) {
                    // A body that grows a counted
                    // place on every pass never
                    // reaches a fixpoint state;
                    // the proof fails instead of
                    // walking forever.
                    if (++rounds > 16) {
                        return std::nullopt;
                    }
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
                                         .localCounts &&
                                 prior.mutatedPlaces ==
                                     state
                                         .mutatedPlaces &&
                                 prior.nonemptyPlaces ==
                                     state
                                         .nonemptyPlaces &&
                                 prior.placeAliases ==
                                     state
                                         .placeAliases);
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
}

std::optional<std::vector<ProofState>>
OwnershipChecker::HelperStoreProofWalker::proveBlock(
    const BlockStmt* block,
    std::vector<ProofState> states, int blockDepth,
    std::optional<ExprContext> tailContext,
    const std::string& tailBindName) {
    // Side-closure registrations are scoped to
    // the block that defines them.
    const std::set<std::string> saved =
        ctx.sideClosures;
    const auto savedCaptures =
        ctx.sideClosureCaptures;
    const auto savedViewPlaces =
        ctx.sideClosureViewPlaces;
    auto result = proveBlockInner(
        block, std::move(states), blockDepth,
        tailContext, tailBindName);
    ctx.sideClosures = saved;
    ctx.sideClosureCaptures = savedCaptures;
    ctx.sideClosureViewPlaces = savedViewPlaces;
    return result;
}

} // namespace claw::frontend
