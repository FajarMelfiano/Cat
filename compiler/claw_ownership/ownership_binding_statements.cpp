#include "claw_ownership/ownership_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"
#include "claw_frontend/ast/range_literal.h"

#include <algorithm>
#include <iterator>
#include <unordered_set>

namespace claw::frontend {

using namespace ownership_detail;
void OwnershipChecker::checkBindingStmt(BindingStmt* bind) {
    if (bind->tuplePattern) {
        const ResolvedType tupleType = bind->value ? typeOfExpr(bind->value.get()) : makeUnknownType();
        const auto* identifierSource = bind->value ? dynamic_cast<IdentExpr*>(bind->value.get()) : nullptr;
        const bool projectedSource = bind->value &&
            (dynamic_cast<MemberExpr*>(bind->value.get()) || dynamic_cast<IndexExpr*>(bind->value.get()));
        if (tupleType.name == "Tuple" && tupleType.isOwned() && projectedSource) {
            reportError(
                bind->value.get(),
                "Cannot destructure an owned tuple projection; move the whole tuple into a local first.");
        }
        // Independence is proven before the value is
        // consumed: consuming a maker element clears
        // the derived guard that proves dependence.
        const bool provenIndependent =
            bind->value &&
            tupleValueProvenIndependent(bind->value.get());
        if (bind->value) {
            checkExpr(bind->value.get(), tupleType.name == "Tuple" && tupleType.isOwned() &&
                !identifierSource && !projectedSource);
            if (!pathReachable) {
                return;
            }
        }

        if (tupleType.name == "Tuple") {
            if (identifierSource) {
                auto* source = identifierSource;
                const auto sourceIt = varStates.find(source->name);
                if (sourceIt != varStates.end() && isDefinitelyInitialized(sourceIt->second.storageState)) {
                    auto& sourceState = sourceIt->second;
                    recordDropFlagClear(source, source->name, sourceState);
                    std::unordered_set<std::string> ownedVisiting;
                    if (sourceState.isClosureCapture &&
                        pickTypeContainsOwned(sourceState.type, ownedVisiting) &&
                        rejectCaptureMove(source, source->name, sourceState)) {
                        sourceState.storageState = StorageState::Moved;
                        sourceState.activeBorrows.clear();
                    } else if (hasActiveBorrow(sourceState)) {
                        // The aggregate's own envguard /
                        // maker-pair stamp is not a view
                        // blocking the destructure; the
                        // named maker-pair rejection below
                        // decides that separation.
                        const BorrowToken* borrow = nullptr;
                        for (const BorrowToken& active :
                             sourceState.activeBorrows) {
                            const std::string& root =
                                active.rootBindingIdentity;
                            if (active.storedElementGuard) {
                                pendingPickStoredGuards
                                    .push_back(active);
                                continue;
                            }
                            if (active.carrierBindingKey ==
                                    sourceState
                                        .backendBindingKey &&
                                (root ==
                                     "envguard:" +
                                         sourceState
                                             .backendBindingKey ||
                                 root ==
                                     "aggregate:" +
                                         sourceState
                                             .backendBindingKey)) {
                                continue;
                            }
                            borrow = &active;
                            break;
                        }
                        if (borrow) {
                            const auto origin = borrowOrigin(*borrow);
                            if (origin.has_value() && origin->isValid()) {
                                reportError(source->span, ownerConflictMessage(source->name, *borrow, "move"),
                                    "move occurs here", {DiagnosticLabel{*origin, "borrow starts here", {}}});
                            } else {
                                reportError(source, ownerConflictMessage(source->name, *borrow, "move"));
                            }
                        } else {
                            sourceState.storageState = StorageState::Moved;
                            sourceState.activeBorrows.clear();
                        }

                    } else {
                        sourceState.storageState = StorageState::Moved;
                        sourceState.activeBorrows.clear();
                    }
                }
            }
        }

        registerTuplePatternBindings(bind->tuplePattern.get(), tupleType);
        // Destructured closure elements adopt the
        // tuple's capture guards exactly as a plain
        // binding copy does: without this the guard
        // ended at the destructure and mutating the
        // captured owner before calling the extracted
        // closure passed `check` (a use-after-free
        // through the captured view). When the
        // elements are not proven independent (a
        // parameter tuple, an imported/contract maker
        // pair, a local maker/result pair), each
        // extracted closure additionally guards every
        // sibling binding: one element may borrow
        // another element's environment, so no sibling
        // may be consumed, mutated, or dropped before
        // the extracted closure's last use. That
        // provenance relation, not a blanket
        // destructure rejection, is what keeps the
        // dangerous separation `CAT0202` while the
        // ordinary destructure-and-call form is exact.
        // A discarded owned element cannot be guarded
        // that way (it drops at the destructure), so
        // discarding one beside an extracted closure
        // of an unproven tuple stays rejected.
        {
            struct PatternBinding {
                std::string name;
                std::string key;
                ResolvedType type;
                std::string path;
            };
            std::vector<PatternBinding> bindings;
            bool discardedOwner = false;
            const std::function<void(const PickPattern*,
                                     const ResolvedType&,
                                     const std::string&)>
                collect = [&](const PickPattern* pattern,
                              const ResolvedType& type,
                              const std::string& path) {
                    if (!pattern) {
                        return;
                    }
                    if (pattern->kind ==
                        PickPatternKind::Binding) {
                        bindings.push_back(
                            {pattern->name,
                             pattern->backendBindingKey,
                             type, path});
                        return;
                    }
                    if (pattern->kind ==
                        PickPatternKind::Wildcard) {
                        // A discarded element drops at
                        // the destructure; only a plain
                        // scalar owns no environment an
                        // extracted closure could borrow.
                        static const std::unordered_set<
                            std::string>
                            plainScalars = {
                                "Int8", "Int16", "Int32",
                                "Int64", "UInt8", "UInt16",
                                "UInt32", "UInt64", "USize",
                                "ISize", "Float32", "Float64",
                                "Bool", "Char", "Unit"};
                        if (type.isOwned() &&
                            !plainScalars.count(type.name)) {
                            discardedOwner = true;
                        }
                        return;
                    }
                    if (pattern->kind ==
                            PickPatternKind::Tuple &&
                        type.name == "Tuple") {
                        for (size_t i = 0;
                             i < pattern->elements.size() &&
                             i < type.params.size();
                             ++i) {
                            collect(
                                pattern->elements[i].get(),
                                type.params[i],
                                path + "." +
                                    std::to_string(i));
                        }
                    }
                };
            collect(bind->tuplePattern.get(), tupleType, "");
            size_t fnDeepBindings = 0;
            for (const PatternBinding& binding : bindings) {
                if (typeContainsFnDeep(binding.type)) {
                    ++fnDeepBindings;
                }
            }
            // Proven independent elements (a literal
            // pair, a call whose body returns
            // independent closures, a proven tuple
            // binding) need no sibling guard: neither
            // element's environment is owned by the
            // other. Every other tuple -- a parameter
            // pair, an imported/contract maker pair, a
            // local maker/result pair -- may hold an
            // element borrowing a sibling's
            // environment, so each extracted closure
            // guards every owned sibling binding until
            // its last use instead of the destructure
            // being rejected outright.
            const bool unprovenPair =
                !provenIndependent ||
                !pendingAggregateTransferTokens.empty();
            if (unprovenPair && discardedOwner &&
                fnDeepBindings >= 1) {
                reportError(
                    bind,
                    "Cannot destructure this tuple "
                    "discarding an element beside an "
                    "extracted closure: the closure may "
                    "borrow the discarded element's "
                    "environment, which drops at the "
                    "destructure. Hint: bind every "
                    "element and keep it alive until the "
                    "closure's last call, or keep the "
                    "pair together in its tuple.");
            }
            if (unprovenPair) {
                static const std::unordered_set<
                    std::string>
                    plainScalars = {
                        "Int8", "Int16", "Int32",
                        "Int64", "UInt8", "UInt16",
                        "UInt32", "UInt64", "USize",
                        "ISize", "Float32", "Float64",
                        "Bool", "Char", "Unit"};
                for (const PatternBinding& carrier :
                     bindings) {
                    if (carrier.key.empty() ||
                        !typeContainsFnDeep(
                            carrier.type)) {
                        continue;
                    }
                    for (const PatternBinding& root :
                         bindings) {
                        if (root.key == carrier.key ||
                            root.type.isView() ||
                            (!typeContainsFnDeep(
                                 root.type) &&
                             (!root.type.isOwned() ||
                              plainScalars.count(
                                  root.type.name)))) {
                            continue;
                        }
                        auto rootIt =
                            varStates.find(root.name);
                        if (rootIt == varStates.end() ||
                            rootIt->second
                                .backendBindingKey !=
                                root.key) {
                            continue;
                        }
                        BorrowToken token;
                        token.rootName = root.name;
                        token.viewKind = "ref";
                        token.rootBindingIdentity =
                            rootIt->second
                                .bindingIdentity;
                        token.borrowId =
                            nextBorrowId++;
                        token.carrierBindingKey =
                            carrier.key;
                        token.originSpan = bind->span;
                        rootIt->second.activeBorrows
                            .push_back(
                                std::move(token));
                    }
                }
            }
            for (const PatternBinding& binding :
                 bindings) {
                adoptPendingPickStoredGuards(
                    binding.name);
            }
            pendingPickStoredGuards.clear();
            if (bind->value) {
                for (const PatternBinding& binding :
                     bindings) {
                    if (binding.key.empty() ||
                        !typeContainsFnDeep(binding.type)) {
                        continue;
                    }
                    duplicateClosureCaptureTokens(
                        bind->value.get(), binding.key);
                    if (!identifierSource) {
                        acquireCarrierCandidateTokens(
                            bind->value.get(), tupleType,
                            binding.key, bind, 0, false);
                    }
                    recordClaimSummary(
                        binding.key, binding.name,
                        claimSummaryAtPath(
                            claimSummaryOf(
                                bind->value.get()),
                            binding.path));
                }
            }
        }
        return;
    }

const auto bindingTypeIt = semantic->result().bindingTypes.find(bind);
    const ResolvedType bindingType = bindingTypeIt != semantic->result().bindingTypes.end()
        ? bindingTypeIt->second
        : makeUnknownType();

    const size_t closureFrameDepth = pendingClosureCaptureFrames.size();
    const bool provenIndependentTuple =
        bind->value && bindingType.name == "Tuple" &&
        tupleValueProvenIndependent(bind->value.get());
    // A whole-root move (`var h2 = h`) adopts the
    // source's capture guards before the initializer
    // is checked: consuming the source clears its
    // active borrows, so adopting afterwards cloned
    // nothing and a self-store guard stayed behind on
    // the moved-from root while the new root's
    // sibling grew under the stored closure
    // (integrasi47 audit). The retargeted clone waits
    // in pendingSelfGuardTokens until defineTrackedVar
    // below; the original token still guards the move
    // itself through markSelfGuardedTransfer.
    const bool adoptedIdentSource = [&] {
        const auto* ident =
            bind->value
                ? dynamic_cast<const IdentExpr*>(
                      bind->value.get())
                : nullptr;
        if (!ident ||
            !typeContainsFnDeep(bindingType)) {
            return false;
        }
        // Only a source carrying a self-store guard
        // needs the early adoption; an ordinary
        // closure/maker move keeps the established
        // adopt-after-consume order its plain-maker
        // transfer proof is built on.
        const auto sourceIt =
            varStates.find(ident->name);
        if (sourceIt == varStates.end()) {
            return false;
        }
        for (const BorrowToken& active :
             sourceIt->second.activeBorrows) {
            if (active.selfGuard &&
                active.carrierBindingKey ==
                    ident->backendBindingKey) {
                return true;
            }
        }
        return false;
    }();
    if (adoptedIdentSource) {
        adoptClosureValue(bind->value.get(),
                          bind->backendBindingKey,
                          closureFrameDepth, bind->name);
    }
    if (bind->value) {
        const bool consumeInitializer = !bindingType.isView() && typeOfExpr(bind->value.get()).isOwned();
        if (consumeInitializer) {
            markSelfGuardedTransfer(
                bind->value.get(),
                adoptedIdentSource
                    ? bind->backendBindingKey
                    : std::string{});
            markPlainMakerTransfer(
                bind->value.get(), bind->name,
                scopeStack.empty()
                    ? 0
                    : scopeStack.size() - 1,
                false);
        }
        {
            const auto boundCalls =
                registerBoundStoreTargets(
                    bind->value.get(), bind->name);
            checkExpr(bind->value.get(),
                      consumeInitializer);
            unregisterBoundStoreTargets(boundCalls,
                                        bind->name);
        }
        if (!pathReachable) {
            return;
        }
    }
    if (bind->value && typeContainsFnDeep(bindingType) &&
        !adoptedIdentSource) {
        // The new binding is the closure carrier: captures of
        // a closure literal in the initializer, and of any
        // closure binding the initializer copies or returns,
        // guard their owners until this binding's last use.
        // A container binding (Maybe/Array/choice/shape
        // holding the closure) is a carrier the same way,
        // and it may not be declared outside a captured
        // owner's scope: the closure could be called after
        // the owner drops, the escape the MIR gate rejects
        // at build.
        adoptClosureValue(bind->value.get(),
                          bind->backendBindingKey, closureFrameDepth,
                          bind->name);
        if (!scopeStack.empty()) {
            checkClosureCarrierScope(
                bind, bind->backendBindingKey,
                scopeStack.size() - 1, bind->name);
        }
    } else if (bind->value && isBorrowCarrierType(bindingType)) {
        // A carrier result of a closure literal call
        // (`val u = (|| t)()`): the capture clone guards
        // the ultimate owner until this binding's last
        // use, exactly like the carrier token acquired
        // below. Without the tag the clone stayed lexical
        // and mutating the owner after `u`'s last use was
        // a false reject.
        tagPendingClosureCaptures(bind->backendBindingKey,
                                  closureFrameDepth);
    }

    if (bind->value) {
        recordClosurePairIndependent(bind->name,
                                     bind->value.get());
        recordClosureWritableSpan(bind->name,
                                  bind->value.get());
    }
    TrackedVar state;
    state.provenIndependentTuple =
        provenIndependentTuple;
    state.provenWritableSpan =
        bind->value &&
        exprProvenWritableSpan(bind->value.get());
    state.knownHarmlessPlaces =
        bind->value
            ? knownHarmlessPlacesOf(bind->value.get())
            : std::nullopt;
    state.type = bindingType;
    state.isMutableStorage = bind->isMutable;
    state.declaredUninitialized = !bind->value;
    state.storageState = bind->value ? StorageState::Initialized : StorageState::Uninitialized;
    state.backendBindingKey = bind->backendBindingKey;
    state.isStaticBorrow = bind->value && isStaticBorrowExpr(bind->value.get());
    state.provenAtMostOnePlaces =
        bind->value
            ? provenAtMostOnePlacesOf(bind->value.get())
            : std::set<std::vector<std::string>>{};
    state.provenAtMostOneElement =
        state.provenAtMostOnePlaces->count(
            std::vector<std::string>{}) != 0;
    state.provenExactElementCounts =
        bind->value
            ? provenExactCountsOf(bind->value.get())
            : std::map<std::vector<std::string>,
                       size_t>{};
    if (typeCarriesBorrow(bindingType) && bind->value) {
        // The initializer moves a source Span binding, so a proven
        // mutable Span keeps its proof on the copy. A value
        // whose may-set is wider than one owner (a branch
        // merge of two owners, a copy of such a carrier) or
        // an external/closure call result with no proven
        // single source takes the multi-candidate path
        // below even when a conservative token resolves:
        // this binding guards every candidate owner.
        std::optional<BorrowToken> token;
        if (!carrierNeedsCandidateTokens(bind->value.get()) &&
            (token = resolveBorrowToken(bind->value.get(), bindingType, false, true))) {
            token->borrowId = nextBorrowId++;
            token->carrierBindingKey = bind->backendBindingKey;
            std::optional<std::pair<size_t, size_t>> targetPosition;
            if (!scopeStack.empty()) {
                targetPosition = std::make_pair(scopeStack.size() - 1, scopeStack.back().bindings.size());
            }
            if (!targetPosition.has_value() || !borrowFitsBindingScope(*token, *targetPosition)) {
                reportError(
                    bind,
                    "Borrowed view `" + bindingType.describe() + "` would still be in use after the value it refers to is gone. Hint: keep the view inside the block where its owner lives, or return a view only from a ref parameter.");
            } else if (acquireBorrowToken(*token, bind->value.get())) {
                state.lexicalBorrow = token;
            }
        } else if (!scopeStack.empty()) {
            // Guard every candidate owner until this
            // binding's last use.
            const auto acquired =
                acquireCarrierCandidateTokens(
                    bind->value.get(), bindingType,
                    bind->backendBindingKey, bind,
                    scopeStack.size() - 1, true);
            if (!acquired.empty()) {
                state.lexicalBorrow = acquired.front();
            }
        }
    }

    const auto priorBinding = varStates.find(bind->name);
    if (priorBinding != varStates.end() && hasActiveBorrow(priorBinding->second)) {
        if (const auto* borrow = firstActiveBorrow(priorBinding->second)) {
            reportError(
                bind,
                "Cannot shadow `" + bind->name + "` while a view of `" + formatBorrowTarget(*borrow) +
                    "` is still live. Hint: use a different variable name or end the view's scope first.");
        }
    }

    defineTrackedVar(bind->name, state);
    stampAggregateEnvGuard(bind->name,
                           bind->backendBindingKey,
                           bindingType);
    applyPlainMakerTransfers(bind->name);
    applyBoundStoreTransfers(bind->value.get(),
                          bind->name);
    return;
}

} // namespace claw::frontend
