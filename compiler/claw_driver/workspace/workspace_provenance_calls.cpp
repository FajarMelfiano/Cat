#include "claw_driver/workspace/workspace_borrow_provenance_internal.h"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <functional>
#include <limits>
#include <set>
#include <unordered_set>
#include <utility>

namespace claw::workspace {

using namespace claw::frontend;

namespace workspace_detail {


Provenance BodyProvenance::classifyCall(const CallExpr* call, ProvenanceEnv& env,
                        std::vector<Provenance>& returns,
                        const std::string& selfType) {
    if (const auto* callee =
            dynamic_cast<const IdentExpr*>(call->callee.get())) {
        if ((callee->name == "Some" || callee->name == "Ok") &&
            call->args.size() == 1) {
            Provenance result = classify(
                call->args.front().get(), env, returns, selfType);
            result.claim =
                prefixedClaimSummary(result.claim, "[]");
            return result;
        }
        if (callee->name == "Fail") {
            for (const auto& arg : call->args) {
                classify(arg.get(), env, returns, selfType);
            }
            return Provenance{};
        }
        if (env.contains(callee->name)) {
            std::vector<Provenance> inputs;
            std::vector<const Expr*> places;
            std::vector<std::optional<ResolvedType>> patterns;
            inputs.push_back(env[callee->name].prov);
            places.push_back(call->callee.get());
            patterns.push_back(env[callee->name].typePattern);
            for (const auto& arg : call->args) {
                inputs.push_back(classify(arg.get(), env, returns,
                                          selfType));
                places.push_back(arg.get());
                patterns.push_back(
                    inferTypePattern(arg.get(), env, selfType));
            }
            recordUnknownCallStores(inputs, places, patterns, env);
            recordPairUnknownCall(inputs, places, patterns, env,
                                  1);
            // Calling a closure value: its summary one
            // depth down is the result, its depth-1
            // claims are the claim event, and its
            // implicit provenance is the callee's own
            // capture sources union the carrying
            // arguments'.
            Provenance result =
                closureCallProvenance(inputs, patterns);
            const FnClaimSummary calleeClaim =
                env[callee->name].prov.claim;
            result.claim =
                shiftedDownClaimSummary(calleeClaim);
            std::vector<FnClaimSummary> argClaims;
            for (size_t i = 1; i < inputs.size(); ++i) {
                argClaims.push_back(inputs[i].claim);
            }
            eventFromSummary(calleeClaim, result,
                             argClaims);
            return result;
        }
    }
    std::vector<Provenance> args;
    std::vector<const Expr*> argPlaces;
    std::vector<std::optional<ResolvedType>> argPatterns;
    for (const auto& arg : call->args) {
        args.push_back(classify(arg.get(), env, returns, selfType));
        argPlaces.push_back(arg.get());
        argPatterns.push_back(
            inferTypePattern(arg.get(), env, selfType));
        // A `ref mut` carrier argument may be retargeted by
        // the callee; it proves nothing afterwards.
        if (const auto* borrow =
                dynamic_cast<const BorrowExpr*>(arg.get());
            borrow && borrow->isMutable) {
            if (const auto* target =
                    dynamic_cast<const IdentExpr*>(borrow->target.get());
                target && env.contains(target->name)) {
                env[target->name].prov = unknownProvenance();
            }
        }
    }
    if (const auto* callee =
            dynamic_cast<const IdentExpr*>(call->callee.get())) {
        const auto siblings = functions.find(callee->name);
        if (siblings != functions.end()) {
            if (siblings->second.size() == 1) {
                const BorrowSibling& sibling =
                    siblings->second.front();
                const ProveResult proven = proveSiblingAt(
                    sibling, std::nullopt, argPatterns);
                recordProvenCallStores(
                    proven.storeEffectsProven &&
                            !visiting.contains(sibling.fn)
                        ? std::optional<std::map<
                              size_t,
                              FunctionSignature::StoreEffect>>(
                              proven.storeEffects)
                        : std::nullopt,
                    args, argPlaces, argPatterns, env,
                    proven.storeClaimSummariesProven &&
                            !visiting.contains(sibling.fn)
                        ? std::optional<std::map<
                              size_t, FnClaimSummary>>(
                              proven.storeClaimSummaries)
                        : std::nullopt);
                if (proven.fnConflictProven &&
                    !visiting.contains(sibling.fn)) {
                    recordPairProvenCall(
                        proven.fnConflictPairs,
                        proven.fnMutatedPaths, args, argPlaces,
                        argPatterns, env);
                } else {
                    recordPairUnknownCall(args, argPlaces,
                                          argPatterns, env);
                }
                return siblingTerm(sibling, false, Provenance{},
                                   args, std::nullopt,
                                   argPatterns, &call->typeArgs);
            }
            recordUnknownCallStores(args, argPlaces, argPatterns,
                                    env);
            recordPairUnknownCall(args, argPlaces, argPatterns,
                                  env);
            Provenance joined;
            for (const BorrowSibling& sibling : siblings->second) {
                joined = joinProvenance(
                    joined,
                    mapSiblingSource(sibling, false, Provenance{},
                                     args));
            }
            joined.exprKnown = false;
            return joined;
        }
        const auto imported =
            context.importedFunctions.find(callee->name);
        if (imported != context.importedFunctions.end() &&
            !imported->second.identity.empty()) {
            recordProvenCallStores(
                imported->second.storeEffectsProven
                    ? std::optional<std::map<
                          size_t, FunctionSignature::StoreEffect>>(
                          imported->second.storeEffects)
                    : std::nullopt,
                args, argPlaces, argPatterns, env,
                imported->second.storeClaimSummariesProven
                    ? std::optional<std::map<
                          size_t, FnClaimSummary>>(
                          imported->second
                              .storeClaimSummaries)
                    : std::nullopt);
            if (imported->second.fnConflictProven) {
                recordPairProvenCall(
                    imported->second.fnConflictPairs,
                    imported->second.fnMutatedPaths, args,
                    argPlaces, argPatterns, env);
            } else {
                recordPairUnknownCall(args, argPlaces,
                                      argPatterns, env);
            }
            return importedTerm(imported->second, false,
                                Provenance{}, args, std::nullopt,
                                argPatterns, &call->typeArgs);
        }
        // Any other call may hand back a borrow of any
        // argument, so the result's provenance joins them:
        // a complete equation for a safe callee. It may
        // also store into a `ref mut` fn-container
        // argument, recorded conservatively.
        recordUnknownCallStores(args, argPlaces, argPatterns, env);
        recordPairUnknownCall(args, argPlaces, argPatterns, env);
        Provenance joined;
        bool mayClaim = false;
        for (size_t i = 0; i < args.size(); ++i) {
            joined = joinProvenance(joined, args[i]);
            mayClaim = mayClaim ||
                !args[i].eventCounts.empty() ||
                summaryHasFnDeepClaim(args[i].claim) ||
                (args[i].claim.unknown &&
                 (!argPatterns[i].has_value() ||
                  patternMayHoldFn(*argPatterns[i])));
        }
        joined.claim = unknownClaimSummary();
        joined.event = mayClaim ? unknownClaimSummary()
                                : FnClaimSummary{};
        joined.eventCounts.clear();
        joined.eventKeys.clear();
        return joined;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(call->callee.get())) {
        const auto* objectIdent =
            dynamic_cast<const IdentExpr*>(member->object.get());
        // `pool.take()` on a static Pool claims the
        // exclusive root, so a downgraded return still
        // guards it at the importer.
        if (objectIdent && member->member == "take" &&
            !env.contains(objectIdent->name) &&
            staticPools.contains(objectIdent->name)) {
            Provenance result;
            const std::string claim = nominalTypeIdentity(
                context.moduleName, objectIdent->name);
            result.staticClaims.insert(claim);
            result.expr.staticClaims.insert(claim);
            result.event.claims[""][1].insert(claim);
            EffectKey key;
            key.kind = EffectKey::Kind::Root;
            key.root = claim;
            addEventCount(result, key, 1);
            return result;
        }
        // Module-qualified imported function:
        // `lib.grab(...)` forwards to the exported
        // declaration whose equation travels with it.
        if (objectIdent && !env.contains(objectIdent->name)) {
            const auto moduleIt =
                context.moduleFunctions.find(objectIdent->name);
            if (moduleIt != context.moduleFunctions.end()) {
                const auto fnIt =
                    moduleIt->second.find(member->member);
                if (fnIt != moduleIt->second.end() &&
                    !fnIt->second.identity.empty()) {
                    recordProvenCallStores(
                        fnIt->second.storeEffectsProven
                            ? std::optional<std::map<
                                  size_t,
                                  FunctionSignature::StoreEffect>>(
                                  fnIt->second.storeEffects)
                            : std::nullopt,
                        args, argPlaces, argPatterns, env,
                        fnIt->second.storeClaimSummariesProven
                            ? std::optional<std::map<
                                  size_t, FnClaimSummary>>(
                                  fnIt->second
                                      .storeClaimSummaries)
                            : std::nullopt);
                    if (fnIt->second.fnConflictProven) {
                        recordPairProvenCall(
                            fnIt->second.fnConflictPairs,
                            fnIt->second.fnMutatedPaths, args,
                            argPlaces, argPatterns, env);
                    } else {
                        recordPairUnknownCall(
                            args, argPlaces, argPatterns, env);
                    }
                    return importedTerm(
                        fnIt->second, false, Provenance{}, args,
                        std::nullopt, argPatterns, &call->typeArgs);
                }
            }
        }
        const bool objectIsValue =
            !objectIdent || env.contains(objectIdent->name) ||
            statics.contains(objectIdent->name);
        const Provenance receiver = objectIsValue
            ? classify(member->object.get(), env, returns, selfType)
            : Provenance{};
        std::optional<ResolvedType> receiverPattern =
            objectIsValue
                ? inferTypePattern(member->object.get(), env,
                                   selfType)
                : std::nullopt;
        if (!objectIsValue && objectIdent) {
            // A type-name receiver: a static associated
            // call (`Holder.make(...)`, `T.make(...)`
            // through a bound). The pattern is the named
            // type, generic when it names a frame
            // parameter.
            ResolvedType pattern;
            pattern.name = canonicalHead(objectIdent->name);
            pattern.category = TypeCategory::Owned;
            const Frame& frame = currentFrame();
            pattern.isGeneric =
                std::find(frame.typeParams.begin(),
                          frame.typeParams.end(),
                          objectIdent->name) !=
                frame.typeParams.end();
            const auto identity =
                context.typeIdentities.find(objectIdent->name);
            if (identity != context.typeIdentities.end() &&
                !pattern.isGeneric) {
                pattern.nominalIdentity = identity->second;
            }
            for (const auto& arg : member->typeArgs) {
                if (const auto inner = patternOf(arg.get())) {
                    pattern.params.push_back(
                        stripPatternView(*inner));
                }
            }
            receiverPattern = pattern;
        }
        const std::string receiverType = receiverPattern.has_value()
            ? receiverPattern->name
            : std::string{};
        // Method inputs for store-effect composition:
        // receiver first (self is 0), then arguments. A
        // type-name receiver has no place; its pattern
        // carries no `ref mut`, so it is never a target.
        std::vector<Provenance> methodInputs = {receiver};
        methodInputs.insert(methodInputs.end(), args.begin(),
                            args.end());
        std::vector<const Expr*> methodPlaces = {
            objectIsValue ? member->object.get() : nullptr};
        methodPlaces.insert(methodPlaces.end(), argPlaces.begin(),
                            argPlaces.end());
        std::vector<std::optional<ResolvedType>> methodPatterns =
            {receiverPattern};
        methodPatterns.insert(methodPatterns.end(),
                              argPatterns.begin(),
                              argPatterns.end());
        // A closure stored in a shape field: `h.f()`
        // calls the field's summary one depth down.
        if (objectIsValue && receiverPattern.has_value()) {
            const auto shapeIt =
                context.shapes.find(receiverType);
            const auto identityShapeIt =
                receiverPattern->nominalIdentity.empty()
                    ? context.shapes.end()
                    : context.shapes.find(
                          receiverPattern->nominalIdentity);
            const BorrowShapeInfo* shape =
                identityShapeIt != context.shapes.end()
                    ? &identityShapeIt->second
                    : shapeIt != context.shapes.end()
                        ? &shapeIt->second
                        : nullptr;
            if (shape && shape->fields.contains(member->member)) {
                Provenance result = closureCallProvenance(
                    methodInputs, methodPatterns);
                const FnClaimSummary fieldClaim =
                    claimSummaryAtPath(
                        receiver.claim, "." + member->member);
                result.claim =
                    shiftedDownClaimSummary(fieldClaim);
                eventFromSummary(fieldClaim, result);
                recordUnknownCallStores(
                    methodInputs, methodPlaces,
                    methodPatterns, env);
                recordPairUnknownCall(methodInputs, methodPlaces,
                                      methodPatterns, env);
                return result;
            }
        }
        // Bound dispatch on a generic receiver (value or
        // static): record the contract term. Only a
        // receiver of the sibling's own impl type may be
        // proven from that sibling's body instead.
        if (receiverPattern.has_value() &&
            receiverPattern->isGeneric) {
            const BorrowContract* contract = nullptr;
            if (const BoundInfo* bound = boundProviding(
                    receiverPattern->name, member->member,
                    contract)) {
                recordUnknownCallStores(methodInputs, methodPlaces,
                                        methodPatterns, env);
                recordPairUnknownCall(methodInputs, methodPlaces,
                                      methodPatterns, env);
                return dispatchTerm(*bound, *contract,
                                    member->member,
                                    *receiverPattern, receiver,
                                    args);
            }
        }
        // Builtin container extraction claims nothing
        // itself: the element claim rides the receiver
        // summary. This must precede the sibling lookup,
        // whose proven effects for `Pool.get` and kin
        // are unknown (raw element access) and would
        // poison the whole exported effect summary of a
        // body that merely reads through a claimed
        // handle, letting two live claims at the
        // importer pass `check`.
        if (objectIsValue &&
            (receiverType == "Vec" ||
             receiverType == "Array" ||
             receiverType == "Span" ||
             receiverType == "Queue" ||
             receiverType == "Map" ||
             receiverType == "Set" ||
             receiverType == "Arena" ||
             receiverType == "Pool" ||
             receiverType == "Anchor")) {
            const std::string& method = member->member;
            const bool arenaLike =
                receiverType == "Arena" ||
                receiverType == "Pool" ||
                receiverType == "Anchor";
            std::optional<FnClaimSummary> extracted;
            if ((method == "get" || method == "get_mut") &&
                arenaLike) {
                extracted = claimSummaryAtPath(
                    receiver.claim, "[]");
            } else if (((method == "get" ||
                         method == "get_mut" ||
                         method == "remove") &&
                        receiverType == "Map") ||
                       ((method == "try_get" ||
                         method == "try_get_mut") &&
                        arenaLike) ||
                       (method == "pop" &&
                        (receiverType == "Vec" ||
                         receiverType == "Queue")) ||
                       (method == "span" &&
                        (receiverType == "Vec" ||
                         receiverType == "Array" ||
                         receiverType == "Span"))) {
                extracted = receiver.claim;
            } else if (method == "try_span" &&
                       (receiverType == "Vec" ||
                        receiverType == "Array" ||
                        receiverType == "Span")) {
                extracted = prefixedClaimSummary(
                    receiver.claim, "[]");
            }
            if (extracted.has_value()) {
                Provenance result = receiver;
                result.claim = *extracted;
                result.event = FnClaimSummary{};
                result.eventCounts.clear();
                result.eventKeys.clear();
                return result;
            }
        }
        const auto siblings =
            methods.find(receiverType + "." + member->member);
        if (!receiverType.empty() && siblings != methods.end()) {
            if (siblings->second.size() == 1) {
                const BorrowSibling& sibling =
                    siblings->second.front();
                const bool hasSelf =
                    objectIsValue && siblingHasSelf(sibling);
                const ProveResult proven = proveSiblingAt(
                    sibling, receiverPattern, argPatterns);
                if (hasSelf) {
                    recordProvenCallStores(
                        proven.storeEffectsProven &&
                                !visiting.contains(sibling.fn)
                            ? std::optional<std::map<
                                  size_t,
                                  FunctionSignature::StoreEffect>>(
                                  proven.storeEffects)
                            : std::nullopt,
                        methodInputs, methodPlaces, methodPatterns,
                        env,
                        proven.storeClaimSummariesProven &&
                                !visiting.contains(sibling.fn)
                            ? std::optional<std::map<
                                  size_t, FnClaimSummary>>(
                                  proven.storeClaimSummaries)
                            : std::nullopt);
                } else {
                    recordProvenCallStores(
                        proven.storeEffectsProven &&
                                !visiting.contains(sibling.fn)
                            ? std::optional<std::map<
                                  size_t,
                                  FunctionSignature::StoreEffect>>(
                                  proven.storeEffects)
                            : std::nullopt,
                        args, argPlaces, argPatterns, env,
                        proven.storeClaimSummariesProven &&
                                !visiting.contains(sibling.fn)
                            ? std::optional<std::map<
                                  size_t, FnClaimSummary>>(
                                  proven.storeClaimSummaries)
                            : std::nullopt);
                }
                if (proven.fnConflictProven &&
                    !visiting.contains(sibling.fn)) {
                    if (hasSelf) {
                        recordPairProvenCall(
                            proven.fnConflictPairs,
                            proven.fnMutatedPaths, methodInputs,
                            methodPlaces, methodPatterns, env);
                    } else {
                        recordPairProvenCall(
                            proven.fnConflictPairs,
                            proven.fnMutatedPaths, args,
                            argPlaces, argPatterns, env);
                    }
                } else if (hasSelf) {
                    recordPairUnknownCall(methodInputs,
                                          methodPlaces,
                                          methodPatterns, env);
                } else {
                    recordPairUnknownCall(args, argPlaces,
                                          argPatterns, env);
                }
                return siblingTerm(
                    sibling, hasSelf,
                    receiver, args, receiverPattern, argPatterns,
                    &member->typeArgs);
            }
            recordUnknownCallStores(methodInputs, methodPlaces,
                                    methodPatterns, env);
            recordPairUnknownCall(methodInputs, methodPlaces,
                                  methodPatterns, env);
            Provenance joined;
            for (const BorrowSibling& sibling : siblings->second) {
                joined = joinProvenance(
                    joined,
                    mapSiblingSource(
                        sibling,
                        objectIsValue && siblingHasSelf(sibling),
                        receiver, args));
            }
            joined.exprKnown = false;
            return joined;
        }
        if (receiverPattern.has_value() &&
            !receiverPattern->isGeneric) {
            if (const auto* imported =
                    importedMethod(*receiverPattern,
                                   member->member)) {
                const bool hasSelf =
                    objectIsValue &&
                    imported->receiverType.has_value();
                const auto effects =
                    imported->storeEffectsProven
                        ? std::optional<std::map<
                              size_t,
                              FunctionSignature::StoreEffect>>(
                              imported->storeEffects)
                        : std::nullopt;
                if (hasSelf) {
                    recordProvenCallStores(
                        effects, methodInputs, methodPlaces,
                        methodPatterns, env,
                        imported->storeClaimSummariesProven
                            ? std::optional<std::map<
                                  size_t, FnClaimSummary>>(
                                  imported
                                      ->storeClaimSummaries)
                            : std::nullopt);
                } else {
                    recordProvenCallStores(
                        effects, args, argPlaces, argPatterns,
                        env,
                        imported->storeClaimSummariesProven
                            ? std::optional<std::map<
                                  size_t, FnClaimSummary>>(
                                  imported
                                      ->storeClaimSummaries)
                            : std::nullopt);
                }
                if (imported->fnConflictProven) {
                    if (hasSelf) {
                        recordPairProvenCall(
                            imported->fnConflictPairs,
                            imported->fnMutatedPaths,
                            methodInputs, methodPlaces,
                            methodPatterns, env);
                    } else {
                        recordPairProvenCall(
                            imported->fnConflictPairs,
                            imported->fnMutatedPaths, args,
                            argPlaces, argPatterns, env);
                    }
                } else if (hasSelf) {
                    recordPairUnknownCall(methodInputs,
                                          methodPlaces,
                                          methodPatterns, env);
                } else {
                    recordPairUnknownCall(args, argPlaces,
                                          argPatterns, env);
                }
                return importedTerm(
                    *imported, hasSelf,
                    receiver, args, receiverPattern, argPatterns,
                    &member->typeArgs);
            }
        }
        // Builtin container extraction and stores: the
        // element/payload claim summary rides the
        // receiver summary at the element path, rebased
        // to wherever the result spells it, and a store
        // records the stored summary under the receiver
        // place's element path. Without this the export
        // summary of a maker returning a Queue/Vec/Map/
        // Pool (or a span/pop/get extraction inside the
        // defining body) lost the claim, and a second
        // live claim at the importer passed `check` to
        // panic `already taken` at runtime. Only the
        // builtin receiver types take this path; a user
        // method spelled `pop` on another type keeps
        // its own summary above.
        const bool containerReceiver =
            receiverType == "Vec" || receiverType == "Array" ||
            receiverType == "Span" || receiverType == "Queue" ||
            receiverType == "Map" || receiverType == "Set" ||
            receiverType == "Arena" || receiverType == "Pool" ||
            receiverType == "Anchor";
        if (!objectIsValue && containerReceiver &&
            (member->member == "default" ||
             member->member == "new")) {
            Provenance result;
            result.exprKnown = false;
            if (receiverType == "Anchor" && !args.empty()) {
                result = args.front();
                result.claim = prefixedClaimSummary(
                    args.front().claim, "[]");
                result.event = FnClaimSummary{};
                result.eventCounts.clear();
                result.eventKeys.clear();
            }
            return result;
        }
        if (objectIsValue && containerReceiver) {
            const std::string& method = member->member;
            Provenance result = receiver;
            result.event = FnClaimSummary{};
            result.eventCounts.clear();
            result.eventKeys.clear();
            const bool storeMethod =
                method == "push" || method == "try_push" ||
                method == "alloc" || method == "try_alloc" ||
                method == "insert" || method == "replace";
            if (storeMethod && !args.empty()) {
                const Provenance& stored =
                    (method == "insert" ||
                     method == "replace") &&
                            args.size() > 1
                        ? args[1]
                        : args.front();
                // Receiver place path (`holder.fs`,
                // `rows[0]`): the stored claim sits at
                // its element path under the root.
                std::string path;
                const Expr* root = member->object.get();
                std::vector<std::string> parts;
                while (root) {
                    if (const auto* inner =
                            dynamic_cast<const MemberExpr*>(
                                root)) {
                        parts.push_back("." + inner->member);
                        root = inner->object.get();
                    } else if (const auto* index =
                                   dynamic_cast<
                                       const IndexExpr*>(
                                       root)) {
                        parts.push_back("[]");
                        root = index->object.get();
                    } else if (const auto* borrow =
                                   dynamic_cast<
                                       const BorrowExpr*>(
                                       root)) {
                        root = borrow->target.get();
                    } else {
                        break;
                    }
                }
                for (auto it = parts.rbegin();
                     it != parts.rend(); ++it) {
                    path += *it;
                }
                const auto* rootIdent =
                    dynamic_cast<const IdentExpr*>(root);
                Provenance storedAtPlace = stored;
                storedAtPlace.claim = prefixedClaimSummary(
                    stored.claim, path + "[]");
                storedAtPlace.event = FnClaimSummary{};
                storedAtPlace.eventCounts.clear();
                storedAtPlace.eventKeys.clear();
                if (path.empty() && rootIdent &&
                    env.contains(rootIdent->name)) {
                    // Plain local/parameter container: the
                    // claim joins the binding summary
                    // directly, as before.
                    unionClaimSummary(
                        env[rootIdent->name].prov.claim,
                        storedAtPlace.claim);
                }
                // The store effect also travels in the
                // export summary: a push through a
                // parameter container binds the stored
                // closure's sources to that container at
                // the importer (union of the provenance
                // and claim store walks).
                recordStorePlace(member->object.get(),
                                 storedAtPlace, env,
                                 {"[]"});
                recordPairMutationPlace(member->object.get(),
                                        env);
                if (rootIdent &&
                    env.contains(rootIdent->name)) {
                    EnvValue& slot = env[rootIdent->name];
                    for (const auto& [key, count] :
                         stored.eventCounts) {
                        size_t& held = slot.liveClaims[key];
                        held = std::max(held, count);
                        const auto keyFound =
                            stored.eventKeys.find(key);
                        if (keyFound !=
                            stored.eventKeys.end()) {
                            slot.liveClaimKeys[key] =
                                keyFound->second;
                        }
                    }
                    const Frame& frame = currentFrame();
                    if (std::find(
                            frame.paramNames.begin(),
                            frame.paramNames.end(),
                            rootIdent->name) !=
                        frame.paramNames.end()) {
                        noteEscapingClaim(stored);
                    }
                }
                if (method == "insert" &&
                    receiverType == "Map") {
                    result.claim = receiver.claim;
                } else if (method == "replace") {
                    std::optional<size_t> literalIndex;
                    if (!call->args.empty()) {
                        if (const auto* literal =
                                dynamic_cast<
                                    const IntExpr*>(
                                    call->args.front()
                                        .get());
                            literal &&
                            !literal->value.empty() &&
                            std::all_of(
                                literal->value.begin(),
                                literal->value.end(),
                                [](char c) {
                                    return c >= '0' &&
                                        c <= '9';
                                })) {
                            literalIndex =
                                static_cast<size_t>(
                                    std::stoull(
                                        literal->value));
                        }
                    }
                    result.claim = claimSummaryAtElement(
                        receiver.claim, literalIndex);
                } else if (method == "try_push") {
                    result.claim = prefixedClaimSummary(
                        stored.claim, "[]");
                    result.sources = stored.sources;
                    result.staticClaims =
                        stored.staticClaims;
                    result.expr = stored.expr;
                    result.exprKnown = stored.exprKnown;
                    result.unknown = stored.unknown;
                } else {
                    result.claim = FnClaimSummary{};
                    result.sources.clear();
                    result.staticClaims.clear();
                    result.expr = ViewSourceExpr{};
                    result.exprKnown = true;
                    result.unknown = false;
                }
                return result;
            }
            if ((method == "get" || method == "get_mut") &&
                (receiverType == "Arena" ||
                 receiverType == "Pool" ||
                 receiverType == "Anchor")) {
                result.claim =
                    claimSummaryAtPath(receiver.claim, "[]");
                return result;
            }
            if (method == "span" &&
                (receiverType == "Vec" ||
                 receiverType == "Array" ||
                 receiverType == "Span")) {
                result.claim = receiver.claim;
                const std::string root =
                    placeRootName(member->object.get());
                const auto found = env.find(root);
                if (!root.empty() &&
                    found != env.end() &&
                    !found->second.paramIndex
                         .has_value() &&
                    !result.unknown) {
                    result.expr.localPaths[root].insert(
                        placePathOf(
                            member->object.get()));
                }
                return result;
            }
            if (method == "try_span" &&
                (receiverType == "Vec" ||
                 receiverType == "Array" ||
                 receiverType == "Span")) {
                result.claim = prefixedClaimSummary(
                    receiver.claim, "[]");
                return result;
            }
            if (method == "pop" &&
                (receiverType == "Vec" ||
                 receiverType == "Queue")) {
                result.claim = receiver.claim;
                return result;
            }
            if ((method == "get" || method == "get_mut" ||
                 method == "remove") &&
                receiverType == "Map") {
                result.claim = receiver.claim;
                return result;
            }
            if ((method == "try_get" ||
                 method == "try_get_mut") &&
                (receiverType == "Arena" ||
                 receiverType == "Pool")) {
                result.claim = receiver.claim;
                return result;
            }
            if (method == "clone") {
                result.claim = receiver.claim;
                return result;
            }
            if (method == "as_str" &&
                (receiverType == "String" ||
                 receiverType == "Str")) {
                result.claim = FnClaimSummary{};
                return result;
            }
        }
        // Builtin view constructors on text borrow the
        // receiver only.
        if (objectIsValue &&
            ((member->member == "span" ||
              member->member == "try_span" ||
              member->member == "as_str") &&
             (receiverType == "String" ||
              receiverType == "Str"))) {
            Provenance result = receiver;
            result.claim = FnClaimSummary{};
            result.event = FnClaimSummary{};
            result.eventCounts.clear();
            result.eventKeys.clear();
            return result;
        }
        if (member->member == "clone" && objectIsValue) {
            Provenance result = receiver;
            result.event = FnClaimSummary{};
            result.eventCounts.clear();
            result.eventKeys.clear();
            return result;
        }
        // Builtin storing methods store their argument
        // into the receiver place; every other unknown
        // method may store into any `ref mut`
        // fn-container input, recorded conservatively.
        const bool builtinStoring =
            objectIsValue &&
            (receiverType == "Vec" || receiverType == "Set" ||
             receiverType == "Map" || receiverType == "Queue" ||
             receiverType == "Arena" || receiverType == "Pool") &&
            (member->member == "push" ||
             member->member == "try_push" ||
             member->member == "insert" ||
             member->member == "replace" ||
             member->member == "alloc" ||
             member->member == "try_alloc");
        if (builtinStoring) {
            Provenance stored;
            if (member->member == "insert") {
                for (const auto& arg : args) {
                    stored = joinProvenance(stored, arg);
                }
            } else if (member->member == "replace") {
                if (args.size() > 1) {
                    stored = args[1];
                }
            } else if (!args.empty()) {
                stored = args.front();
            }
            recordStorePlace(member->object.get(), stored,
                             env, {"[]"});
            recordPairMutationPlace(member->object.get(), env);
        } else {
            recordUnknownCallStores(methodInputs, methodPlaces,
                                    methodPatterns, env);
            // A mutating builtin receiver changes its
            // owner place; a closure argument may be
            // called by it. Other unknown methods may
            // call/keep and change every input.
            static const std::unordered_set<std::string>
                mutatingBuiltins = {
                    "push", "try_push", "pop", "insert",
                    "remove", "clear", "reset", "alloc",
                    "try_alloc", "replace", "sort",
                    "sort_by", "swap_remove", "truncate",
                    "extend"};
            const bool builtinReceiverType =
                receiverType == "Vec" ||
                receiverType == "Set" ||
                receiverType == "Map" ||
                receiverType == "Queue" ||
                receiverType == "Arena" ||
                receiverType == "Pool" ||
                receiverType == "String" ||
                receiverType == "Span" ||
                receiverType == "Array";
            if (builtinReceiverType &&
                mutatingBuiltins.contains(member->member)) {
                recordPairMutationPlace(member->object.get(),
                                        env);
                for (size_t i = 0; i < args.size(); ++i) {
                    recordPairUse(
                        args[i],
                        i < argPatterns.size()
                            ? argPatterns[i]
                            : std::nullopt);
                }
            } else if (builtinReceiverType) {
                for (size_t i = 0; i < args.size(); ++i) {
                    recordPairUse(
                        args[i],
                        i < argPatterns.size()
                            ? argPatterns[i]
                            : std::nullopt);
                }
            } else {
                recordPairUnknownCall(methodInputs,
                                      methodPlaces,
                                      methodPatterns, env);
            }
        }
        Provenance joined = receiver;
        bool mayClaim =
            summaryHasFnDeepClaim(receiver.claim) ||
            (receiver.claim.unknown &&
             (!receiverPattern.has_value() ||
              patternMayHoldFn(*receiverPattern)));
        for (size_t i = 0; i < args.size(); ++i) {
            joined = joinProvenance(joined, args[i]);
            mayClaim = mayClaim ||
                summaryHasFnDeepClaim(args[i].claim) ||
                (args[i].claim.unknown &&
                 (i >= argPatterns.size() ||
                  !argPatterns[i].has_value() ||
                  patternMayHoldFn(*argPatterns[i])));
        }
        const auto resultPattern =
            inferTypePattern(call, env, selfType);
        joined.claim = !resultPattern.has_value() ||
                patternMayHoldFn(*resultPattern)
            ? unknownClaimSummary()
            : FnClaimSummary{};
        joined.event = mayClaim ? unknownClaimSummary()
                                : FnClaimSummary{};
        joined.eventCounts.clear();
        joined.eventKeys.clear();
        return joined;
    }
    // Calling any other closure-valued expression.
    Provenance callee =
        classify(call->callee.get(), env, returns, selfType);
    {
        std::vector<Provenance> inputs = {callee};
        std::vector<const Expr*> places = {
            call->callee.get()};
        std::vector<std::optional<ResolvedType>> patterns = {
            inferTypePattern(call->callee.get(), env,
                             selfType)};
        for (const auto& arg : call->args) {
            inputs.push_back(
                classify(arg.get(), env, returns, selfType));
            places.push_back(arg.get());
            patterns.push_back(
                inferTypePattern(arg.get(), env, selfType));
        }
        recordPairUnknownCall(inputs, places, patterns, env,
                              1);
    }
    Provenance result = unknownProvenance();
    result.claim = shiftedDownClaimSummary(callee.claim);
    std::vector<FnClaimSummary> argClaims;
    for (const auto& arg : call->args) {
        argClaims.push_back(
            classify(arg.get(), env, returns, selfType)
                .claim);
    }
    eventFromSummary(callee.claim, result, argClaims);
    return result;
}
} // namespace workspace_detail

} // namespace claw::workspace
