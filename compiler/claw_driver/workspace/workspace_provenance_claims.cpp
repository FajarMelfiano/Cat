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


// Deterministic least fixpoint of nested claim
// summaries and claim effects over every sibling
// body in this module, so an exported maker's
// summary travels in its signature exactly as a
// local maker's summary is derived. Siblings are
// visited in identity order; summaries union and
// effects take elementwise maxima, so the result
// does not depend on registry iteration order.
void BodyProvenance::ensureClaimSummaries() {
    if (context.claimSummariesComputed ||
        context.claimSummariesComputing) {
        return;
    }
    context.claimSummariesComputing = true;
    std::vector<BorrowSibling> siblings;
    std::unordered_set<const FnDecl*> seen;
    for (const auto& [name, group] : context.functions) {
        (void)name;
        for (const BorrowSibling& sibling : group) {
            if (sibling.fn && sibling.fn->body &&
                seen.insert(sibling.fn).second) {
                siblings.push_back(sibling);
            }
        }
    }
    for (const auto& [name, group] : context.methods) {
        (void)name;
        for (const BorrowSibling& sibling : group) {
            if (sibling.fn && sibling.fn->body &&
                seen.insert(sibling.fn).second) {
                siblings.push_back(sibling);
            }
        }
    }
    std::sort(siblings.begin(), siblings.end(),
              [](const BorrowSibling& a,
                 const BorrowSibling& b) {
                  if (a.identity != b.identity) {
                      return a.identity < b.identity;
                  }
                  if (a.contractIdentity !=
                      b.contractIdentity) {
                      return a.contractIdentity <
                          b.contractIdentity;
                  }
                  if (a.implType != b.implType) {
                      return a.implType < b.implType;
                  }
                  return a.fn < b.fn;
              });
    for (const BorrowSibling& sibling : siblings) {
        context.claimSummariesByDecl.try_emplace(sibling.fn);
        context.claimEffectsByDecl.try_emplace(sibling.fn);
    }
    for (int pass = 0; pass < 32; ++pass) {
        bool changed = false;
        for (const BorrowSibling& sibling : siblings) {
            BodyProvenance walk(context);
            const ProveResult proven =
                walk.proveSibling(sibling);
            FnClaimSummary& summary =
                context.claimSummariesByDecl[sibling.fn];
            FnClaimSummary merged = summary;
            unionClaimSummary(merged, proven.claim);
            if (!(merged == summary)) {
                summary = merged;
                changed = true;
            }
            ClaimEffectSummary& effects =
                context.claimEffectsByDecl[sibling.fn];
            ClaimEffectSummary mergedEffects = effects;
            mergeClaimEffects(mergedEffects, proven.effects);
            if (!(mergedEffects == effects)) {
                effects = mergedEffects;
                changed = true;
            }
        }
        if (!changed) {
            break;
        }
    }
    context.claimSummariesComputing = false;
    context.claimSummariesComputed = true;
}


void BodyProvenance::mergeClaimEffects(ClaimEffectSummary& into,
                              const ClaimEffectSummary& from) {
    into.unknown = into.unknown || from.unknown;
    for (const auto& [root, liveMax] : from.rootLiveMax) {
        size_t& stored = into.rootLiveMax[root];
        stored = std::max(stored, liveMax);
    }
    for (const auto& [dep, liveMax] : from.paramLiveMax) {
        size_t& stored = into.paramLiveMax[dep];
        stored = std::max(stored, liveMax);
    }
    for (const auto& [dep, argLists] : from.paramArgs) {
        auto& stored = into.paramArgs[dep];
        for (const auto& argList : argLists) {
            bool found = false;
            for (const auto& existing : stored) {
                if (existing.size() == argList.size() &&
                    std::equal(existing.begin(),
                               existing.end(),
                               argList.begin())) {
                    found = true;
                    break;
                }
            }
            if (!found) {
                stored.push_back(argList);
            }
        }
    }
    into.livePairs.insert(from.livePairs.begin(),
                          from.livePairs.end());
    for (const auto& effect : from.dispatches) {
        EffectKey key;
        key.kind = EffectKey::Kind::Dispatch;
        key.dispatch = effect;
        const std::string encoded = key.encode();
        bool found = false;
        for (auto& existing : into.dispatches) {
            EffectKey existingKey;
            existingKey.kind = EffectKey::Kind::Dispatch;
            existingKey.dispatch = existing;
            if (existingKey.encode() == encoded) {
                existing.liveMax = std::max(
                    existing.liveMax, effect.liveMax);
                found = true;
                break;
            }
        }
        if (!found) {
            into.dispatches.push_back(effect);
        }
    }
    std::sort(into.dispatches.begin(), into.dispatches.end(),
              [](const ClaimEffectSummary::DispatchEffect& a,
                 const ClaimEffectSummary::DispatchEffect& b) {
                  EffectKey ka;
                  ka.kind = EffectKey::Kind::Dispatch;
                  ka.dispatch = a;
                  EffectKey kb;
                  kb.kind = EffectKey::Kind::Dispatch;
                  kb.dispatch = b;
                  return ka.encode() < kb.encode();
              });
}


BodyProvenance::ProveResult BodyProvenance::proveExported(const FnDecl& fn,
                          const std::string& selfType,
                          const FunctionSignature& signature) {
    Frame frame;
    frame.typeParams = signature.typeParams;
    frame.bounds = signature.bounds;
    frame.selfType = selfType;
    if (signature.receiverType.has_value()) {
        frame.selfPattern =
            stripPatternView(*signature.receiverType);
    }
    return prove(fn, frame, signature.paramTypes);
}


BodyProvenance::ProveResult BodyProvenance::proveSibling(const BorrowSibling& sibling) {
    Frame frame;
    frame.typeParams = sibling.typeParams;
    frame.bounds = sibling.bounds;
    frame.selfType = sibling.implType;
    if (sibling.receiverPattern.has_value()) {
        frame.selfPattern =
            stripPatternView(*sibling.receiverPattern);
    }
    return prove(*sibling.fn, frame, sibling.paramPatterns);
}


// A sibling generic forwarded at a concrete
// instantiation (`helper` calling `run_arm(h)` with
// `h: Holder`): re-prove its body with the type
// parameters bound from the call's actual patterns,
// so the bound dispatch inside resolves to the
// admitted implementation exactly as sema
// re-evaluates the forwarded equation. Proving
// only the generic body left the dispatch store
// unrecorded in the exported summary, and an
// imported maker/helper pair let `go` read the
// stale buffer / a claimer panic beside a live
// handle (integrasi43 audit). Bindings that stay
// generic keep the bound, remapped to the caller's
// parameter name.
BodyProvenance::ProveResult BodyProvenance::proveSiblingAt(
    const BorrowSibling& sibling,
    const std::optional<ResolvedType>& receiverPattern,
    const std::vector<std::optional<ResolvedType>>&
        argPatterns) {
    if (sibling.typeParams.empty()) {
        return proveSibling(sibling);
    }
    std::unordered_map<std::string, ResolvedType>
        bindings;
    const std::function<void(const ResolvedType&,
                             const ResolvedType&)>
        unify = [&](const ResolvedType& pattern,
                    const ResolvedType& actual) {
            if (pattern.isGeneric &&
                std::find(sibling.typeParams.begin(),
                          sibling.typeParams.end(),
                          pattern.name) !=
                    sibling.typeParams.end()) {
                bindings.try_emplace(
                    pattern.name, stripPatternView(actual));
                return;
            }
            const size_t count = std::min(
                pattern.params.size(), actual.params.size());
            for (size_t i = 0; i < count; ++i) {
                unify(pattern.params[i], actual.params[i]);
            }
        };
    if (sibling.receiverPattern.has_value() &&
        receiverPattern.has_value()) {
        unify(*sibling.receiverPattern, *receiverPattern);
    }
    for (size_t i = 0;
         i < sibling.paramPatterns.size() &&
         i < argPatterns.size();
         ++i) {
        if (argPatterns[i].has_value()) {
            unify(sibling.paramPatterns[i],
                  *argPatterns[i]);
        }
    }
    if (bindings.empty()) {
        return proveSibling(sibling);
    }
    Frame frame;
    for (const std::string& param : sibling.typeParams) {
        const auto found = bindings.find(param);
        if (found == bindings.end()) {
            frame.typeParams.push_back(param);
        } else if (found->second.isGeneric) {
            frame.typeParams.push_back(found->second.name);
        }
    }
    for (BoundInfo bound : sibling.bounds) {
        const auto found = bindings.find(bound.param);
        if (found != bindings.end()) {
            if (!found->second.isGeneric) {
                continue;
            }
            bound.param = found->second.name;
        }
        for (ResolvedType& arg : bound.contractArgs) {
            arg = substituteType(arg, bindings);
        }
        frame.bounds.push_back(std::move(bound));
    }
    frame.selfType = sibling.implType;
    if (sibling.receiverPattern.has_value()) {
        frame.selfPattern = stripPatternView(
            substituteType(*sibling.receiverPattern,
                           bindings));
        if (!frame.selfPattern->isGeneric) {
            frame.selfType = frame.selfPattern->name;
        }
    }
    std::vector<ResolvedType> patterns;
    for (const ResolvedType& pattern :
         sibling.paramPatterns) {
        patterns.push_back(
            substituteType(pattern, bindings));
    }
    return prove(*sibling.fn, frame, patterns);
}


FnClaimSummary BodyProvenance::siblingClaimSummary(
    const BorrowSibling& sibling) const {
    if (!context.claimSummariesComputed &&
        !context.claimSummariesComputing) {
        const_cast<BodyProvenance*>(this)
            ->ensureClaimSummaries();
    }
    const auto found =
        context.claimSummariesByDecl.find(sibling.fn);
    return found != context.claimSummariesByDecl.end()
        ? found->second
        : FnClaimSummary{};
}


ClaimEffectSummary BodyProvenance::siblingClaimEffects(
    const BorrowSibling& sibling) const {
    if (!context.claimSummariesComputed &&
        !context.claimSummariesComputing) {
        const_cast<BodyProvenance*>(this)
            ->ensureClaimSummaries();
    }
    const auto found =
        context.claimEffectsByDecl.find(sibling.fn);
    return found != context.claimEffectsByDecl.end()
        ? found->second
        : ClaimEffectSummary{};
}


// The claim obtaining a value with this summary
// makes when called once, as event counts: concrete
// roots, symbolic input claims, dispatch terms.
void BodyProvenance::eventFromSummary(
    const FnClaimSummary& summary, Provenance& prov,
    const std::vector<FnClaimSummary>& inputs ) {
    prov.event = FnClaimSummary{};
    if (summary.unknown) {
        prov.event = unknownClaimSummary();
        return;
    }
    if (const auto pathIt = summary.claims.find("");
        pathIt != summary.claims.end()) {
        if (const auto depthIt = pathIt->second.find(1);
            depthIt != pathIt->second.end() &&
            !depthIt->second.empty()) {
            prov.event.claims[""][1] = depthIt->second;
            for (const std::string& root : depthIt->second) {
                EffectKey key;
                key.kind = EffectKey::Kind::Root;
                key.root = root;
                addEventCount(prov, key, 1);
            }
        }
    }
    if (const auto pathIt = summary.paramDeps.find("");
        pathIt != summary.paramDeps.end()) {
        for (const size_t depDepth : {size_t{0}, size_t{1}}) {
            const auto found = pathIt->second.find(depDepth);
            if (found == pathIt->second.end()) {
                continue;
            }
            for (auto dep : found->second) {
                if (depDepth == 0 &&
                    !dep.placeholderId.empty() &&
                    dep.args.empty() && dep.delta == 0) {
                    dep.identityPlaceholder = false;
                    dep.args = inputs;
                }
                prov.event.paramDeps[""][1].insert(dep);
                EffectKey key;
                key.kind = EffectKey::Kind::Param;
                key.dep = {dep.path, dep.input,
                           dep.delta + 1};
                key.args = dep.args;
                key.argsRecorded = dep.delta + 1 >= 1;
                addEventCount(prov, key, 1);
            }
        }
    }
    if (const auto pathIt = summary.callDeps.find("");
        pathIt != summary.callDeps.end()) {
        std::set<FnClaimSummary::ClaimDep> deps;
        for (const size_t depDepth : {size_t{0}, size_t{1}}) {
            if (const auto found =
                    pathIt->second.find(depDepth);
                found != pathIt->second.end()) {
                deps.insert(found->second.begin(),
                            found->second.end());
            }
        }
        if (!deps.empty()) {
            const FnClaimSummary composed =
                applyClaimCallDeps(deps, inputs);
            if (composed.unknown) {
                prov.event.unknown = true;
            }
            unionClaimSummary(prov.event, composed);
            if (const auto composedIt =
                    composed.claims.find("");
                composedIt != composed.claims.end()) {
                if (const auto depthIt =
                        composedIt->second.find(1);
                    depthIt != composedIt->second.end()) {
                    for (const std::string& root :
                         depthIt->second) {
                        EffectKey key;
                        key.kind = EffectKey::Kind::Root;
                        key.root = root;
                        addEventCount(prov, key, 1);
                    }
                }
            }
            if (const auto composedIt =
                    composed.paramDeps.find("");
                composedIt != composed.paramDeps.end()) {
                if (const auto depthIt =
                        composedIt->second.find(1);
                    depthIt != composedIt->second.end()) {
                    for (const auto& dep :
                         depthIt->second) {
                        EffectKey key;
                        key.kind =
                            EffectKey::Kind::Param;
                        key.dep = {dep.path, dep.input,
                                   dep.delta + 1};
                        addEventCount(prov, key, 1);
                    }
                }
            }
        }
    }
    for (auto term : summary.dispatches) {
        if (term.onlyDepth == 0 || term.onlyDepth == 1) {
            term.onlyDepth = 1;
            // This call is the dispatch result's
            // invocation: record its arguments so
            // the importer's resolution composes
            // the returned value's call
            // dependencies with them. The callee
            // place was already extracted, so the
            // term's value path is spent.
            term.path.clear();
            if (!term.callArgs.has_value()) {
                term.callArgs = inputs;
            }
            prov.event.dispatches.push_back(term);
            EffectKey key;
            key.kind = EffectKey::Kind::Dispatch;
            key.dispatch.term = term;
            key.dispatch.depth = 1;
            key.dispatch.liveMax = 1;
            addEventCount(prov, key, 1);
        }
    }
}


// The claim a call with these effects makes, applied
// to the actual input summaries: concrete roots,
// input claims resolved to roots or symbolic deps,
// and dispatch effects, each with its live maximum.
void BodyProvenance::eventFromEffects(const ClaimEffectSummary& effects,
                      const std::vector<Provenance>& inputs,
                      const std::unordered_map<
                          std::string, ResolvedType>& bindings,
                      Provenance& prov) const {
    prov.event = FnClaimSummary{};
    if (effects.unknown) {
        prov.event = unknownClaimSummary();
        return;
    }
    for (const auto& [root, liveMax] : effects.rootLiveMax) {
        prov.event.claims[""][1].insert(root);
        EffectKey key;
        key.kind = EffectKey::Kind::Root;
        key.root = root;
        addEventCount(prov, key, liveMax);
    }
    for (const auto& [dep, liveMax] : effects.paramLiveMax) {
        const auto& [path, input, delta] = dep;
        if (input >= inputs.size()) {
            prov.event.unknown = true;
            continue;
        }
        const FnClaimSummary place =
            claimSummaryAtPath(inputs[input].claim, path);
        if (place.unknown) {
            prov.event.unknown = true;
        }
        bool resolvedAny = false;
        if (const auto pathIt = place.claims.find("");
            pathIt != place.claims.end()) {
            if (const auto depthIt = pathIt->second.find(
                    static_cast<size_t>(delta));
                depthIt != pathIt->second.end()) {
                for (const std::string& root : depthIt->second) {
                    resolvedAny = true;
                    prov.event.claims[""][1].insert(root);
                    EffectKey key;
                    key.kind = EffectKey::Kind::Root;
                    key.root = root;
                    addEventCount(prov, key, liveMax);
                }
            }
        }
        if (const auto pathIt = place.paramDeps.find("");
            pathIt != place.paramDeps.end()) {
            for (const size_t depDepth :
                 {size_t{0}, static_cast<size_t>(delta)}) {
                const auto found = pathIt->second.find(depDepth);
                if (found == pathIt->second.end()) {
                    continue;
                }
                for (auto innerDep : found->second) {
                    resolvedAny = true;
                    const std::string innerPath =
                        innerDep.path;
                    const size_t inner = innerDep.input;
                    const int innerDelta = innerDep.delta;
                    innerDep.delta =
                        delta + innerDelta - 1;
                    EffectKey key;
                    key.kind = EffectKey::Kind::Param;
                    key.dep = {innerPath, inner,
                               delta + innerDelta};
                    if (innerDep.args.empty() &&
                        innerDep.identityPlaceholder) {
                        // The input is a parameter seed
                        // itself (`call_with2(g, f)`
                        // forwarding to
                        // `call_with(g, f)`, or a method
                        // forwarding its dispatch
                        // parameter, whose seed index is
                        // shifted by `self`): invoking
                        // it with the recorded
                        // arguments is invoking the
                        // seed with them, substituted
                        // into this namespace, whatever
                        // index the seed carries here.
                        // Dropping them exported a
                        // dispatch invoked with nothing.
                        const auto argsIt =
                            effects.paramArgs.find(dep);
                        if (argsIt !=
                                effects.paramArgs.end() &&
                            !argsIt->second.empty()) {
                            std::vector<FnClaimSummary>
                                inputSummaries;
                            for (const Provenance& inputProv :
                                 inputs) {
                                inputSummaries.push_back(
                                    inputProv.claim);
                            }
                            for (const FnClaimSummary& arg :
                                 argsIt->second.front()) {
                                innerDep.args.push_back(
                                    applyClaimSummary(
                                        arg, inputSummaries,
                                        &bindings));
                            }
                            key.args = innerDep.args;
                            key.argsRecorded = true;
                        }
                    }
                    prov.event.paramDeps[""][1].insert(
                        std::move(innerDep));
                    addEventCount(prov, key, liveMax);
                }
            }
        }
        if (const auto pathIt = place.callDeps.find("");
            pathIt != place.callDeps.end()) {
            // The input value claims through its own
            // call arguments (`call_with(g, f)`
            // invoking the dispatch input with the
            // claiming input): compose with the
            // invocation arguments recorded on the
            // effect dependency, substituted with
            // the actual inputs.
            std::set<FnClaimSummary::ClaimDep> deps;
            for (const size_t depDepth :
                 {size_t{0}, static_cast<size_t>(delta)}) {
                if (const auto found =
                        pathIt->second.find(depDepth);
                    found != pathIt->second.end()) {
                    deps.insert(found->second.begin(),
                                found->second.end());
                }
            }
            const auto argsIt = effects.paramArgs.find(dep);
            if (!deps.empty() &&
                argsIt != effects.paramArgs.end()) {
                std::vector<FnClaimSummary> inputSummaries;
                for (const Provenance& inputProv : inputs) {
                    inputSummaries.push_back(
                        inputProv.claim);
                }
                for (const auto& argList : argsIt->second) {
                    std::vector<FnClaimSummary>
                        invocationArgs;
                    for (const FnClaimSummary& arg :
                         argList) {
                        invocationArgs.push_back(
                            applyClaimSummary(
                                arg, inputSummaries,
                                &bindings));
                    }
                    const FnClaimSummary composed =
                        applyClaimCallDeps(
                            deps, invocationArgs);
                    if (composed.unknown) {
                        prov.event.unknown = true;
                    }
                    resolvedAny = true;
                    unionClaimSummary(prov.event, composed);
                    if (const auto composedIt =
                            composed.claims.find("");
                        composedIt !=
                        composed.claims.end()) {
                        if (const auto depthIt =
                                composedIt->second.find(1);
                            depthIt !=
                            composedIt->second.end()) {
                            for (const std::string& root :
                                 depthIt->second) {
                                EffectKey key;
                                key.kind =
                                    EffectKey::Kind::Root;
                                key.root = root;
                                addEventCount(prov, key,
                                              liveMax);
                            }
                        }
                    }
                    if (const auto composedIt =
                            composed.paramDeps.find("");
                        composedIt !=
                        composed.paramDeps.end()) {
                        if (const auto depthIt =
                                composedIt->second.find(1);
                            depthIt !=
                            composedIt->second.end()) {
                            for (const auto& innerDep :
                                 depthIt->second) {
                                EffectKey key;
                                key.kind =
                                    EffectKey::Kind::Param;
                                key.dep = {innerDep.path,
                                           innerDep.input,
                                           innerDep.delta +
                                               1};
                                key.args = innerDep.args;
                                key.argsRecorded = true;
                                addEventCount(prov, key,
                                              liveMax);
                            }
                        }
                    }
                    for (const auto& term :
                         composed.dispatches) {
                        EffectKey key;
                        key.kind =
                            EffectKey::Kind::Dispatch;
                        key.dispatch.term = term;
                        key.dispatch.depth = 1;
                        key.dispatch.liveMax = liveMax;
                        addEventCount(prov, key, liveMax);
                    }
                }
            }
        }
        for (auto term : place.dispatches) {
            if (!term.path.empty()) {
                continue;
            }
            if (term.onlyDepth == 0 ||
                term.onlyDepth ==
                    static_cast<size_t>(delta)) {
                resolvedAny = true;
                term.onlyDepth = 1;
                term.depthDelta += 1 - delta;
                term.path.clear();
                if (!term.callArgs.has_value()) {
                    const auto argsIt =
                        effects.paramArgs.find(dep);
                    if (argsIt != effects.paramArgs.end() &&
                        !argsIt->second.empty()) {
                        std::vector<FnClaimSummary>
                            inputSummaries;
                        for (const Provenance& inputProv :
                             inputs) {
                            inputSummaries.push_back(
                                inputProv.claim);
                        }
                        std::vector<FnClaimSummary>
                            invocationArgs;
                        for (const FnClaimSummary& arg :
                             argsIt->second.front()) {
                            invocationArgs.push_back(
                                applyClaimSummary(
                                    arg, inputSummaries,
                                    &bindings));
                        }
                        term.callArgs =
                            std::move(invocationArgs);
                    }
                }
                prov.event.dispatches.push_back(term);
                EffectKey key;
                key.kind = EffectKey::Kind::Dispatch;
                key.dispatch.term = term;
                key.dispatch.depth = 1;
                key.dispatch.liveMax = liveMax;
                addEventCount(prov, key, liveMax);
            }
        }
        if (!resolvedAny && place.hasClaims()) {
            prov.event.unknown = true;
        }
    }
    std::vector<FnClaimSummary> inputSummaries;
    for (const Provenance& input : inputs) {
        inputSummaries.push_back(input.claim);
    }
    for (const auto& effect : effects.dispatches) {
        auto term = effect.term;
        for (FnClaimSummary& input : term.inputs) {
            input = applyClaimSummary(input, inputSummaries,
                                      &bindings);
        }
        term.receiverType =
            substituteType(term.receiverType, bindings);
        for (ResolvedType& arg : term.contractArgs) {
            arg = substituteType(arg, bindings);
        }
        EffectKey key;
        key.kind = EffectKey::Kind::Dispatch;
        key.dispatch.term = term;
        key.dispatch.depth = effect.depth;
        key.dispatch.liveMax = effect.liveMax;
        addEventCount(prov, key, effect.liveMax);
        if (effect.depth == 0) {
            // The immediate claim obtaining the
            // dispatch result.
            term.path.clear();
            term.onlyDepth = 1;
            term.depthDelta = 0;
            term.effect = true;
            prov.event.dispatches.push_back(std::move(term));
        }
    }
    // Simultaneity pairs resolve against the actual
    // inputs exactly as the maxima above do: a held
    // input key (depth delta 0) names the claim
    // obtaining that argument value, an input claim
    // names its roots/dependencies/dispatches, and
    // two distinct callee keys resolving to one key
    // here are two simultaneous claims of it.
    const auto resolveKey =
        [&](const ClaimEffectSummary::Key& summaryKey) {
            std::vector<EffectKey> resolved;
            if (summaryKey.kind ==
                ClaimEffectSummary::Key::Kind::Root) {
                EffectKey key;
                key.kind = EffectKey::Kind::Root;
                key.root = summaryKey.root;
                resolved.push_back(key);
                return resolved;
            }
            if (summaryKey.kind ==
                ClaimEffectSummary::Key::Kind::Dispatch) {
                auto term = summaryKey.dispatch.term;
                for (FnClaimSummary& input : term.inputs) {
                    input = applyClaimSummary(
                        input, inputSummaries, &bindings);
                }
                term.receiverType = substituteType(
                    term.receiverType, bindings);
                for (ResolvedType& arg :
                     term.contractArgs) {
                    arg = substituteType(arg, bindings);
                }
                EffectKey key;
                key.kind = EffectKey::Kind::Dispatch;
                key.dispatch.term = term;
                key.dispatch.depth =
                    summaryKey.dispatch.depth;
                key.dispatch.liveMax = 1;
                resolved.push_back(key);
                return resolved;
            }
            const auto& [path, input, delta] =
                summaryKey.dep;
            if (input >= inputs.size() || delta < 0) {
                return resolved;
            }
            if (delta == 0) {
                for (const auto& [encoded, key] :
                     inputs[input].eventKeys) {
                    (void)encoded;
                    resolved.push_back(key);
                }
                return resolved;
            }
            const FnClaimSummary place =
                claimSummaryAtPath(inputs[input].claim,
                                   path);
            if (place.unknown) {
                return resolved;
            }
            if (const auto pathIt = place.claims.find("");
                pathIt != place.claims.end()) {
                if (const auto depthIt =
                        pathIt->second.find(
                            static_cast<size_t>(delta));
                    depthIt != pathIt->second.end()) {
                    for (const std::string& root :
                         depthIt->second) {
                        EffectKey key;
                        key.kind = EffectKey::Kind::Root;
                        key.root = root;
                        resolved.push_back(key);
                    }
                }
            }
            if (const auto pathIt =
                    place.paramDeps.find("");
                pathIt != place.paramDeps.end()) {
                for (const size_t depDepth :
                     {size_t{0},
                      static_cast<size_t>(delta)}) {
                    const auto found =
                        pathIt->second.find(depDepth);
                    if (found == pathIt->second.end()) {
                        continue;
                    }
                    for (const auto& innerDep :
                         found->second) {
                        EffectKey key;
                        key.kind = EffectKey::Kind::Param;
                        key.dep = {innerDep.path,
                                   innerDep.input,
                                   delta + innerDep.delta};
                        resolved.push_back(key);
                    }
                }
            }
            for (auto term : place.dispatches) {
                if (!term.path.empty() ||
                    !term.resultPath.empty()) {
                    continue;
                }
                if (term.onlyDepth == 0 ||
                    term.onlyDepth ==
                        static_cast<size_t>(delta)) {
                    term.onlyDepth = 1;
                    term.depthDelta += 1 - delta;
                    EffectKey key;
                    key.kind = EffectKey::Kind::Dispatch;
                    key.dispatch.term = term;
                    key.dispatch.depth = 1;
                    key.dispatch.liveMax = 1;
                    resolved.push_back(key);
                }
            }
            return resolved;
        };
    for (const auto& [left, right] : effects.livePairs) {
        for (const EffectKey& a : resolveKey(left)) {
            for (const EffectKey& b : resolveKey(right)) {
                if (a.encode() == b.encode()) {
                    addEventCount(prov, a, 2);
                } else if (b.encode() < a.encode()) {
                    prov.eventPairs.insert({b, a});
                } else {
                    prov.eventPairs.insert({a, b});
                }
            }
        }
    }
}


// Record one claim event in the current body: the
// candidate live maximum is what the environment
// already holds live plus this event's multiplicity.
void BodyProvenance::recordClaimEvent(const Provenance& prov,
                      const ProvenanceEnv& env) {
    if (suppressEffects > 0) {
        if (!closureClaimSinks.empty() &&
            closureClaimSinks.back().level ==
                suppressEffects) {
            const auto pathIt = prov.event.claims.find("");
            if (pathIt != prov.event.claims.end()) {
                const auto depthIt = pathIt->second.find(1);
                if (depthIt != pathIt->second.end()) {
                    closureClaimSinks.back().roots.insert(
                        depthIt->second.begin(),
                        depthIt->second.end());
                }
            }
        }
        return;
    }
    if (effectStack.empty()) {
        return;
    }
    EffectTracker& tracker = effectStack.back();
    if (prov.event.unknown) {
        tracker.effects.unknown = true;
        return;
    }
    // Pairs a callee already proved ride along even
    // when this call itself claims nothing (two
    // held handles used together inside it).
    for (const auto& [left, right] : prov.eventPairs) {
        addLivePair(tracker.effects.livePairs, left, right);
    }
    if (prov.eventCounts.empty()) {
        return;
    }
    std::map<std::string, size_t> live =
        tracker.escapingLive;
    std::map<std::string, EffectKey> liveKeys =
        tracker.escapingKeys;
    for (const auto& [name, value] : env) {
        // A binding never read, or read for the last
        // time before this statement, holds nothing
        // live here: a sequential claim after its
        // last use compiles and panics by the
        // take-once contract, exactly as in one body.
        const auto lastUse = lastUseOrdinals.find(name);
        if (lastUse == lastUseOrdinals.end() ||
            lastUse->second < currentOrdinal) {
            continue;
        }
        for (const auto& [key, count] : value.liveClaims) {
            live[key] += count;
            const auto found = value.liveClaimKeys.find(key);
            if (found != value.liveClaimKeys.end()) {
                liveKeys[key] = found->second;
            }
        }
    }
    for (const auto& [encoded, count] : prov.eventCounts) {
        const auto keyIt = prov.eventKeys.find(encoded);
        if (keyIt == prov.eventKeys.end()) {
            continue;
        }
        const EffectKey& key = keyIt->second;
        const size_t candidate = live[encoded] + count;
        // A held input claim (depth delta 0) is not
        // a claim event: carrying the handle into a
        // tuple/shape claims nothing new, and
        // counting it beside the parameter's own
        // live entry would name one handle twice.
        // Its simultaneity with a real claim is the
        // pair below.
        const bool heldKey =
            key.kind == EffectKey::Kind::Param &&
            std::get<2>(key.dep) == 0;
        if (heldKey) {
            // pairs only, recorded below
        } else if (key.kind == EffectKey::Kind::Root) {
            size_t& stored =
                tracker.effects.rootLiveMax[key.root];
            stored = std::max(stored, candidate);
        } else if (key.kind == EffectKey::Kind::Param) {
            size_t& stored =
                tracker.effects.paramLiveMax[key.dep];
            stored = std::max(stored, candidate);
            if (key.argsRecorded) {
                auto& argLists =
                    tracker.effects.paramArgs[key.dep];
                bool found = false;
                for (const auto& existing : argLists) {
                    if (existing.size() ==
                            key.args.size() &&
                        std::equal(existing.begin(),
                                   existing.end(),
                                   key.args.begin())) {
                        found = true;
                        break;
                    }
                }
                if (!found) {
                    argLists.push_back(key.args);
                }
            }
        } else {
            bool found = false;
            for (auto& effect : tracker.effects.dispatches) {
                EffectKey existing;
                existing.kind = EffectKey::Kind::Dispatch;
                existing.dispatch = effect;
                if (existing.encode() == encoded) {
                    effect.liveMax =
                        std::max(effect.liveMax, candidate);
                    found = true;
                }
            }
            if (!found) {
                auto effect = key.dispatch;
                effect.liveMax = candidate;
                tracker.effects.dispatches.push_back(
                    std::move(effect));
            }
        }
        // Simultaneity the per-key maximum cannot
        // name: this claim beside every other claim
        // already live (a held handle parameter, an
        // earlier claim result, an escaped store)
        // and beside the other claims this same
        // value makes. The importer resolves both
        // keys and rejects only when they name one
        // root, so a different pool stays legal.
        for (const auto& [liveEncoded, liveKey] : liveKeys) {
            if (liveEncoded != encoded &&
                live[liveEncoded] >= 1) {
                addLivePair(tracker.effects.livePairs, key,
                            liveKey);
            }
        }
        for (const auto& [otherEncoded, otherKey] :
             prov.eventKeys) {
            if (otherEncoded != encoded) {
                addLivePair(tracker.effects.livePairs, key,
                            otherKey);
            }
        }
    }
}


void BodyProvenance::noteEscapingClaim(const Provenance& prov) {
    if (effectStack.empty() || suppressEffects > 0) {
        return;
    }
    EffectTracker& tracker = effectStack.back();
    for (const auto& [encoded, count] : prov.eventCounts) {
        size_t& stored = tracker.escapingLive[encoded];
        stored = std::max(stored, count);
        const auto found = prov.eventKeys.find(encoded);
        if (found != prov.eventKeys.end()) {
            tracker.escapingKeys[encoded] = found->second;
        }
    }
}
} // namespace workspace_detail

} // namespace claw::workspace
