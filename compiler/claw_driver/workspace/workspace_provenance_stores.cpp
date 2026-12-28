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


std::optional<ResolvedType> BodyProvenance::dispatchReturnPattern(
    const BoundInfo& bound, const BorrowContract& contract,
    const std::string& methodName,
    const ResolvedType& receiverPattern) const {
    const auto methodIt = contract.methods.find(methodName);
    if (methodIt == contract.methods.end()) {
        return std::nullopt;
    }
    std::unordered_map<std::string, ResolvedType> bindings;
    bindings["Self"] = stripPatternView(receiverPattern);
    for (size_t i = 0;
         i < contract.typeParams.size() &&
         i < bound.contractArgs.size();
         ++i) {
        bindings[contract.typeParams[i]] = bound.contractArgs[i];
    }
    return substituteType(methodIt->second.returnPattern, bindings);
}


void BodyProvenance::mergeEnv(ProvenanceEnv& base,
                     const ProvenanceEnv& branch) {
    for (const auto& [name, value] : branch) {
        const auto found = base.find(name);
        if (found == base.end()) {
            base[name] = value;
        } else {
            found->second.prov =
                joinProvenance(found->second.prov, value.prov);
            for (const auto& [key, count] : value.liveClaims) {
                size_t& stored = found->second.liveClaims[key];
                stored = std::max(stored, count);
                const auto keyFound =
                    value.liveClaimKeys.find(key);
                if (keyFound != value.liveClaimKeys.end()) {
                    found->second.liveClaimKeys[key] =
                        keyFound->second;
                }
            }
            const bool samePattern =
                found->second.typePattern.has_value() &&
                value.typePattern.has_value() &&
                sameType(*found->second.typePattern,
                         *value.typePattern);
            if (!samePattern) {
                setEnvPattern(found->second, std::nullopt);
            }
        }
    }
}



// True when a value of this pattern may carry implicit
// provenance, expanding nominal shape fields through
// the walk registry (a `Holder` whose field is `fn`
// carries its closure's capture sources).
bool BodyProvenance::patternMayCarry(const ResolvedType& pattern) const {
    std::unordered_set<std::string> active;
    return patternMayCarryInner(pattern, active);
}


bool BodyProvenance::patternMayCarryInner(
    const ResolvedType& pattern,
    std::unordered_set<std::string>& active) const {
    if (patternCarriesBorrow(pattern)) {
        return true;
    }
    const BorrowShapeInfo* shape = nullptr;
    if (!pattern.nominalIdentity.empty()) {
        const auto found =
            context.shapes.find(pattern.nominalIdentity);
        if (found != context.shapes.end()) {
            shape = &found->second;
        }
    }
    if (!shape) {
        const auto found = context.shapes.find(pattern.name);
        if (found != context.shapes.end()) {
            shape = &found->second;
        }
    }
    if (!shape) {
        return false;
    }
    const std::string key = pattern.nominalIdentity.empty()
        ? pattern.name
        : pattern.nominalIdentity;
    if (!active.insert(key).second) {
        return false;
    }
    const auto bindings =
        buildTypeBindings(shape->typeParams, pattern.params);
    for (const auto& [name, field] : shape->fields) {
        (void)name;
        if (patternMayCarryInner(
                substituteType(field, bindings), active)) {
            active.erase(key);
            return true;
        }
    }
    active.erase(key);
    return false;
}


// Root binding name of a place expression, stripping
// member/index/borrow projections. Empty when the
// place is not rooted at a name.
std::string BodyProvenance::placeRootName(const Expr* expr) {
    while (expr) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(expr)) {
            expr = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(expr)) {
            expr = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(expr)) {
            expr = borrow->target.get();
        } else if (const auto* ident =
                       dynamic_cast<const IdentExpr*>(expr)) {
            return ident->name;
        } else {
            return {};
        }
    }
    return {};
}



// Records one store of `value` into the place `target`
// for the export summary: a parameter place becomes a
// store effect, a local place joins the value's
// provenance into the local binding (so returning the
// local container carries it), a static place or an
// unproven value makes the effects unproven and the
// caller falls back to the conservative guard set.
// Semantic analysis of the defining module rejects the
// static store itself with CAT0202; the export walk
// only has to stay sound, never to diagnose.
void BodyProvenance::recordStorePlace(
    const Expr* target, const Provenance& rawValue,
    ProvenanceEnv& env,
    const std::vector<std::string>& slotSuffix ) {
    Provenance value = rawValue;
    const std::string root = placeRootName(target);
    if (root.empty()) {
        currentStoreUnknown = true;
        return;
    }
    if (statics.contains(root) && !env.contains(root)) {
        currentStoreUnknown = true;
        return;
    }
    const auto found = env.find(root);
    if (found == env.end()) {
        currentStoreUnknown = true;
        return;
    }
    if (value.unknown) {
        currentStoreUnknown = true;
    }
    {
        // Self/local provenance relative to the target
        // root, mirroring the sema recorder: borrowing
        // the target local itself becomes a self-path,
        // borrowing inside the stored value prefixes
        // the store slot, borrowing any other local
        // escapes a parameter store (unproven here;
        // sema reports it in the defining module).
        std::vector<std::string> targetPath;
        for (const Expr* place = target; place;) {
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(place)) {
                targetPath.insert(targetPath.begin(),
                                  member->member);
                place = member->object.get();
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(
                               place)) {
                targetPath.insert(targetPath.begin(),
                                  "[]");
                place = index->object.get();
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(
                               place)) {
                place = borrow->target.get();
            } else {
                break;
            }
        }
        std::set<std::vector<std::string>> selfPaths;
        for (const auto& path : value.expr.selfPaths) {
            std::vector<std::string> prefixed =
                targetPath;
            prefixed.insert(prefixed.end(),
                            slotSuffix.begin(),
                            slotSuffix.end());
            prefixed.insert(prefixed.end(), path.begin(),
                            path.end());
            selfPaths.insert(std::move(prefixed));
        }
        const auto own =
            value.expr.localPaths.find(root);
        if (own != value.expr.localPaths.end()) {
            selfPaths.insert(own->second.begin(),
                             own->second.end());
            value.expr.localPaths.erase(own);
        }
        value.expr.selfPaths = std::move(selfPaths);
        if (!value.expr.localPaths.empty() &&
            found->second.paramIndex.has_value()) {
            currentStoreUnknown = true;
        }
    }
    if (found->second.paramIndex.has_value()) {
        // Storing through a parameter place escapes
        // the frame.
        recordPairEscape(value, found->second.typePattern);
        auto& effect =
            currentStoreEffects[*found->second.paramIndex];
        effect.sources.insert(value.sources.begin(),
                              value.sources.end());
        for (const auto& [source, paths] :
             value.expr.paramPaths) {
            effect.sourcePaths[source].insert(
                paths.begin(), paths.end());
        }
        effect.selfPaths.insert(
            value.expr.selfPaths.begin(),
            value.expr.selfPaths.end());
        effect.staticClaims.insert(value.staticClaims.begin(),
                                   value.staticClaims.end());
        // The parameter binding itself now may hold the
        // stored value: returning it (or a view of it)
        // carries the stored provenance too.
        found->second.prov =
            joinProvenance(found->second.prov, value);
    } else {
        const std::set<size_t> rootSources =
            found->second.prov.sources;
        const bool rootUnknown =
            found->second.prov.unknown;
        found->second.prov =
            joinProvenance(found->second.prov, value);
        // Storing through a local view binding
        // (`var view = fs.span()` then `view[0] = f`,
        // including an alias or branch-merged view)
        // writes into the view's source place, not
        // into a local container: when that source
        // is a parameter, the store is a store
        // effect of that parameter exactly as a
        // direct `fs[0] = f` is. (Integrasi41 audit:
        // recording only the local binding lost the
        // caller's provenance/claim guard on the
        // source container, so mutating the captured
        // owner after the helper returned and then
        // calling through the container read freed
        // memory, and a stored claimer panicked
        // `already taken` beside a live handle.)
        const bool viewPlace =
            found->second.typePattern.has_value() &&
            (found->second.typePattern->name == "Span" ||
             found->second.typePattern->viewKind ==
                 "ref mut" ||
             found->second.typePattern->viewKind ==
                 "ref");
        if (viewPlace) {
            for (const size_t source : rootSources) {
                recordPairEscape(
                    value, found->second.typePattern);
                auto& effect =
                    currentStoreEffects[source];
                effect.sources.insert(
                    value.sources.begin(),
                    value.sources.end());
                for (const auto& [source, paths] :
                     value.expr.paramPaths) {
                    effect.sourcePaths[source].insert(
                        paths.begin(), paths.end());
                }
                effect.selfPaths.insert(
                    value.expr.selfPaths.begin(),
                    value.expr.selfPaths.end());
                effect.staticClaims.insert(
                    value.staticClaims.begin(),
                    value.staticClaims.end());
                for (auto& [name, slot] : env) {
                    (void)name;
                    if (slot.paramIndex.has_value() &&
                        *slot.paramIndex == source) {
                        slot.prov = joinProvenance(
                            slot.prov, value);
                    }
                }
            }
            if (rootUnknown) {
                currentStoreUnknown = true;
            }
        }
    }
}


// Conservative store recording for a call whose store
// effects are not proven (contract dispatch, closure
// call, unproven import): every provenance-carrying
// input may be stored into every `ref mut` fn-container
// input place. `inputs`/`places`/`patterns` are the
// receiver (when a method) followed by the arguments.
void BodyProvenance::recordUnknownCallStores(
    const std::vector<Provenance>& inputs,
    const std::vector<const Expr*>& places,
    const std::vector<std::optional<ResolvedType>>& patterns,
    ProvenanceEnv& env) {
    for (size_t target = 0; target < inputs.size(); ++target) {
        const bool refMutPlace =
            target < patterns.size() &&
            patterns[target].has_value() &&
            patterns[target]->viewKind == "ref mut" &&
            patternMayCarry(*patterns[target]);
        if (!refMutPlace) {
            continue;
        }
        Provenance joined;
        for (size_t source = 0; source < inputs.size();
             ++source) {
            if (source != target) {
                joined = joinProvenance(joined, inputs[source]);
            }
        }
        if (target < places.size() && places[target]) {
            recordStorePlace(places[target], joined, env);
        } else {
            currentStoreUnknown = true;
        }
    }
}


// Proven store effects of a sibling/imported callee,
// composed over this call's inputs. Nullopt effects
// (unproven callee) record conservatively instead.
void BodyProvenance::recordProvenCallStores(
    const std::optional<std::map<
        size_t, FunctionSignature::StoreEffect>>& effects,
    const std::vector<Provenance>& inputs,
    const std::vector<const Expr*>& places,
    const std::vector<std::optional<ResolvedType>>& patterns,
    ProvenanceEnv& env,
    const std::optional<std::map<size_t, FnClaimSummary>>&
        storeClaims ) {
    if (!effects.has_value()) {
        recordUnknownCallStores(inputs, places, patterns, env);
    }
    for (const auto& [target, effect] :
         effects.has_value()
             ? *effects
             : std::map<size_t,
                        FunctionSignature::StoreEffect>{}) {
        Provenance joined;
        joined.staticClaims = effect.staticClaims;
        joined.expr.staticClaims = effect.staticClaims;
        joined.expr.selfPaths = effect.selfPaths;
        for (const size_t source : effect.sources) {
            if (source >= inputs.size()) {
                currentStoreUnknown = true;
                continue;
            }
            const auto effectPaths =
                effect.sourcePaths.find(source);
            const std::set<std::vector<std::string>>
                suffixes =
                    effectPaths == effect.sourcePaths.end()
                        ? std::set<std::vector<std::string>>{
                              {}}
                        : effectPaths->second;
            if (source == target) {
                joined.expr.selfPaths.insert(
                    suffixes.begin(), suffixes.end());
                continue;
            }
            Provenance input = inputs[source];
            for (auto& [param, paths] :
                 input.expr.paramPaths) {
                std::set<std::vector<std::string>>
                    composed;
                for (const auto& prefix : paths) {
                    for (const auto& suffix : suffixes) {
                        std::vector<std::string> path =
                            prefix;
                        path.insert(path.end(),
                                    suffix.begin(),
                                    suffix.end());
                        composed.insert(std::move(path));
                    }
                }
                paths = std::move(composed);
            }
            for (auto& [key, paths] :
                 input.expr.localPaths) {
                std::set<std::vector<std::string>>
                    composed;
                for (const auto& prefix : paths) {
                    for (const auto& suffix : suffixes) {
                        std::vector<std::string> path =
                            prefix;
                        path.insert(path.end(),
                                    suffix.begin(),
                                    suffix.end());
                        composed.insert(std::move(path));
                    }
                }
                paths = std::move(composed);
            }
            joined = joinProvenance(joined, input);
        }
        if (target < places.size() && places[target]) {
            recordStorePlace(places[target], joined, env);
        } else {
            currentStoreUnknown = true;
        }
    }
    // The nested claim summary the callee may store
    // into each input place, applied to this call's
    // input summaries and recorded at the place path:
    // a helper pushing a maker into a `ref mut` Vec
    // stamps the element claim on the caller's
    // container exactly as a direct push does.
    if (storeClaims.has_value()) {
        std::vector<FnClaimSummary> inputClaims;
        for (const Provenance& input : inputs) {
            inputClaims.push_back(input.claim);
        }
        for (const auto& [target, summary] : *storeClaims) {
            if (target >= places.size() || !places[target]) {
                currentStoreUnknown = true;
                continue;
            }
            std::string path;
            const Expr* place = places[target];
            while (place) {
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            place)) {
                    path = "." + member->member + path;
                    place = member->object.get();
                } else if (const auto* index =
                               dynamic_cast<
                                   const IndexExpr*>(
                                   place)) {
                    path = "[]" + path;
                    place = index->object.get();
                } else if (const auto* borrow =
                               dynamic_cast<
                                   const BorrowExpr*>(
                                   place)) {
                    place = borrow->target.get();
                } else {
                    break;
                }
            }
            Provenance stored;
            stored.claim = prefixedClaimSummary(
                applyClaimSummary(summary, inputClaims),
                path);
            if (!stored.claim.unknown &&
                !stored.claim.hasClaims() &&
                stored.claim.paramDeps.empty() &&
                stored.claim.dispatches.empty()) {
                continue;
            }
            if (stored.claim.unknown) {
                stored.unknown = true;
            }
            recordStorePlace(places[target], stored, env);
        }
    }
}
} // namespace workspace_detail

} // namespace claw::workspace
