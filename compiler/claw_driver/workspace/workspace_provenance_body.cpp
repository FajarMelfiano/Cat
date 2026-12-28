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


bool BodyProvenance::pairActive() const {
    return !pairStack.empty() && suppressEffects == 0;
}

void BodyProvenance::recordPairEvent(PairEvent event) {
    if (!pairActive()) {
        return;
    }
    event.sequence = pairStack.back().sequence++;
    event.branches = pairBranches;
    event.loops = pairLoops;
    pairStack.back().events.push_back(std::move(event));
}

bool BodyProvenance::pairValueMayHoldFn(
    const Provenance& prov,
    const std::optional<ResolvedType>& pattern) const {
    // A scalar result of calling a closure carries
    // the closure's sources in its provenance, but
    // it is not a closure value: returning it does
    // not escape the closure. The pattern decides
    // when it is known.
    if (pattern.has_value()) {
        return patternMayHoldFn(*pattern);
    }
    return !prov.sources.empty() || prov.unknown;
}

void BodyProvenance::recordPairUse(
    const Provenance& prov,
    const std::optional<ResolvedType>& pattern) {
    if (!pairActive() || !pairValueMayHoldFn(prov, pattern)) {
        return;
    }
    PairEvent event;
    event.kind = PairEvent::Kind::Use;
    event.sources = prov.sources;
    event.unknownSource = prov.unknown &&
        prov.sources.empty() &&
        (!pattern.has_value() || patternMayHoldFn(*pattern));
    recordPairEvent(std::move(event));
}

void BodyProvenance::recordPairEscape(
    const Provenance& prov,
    const std::optional<ResolvedType>& pattern) {
    if (!pairActive() || !pairValueMayHoldFn(prov, pattern)) {
        return;
    }
    PairEvent event;
    event.kind = PairEvent::Kind::Escape;
    event.sources = prov.sources;
    event.unknownSource = prov.unknown &&
        prov.sources.empty() &&
        (!pattern.has_value() || patternMayHoldFn(*pattern));
    recordPairEvent(std::move(event));
}

std::vector<std::string> BodyProvenance::placePathOf(
    const Expr* expr) {
    std::vector<std::string> reversed;
    while (expr) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(expr)) {
            reversed.push_back(member->member);
            expr = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(expr)) {
            reversed.push_back("[]");
            expr = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(expr)) {
            expr = borrow->target.get();
        } else {
            break;
        }
    }
    return {reversed.rbegin(), reversed.rend()};
}

void BodyProvenance::recordPairMutationPlace(
    const Expr* place, ProvenanceEnv& env,
    const std::vector<std::string>& extraPath ) {
    if (!pairActive() || !place) {
        return;
    }
    const std::string root = placeRootName(place);
    const auto found = env.find(root);
    if (root.empty() || found == env.end() ||
        !found->second.paramIndex.has_value()) {
        return;
    }
    PairEvent event;
    event.kind = PairEvent::Kind::Mutation;
    event.mutated = *found->second.paramIndex;
    event.path = placePathOf(place);
    event.path.insert(event.path.end(), extraPath.begin(),
                      extraPath.end());
    pairStack.back().mutatedPaths[event.mutated].insert(
        event.path);
    recordPairEvent(std::move(event));
}

void BodyProvenance::recordPairDirect(
    const Provenance& sourceProv,
    const std::optional<ResolvedType>& sourcePattern,
    const Expr* mutatedPlace, ProvenanceEnv& env,
    const std::vector<std::string>& extraPath ) {
    if (!pairActive() || !mutatedPlace) {
        return;
    }
    const std::string root = placeRootName(mutatedPlace);
    const auto found = env.find(root);
    if (root.empty() || found == env.end() ||
        !found->second.paramIndex.has_value()) {
        return;
    }
    if (sourceProv.unknown && sourceProv.sources.empty() &&
        pairValueMayHoldFn(sourceProv, sourcePattern)) {
        pairStack.back().unknown = true;
    }
    std::vector<std::string> path = placePathOf(mutatedPlace);
    path.insert(path.end(), extraPath.begin(),
                extraPath.end());
    for (const size_t source : sourceProv.sources) {
        FunctionSignature::FnConflictPair pair;
        pair.source = source;
        pair.mutated = *found->second.paramIndex;
        pair.mutatedPath = path;
        pairStack.back().direct.insert(pair);
    }
}

bool BodyProvenance::pairPatternChangeable(
    const std::optional<ResolvedType>& pattern) {
    if (!pattern.has_value()) {
        return true;
    }
    if (pattern->viewKind == "ref mut" ||
        pattern->isGeneric) {
        return true;
    }
    if (!pattern->viewKind.empty()) {
        return false;
    }
    static const std::unordered_set<std::string> plain = {
        "Int8", "Int16", "Int32", "Int64", "Int128",
        "UInt8", "UInt16", "UInt32", "UInt64", "UInt128",
        "Float16", "Float32", "Float64", "Float128",
        "USize", "ISize", "Bool", "Char", "Unit"};
    return !(plain.contains(pattern->name) &&
             pattern->params.empty());
}

// A callee with a proven pair summary: compose its
// pairs and changed places over this call's inputs.
void BodyProvenance::recordPairProvenCall(
    const std::set<FunctionSignature::FnConflictPair>& pairs,
    const std::map<size_t,
                   std::set<std::vector<std::string>>>&
        mutatedPaths,
    const std::vector<Provenance>& inputs,
    const std::vector<const Expr*>& places,
    const std::vector<std::optional<ResolvedType>>& patterns,
    ProvenanceEnv& env) {
    if (!pairActive()) {
        return;
    }
    for (const auto& pair : pairs) {
        if (pair.source >= inputs.size() ||
            pair.mutated >= places.size()) {
            pairStack.back().unknown = true;
            continue;
        }
        recordPairDirect(
            inputs[pair.source],
            pair.source < patterns.size()
                ? patterns[pair.source]
                : std::nullopt,
            places[pair.mutated], env, pair.mutatedPath);
    }
    for (const auto& [input, paths] : mutatedPaths) {
        if (input >= places.size()) {
            pairStack.back().unknown = true;
            continue;
        }
        for (const auto& path : paths) {
            recordPairMutationPlace(places[input], env, path);
        }
    }
    for (size_t i = 0; i < inputs.size(); ++i) {
        recordPairUse(inputs[i],
                      i < patterns.size() ? patterns[i]
                                          : std::nullopt);
    }
}

// A callee with no proven summary (contract dispatch,
// closure value, foreign, unproven import): it may
// call or keep every closure input and change every
// changeable input.
void BodyProvenance::recordPairUnknownCall(
    const std::vector<Provenance>& inputs,
    const std::vector<const Expr*>& places,
    const std::vector<std::optional<ResolvedType>>& patterns,
    ProvenanceEnv& env, size_t escapeFrom ) {
    if (!pairActive()) {
        return;
    }
    for (size_t s = 0; s < inputs.size(); ++s) {
        const auto pattern =
            s < patterns.size() ? patterns[s] : std::nullopt;
        if (!pairValueMayHoldFn(inputs[s], pattern)) {
            continue;
        }
        recordPairUse(inputs[s], pattern);
        // A closure callee (input 0 of a closure call)
        // is called, not kept: only argument inputs
        // may escape into an unknown callee.
        if (s >= escapeFrom) {
            recordPairEscape(inputs[s], pattern);
        }
        for (size_t m = 0; m < inputs.size(); ++m) {
            const auto mutatedPattern =
                m < patterns.size() ? patterns[m]
                                    : std::nullopt;
            if (m < places.size() && places[m] &&
                pairPatternChangeable(mutatedPattern)) {
                recordPairDirect(inputs[s], pattern,
                                 places[m], env);
            }
        }
    }
    for (size_t m = 0; m < inputs.size(); ++m) {
        const auto pattern =
            m < patterns.size() ? patterns[m] : std::nullopt;
        if (m < places.size() && places[m] &&
            pairPatternChangeable(pattern)) {
            recordPairMutationPlace(places[m], env);
        }
    }
}

void BodyProvenance::finalizePairTracker(ProveResult& result) {
    if (pairStack.empty()) {
        return;
    }
    PairTracker tracker = std::move(pairStack.back());
    pairStack.pop_back();
    result.fnMutatedPaths = tracker.mutatedPaths;
    result.fnConflictPairs = tracker.direct;
    bool unknown = tracker.unknown;
    const auto branchCompatible =
        [](const PairEvent& left, const PairEvent& right) {
            std::set<const void*> sharedLoops;
            for (const void* loop : left.loops) {
                if (std::find(right.loops.begin(),
                              right.loops.end(),
                              loop) != right.loops.end()) {
                    sharedLoops.insert(loop);
                }
            }
            for (const auto& [group, branch, loops] :
                 left.branches) {
                for (const auto& [otherGroup, otherBranch,
                                   otherLoops] :
                     right.branches) {
                    (void)otherLoops;
                    if (group != otherGroup ||
                        branch == otherBranch) {
                        continue;
                    }
                    bool insideSharedLoop = false;
                    for (const void* loop : loops) {
                        insideSharedLoop =
                            insideSharedLoop ||
                            sharedLoops.contains(loop);
                    }
                    if (!insideSharedLoop) {
                        return false;
                    }
                }
            }
            return true;
        };
    for (const PairEvent& mutation : tracker.events) {
        if (mutation.kind != PairEvent::Kind::Mutation) {
            continue;
        }
        for (const PairEvent& other : tracker.events) {
            if (other.kind == PairEvent::Kind::Mutation) {
                continue;
            }
            if (!branchCompatible(mutation, other)) {
                continue;
            }
            bool sharedLoop = false;
            for (const void* loop : mutation.loops) {
                sharedLoop = sharedLoop ||
                    std::find(other.loops.begin(),
                              other.loops.end(), loop) !=
                        other.loops.end();
            }
            const bool ordered =
                other.kind == PairEvent::Kind::Escape ||
                mutation.sequence < other.sequence ||
                sharedLoop;
            if (!ordered) {
                continue;
            }
            if (other.unknownSource) {
                unknown = true;
                continue;
            }
            for (const size_t source : other.sources) {
                FunctionSignature::FnConflictPair pair;
                pair.source = source;
                pair.mutated = mutation.mutated;
                pair.mutatedPath = mutation.path;
                result.fnConflictPairs.insert(pair);
            }
        }
    }
    for (const PairEvent& e : tracker.events) {
    }
    result.fnConflictProven = !unknown;
}


const BodyProvenance::Frame& BodyProvenance::currentFrame() const {
    static const Frame empty;
    return frames.empty() ? empty : frames.back();
}


bool BodyProvenance::patternMayHoldFn(const ResolvedType& pattern) const {
    return patternMayHoldFnIn(pattern, context, 0);
}


// Textual statement ordinals and the last use of
// each name, for claim-effect liveness. Name-based
// on purpose: a shadowed same-name use only keeps a
// claim alive longer, never releases it early.
void BodyProvenance::scanLastUses(const BlockStmt* block) {
    stmtOrdinals.clear();
    lastUseOrdinals.clear();
    size_t counter = 0;
    const std::function<void(const Expr*, size_t)> scanExpr =
        [&](const Expr* expr, size_t ordinal) {
        if (!expr) {
            return;
        }
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(expr)) {
            size_t& stored = lastUseOrdinals[ident->name];
            stored = std::max(stored, ordinal);
            return;
        }
        if (const auto* closure =
                dynamic_cast<const ClosureExpr*>(expr)) {
            // A capture is used when the closure is
            // created, for liveness of the claim it
            // holds; the body itself is a later call.
            std::function<void(const BlockStmt*)> scanBody =
                [&](const BlockStmt* body) {
                if (!body) {
                    return;
                }
                for (const auto& stmt : body->statements) {
                    if (const auto* binding =
                            dynamic_cast<const BindingStmt*>(
                                stmt.get())) {
                        scanExpr(binding->value.get(), ordinal);
                    } else if (const auto* assign =
                                   dynamic_cast<
                                       const AssignStmt*>(
                                       stmt.get())) {
                        scanExpr(assign->target.get(), ordinal);
                        scanExpr(assign->value.get(), ordinal);
                    } else if (const auto* ret =
                                   dynamic_cast<
                                       const ReturnStmt*>(
                                       stmt.get())) {
                        scanExpr(ret->value.get(), ordinal);
                    } else if (const auto* exprStmt =
                                   dynamic_cast<
                                       const ExprStmt*>(
                                       stmt.get())) {
                        scanExpr(exprStmt->expr.get(), ordinal);
                    } else if (const auto* nested =
                                   dynamic_cast<
                                       const BlockStmt*>(
                                       stmt.get())) {
                        scanBody(nested);
                    } else if (const auto* ifStmt =
                                   dynamic_cast<const IfStmt*>(
                                       stmt.get())) {
                        scanExpr(ifStmt->condition.get(),
                                 ordinal);
                        scanBody(ifStmt->thenBlock.get());
                        scanBody(ifStmt->elseBlock.get());
                    } else if (const auto* loop =
                                   dynamic_cast<const LoopStmt*>(
                                       stmt.get())) {
                        scanExpr(loop->condition.get(), ordinal);
                        scanBody(loop->body.get());
                    } else if (const auto* pick =
                                   dynamic_cast<const PickStmt*>(
                                       stmt.get())) {
                        scanExpr(pick->value.get(), ordinal);
                        for (const PickBranch& branch :
                             pick->branches) {
                            scanBody(branch.body.get());
                        }
                    }
                }
            };
            scanExpr(closure->bodyExpr.get(), ordinal);
            scanBody(closure->bodyBlock.get());
            return;
        }
        if (const auto* binary =
                dynamic_cast<const BinaryExpr*>(expr)) {
            scanExpr(binary->left.get(), ordinal);
            scanExpr(binary->right.get(), ordinal);
        } else if (const auto* unary =
                       dynamic_cast<const UnaryExpr*>(expr)) {
            scanExpr(unary->operand.get(), ordinal);
        } else if (const auto* call =
                       dynamic_cast<const CallExpr*>(expr)) {
            scanExpr(call->callee.get(), ordinal);
            for (const auto& arg : call->args) {
                scanExpr(arg.get(), ordinal);
            }
        } else if (const auto* member =
                       dynamic_cast<const MemberExpr*>(expr)) {
            scanExpr(member->object.get(), ordinal);
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(expr)) {
            scanExpr(index->object.get(), ordinal);
            scanExpr(index->index.get(), ordinal);
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(expr)) {
            scanExpr(borrow->target.get(), ordinal);
        } else if (const auto* tuple =
                       dynamic_cast<const TupleExpr*>(expr)) {
            for (const auto& element : tuple->elements) {
                scanExpr(element.get(), ordinal);
            }
        } else if (const auto* array =
                       dynamic_cast<const ArrayExpr*>(expr)) {
            for (const auto& element : array->elements) {
                scanExpr(element.get(), ordinal);
            }
        } else if (const auto* shape =
                       dynamic_cast<const ShapeInitExpr*>(expr)) {
            for (const auto& field : shape->fields) {
                scanExpr(field.value.get(), ordinal);
            }
        } else if (const auto* fstring =
                       dynamic_cast<const FStringExpr*>(expr)) {
            for (const auto& part : fstring->parts) {
                scanExpr(part.expr.get(), ordinal);
            }
        }
        // If/pick expressions: their blocks get
        // ordinals through the statement scan below
        // when they appear as statement values; a
        // claim binding used only inside one keeps
        // the enclosing statement's ordinal, which
        // only ever holds it live longer.
    };
    const std::function<void(const BlockStmt*)> scanBlock =
        [&](const BlockStmt* body) {
        if (!body) {
            return;
        }
        for (const auto& stmtPtr : body->statements) {
            const Stmt* stmt = stmtPtr.get();
            const size_t ordinal = ++counter;
            stmtOrdinals[stmt] = ordinal;
            if (const auto* binding =
                    dynamic_cast<const BindingStmt*>(stmt)) {
                scanExpr(binding->value.get(), ordinal);
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(stmt)) {
                scanExpr(assign->target.get(), ordinal);
                scanExpr(assign->value.get(), ordinal);
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(stmt)) {
                scanExpr(ret->value.get(), ordinal);
            } else if (const auto* exprStmt =
                           dynamic_cast<const ExprStmt*>(stmt)) {
                scanExpr(exprStmt->expr.get(), ordinal);
            } else if (const auto* nested =
                           dynamic_cast<const BlockStmt*>(stmt)) {
                scanBlock(nested);
            } else if (const auto* scope =
                           dynamic_cast<const ScopeStmt*>(stmt)) {
                scanBlock(scope->body.get());
            } else if (const auto* ifStmt =
                           dynamic_cast<const IfStmt*>(stmt)) {
                scanExpr(ifStmt->condition.get(), ordinal);
                scanBlock(ifStmt->thenBlock.get());
                scanBlock(ifStmt->elseBlock.get());
            } else if (const auto* loop =
                           dynamic_cast<const LoopStmt*>(stmt)) {
                scanExpr(loop->condition.get(), ordinal);
                scanBlock(loop->body.get());
            } else if (const auto* scan =
                           dynamic_cast<const ScanStmt*>(stmt)) {
                scanExpr(scan->iterable.get(), ordinal);
                scanBlock(scan->body.get());
            } else if (const auto* tryStmt =
                           dynamic_cast<const TryStmt*>(stmt)) {
                scanExpr(tryStmt->expr.get(), ordinal);
                scanBlock(tryStmt->failBlock.get());
            } else if (const auto* pick =
                           dynamic_cast<const PickStmt*>(stmt)) {
                scanExpr(pick->value.get(), ordinal);
                for (const PickBranch& branch : pick->branches) {
                    scanBlock(branch.body.get());
                }
            }
        }
    };
    scanBlock(block);
}


// The proven return may-set plus its equation. A
// recursive sibling contributes the previous
// iteration's collapsed set (least fixpoint from
// empty), so a parameter no base return can reach
// stays out; the set is claimed only once an iteration
// reproduces it. The equation needs no fixpoint: a
// recursive term names the sibling by identity and the
// importer's evaluator iterates it.
BodyProvenance::ProveResult BodyProvenance::prove(const FnDecl& fn, const Frame& frame,
                  const std::vector<ResolvedType>& paramPatterns) {
    if (provingDepth > 0) {
        return compute(fn, frame, paramPatterns);
    }
    ++provingDepth;
    ProveResult result;
    for (int iteration = 0; iteration < 256; ++iteration) {
        visiting.clear();
        result = compute(fn, frame, paramPatterns);
        if (!result.sources.has_value()) {
            break;
        }
        const auto cached = cycleCache.find(&fn);
        if (cached != cycleCache.end() &&
            cached->second == *result.sources) {
            break;
        }
        cycleCache[&fn] = *result.sources;
        result.sources = std::nullopt; // not yet stable
    }
    --provingDepth;
    return result;
}


BodyProvenance::ProveResult BodyProvenance::compute(
    const FnDecl& fn, const Frame& frame,
    const std::vector<ResolvedType>& paramPatterns) {
    ProveResult result;
    if (!fn.body) {
        return result;
    }
    if (visiting.contains(&fn)) {
        const auto cached = cycleCache.find(&fn);
        result.sources = cached != cycleCache.end()
            ? std::optional<std::set<size_t>>(cached->second)
            : std::optional<std::set<size_t>>(std::set<size_t>{});
        return result;
    }
    visiting.insert(&fn);
    frames.push_back(frame);
    frames.back().returnPattern =
        patternOf(fn.returnType.get());
    const auto savedStoreEffects = currentStoreEffects;
    const bool savedStoreUnknown = currentStoreUnknown;
    currentStoreEffects.clear();
    currentStoreUnknown = false;
    for (const auto& param : fn.params) {
        frames.back().paramNames.push_back(param.name);
    }
    effectStack.emplace_back();
    pairStack.emplace_back();
    const auto savedPairBranches = pairBranches;
    const auto savedPairLoops = pairLoops;
    pairBranches.clear();
    pairLoops.clear();
    suppressStack.push_back(suppressEffects);
    suppressEffects = 0;
    ordinalStack.push_back(currentOrdinal);
    stmtOrdinalStack.push_back(stmtOrdinals);
    lastUseOrdinalStack.push_back(lastUseOrdinals);
    scanLastUses(fn.body.get());
    ProvenanceEnv env;
    size_t explicitIndex = 0;
    for (size_t i = 0; i < fn.params.size(); ++i) {
        EnvValue param;
        param.prov.sources.insert(i);
        param.prov.expr.params.insert(i);
        std::optional<ResolvedType> pattern;
        if (fn.params[i].isSelf) {
            pattern = frame.selfPattern;
            if (pattern.has_value() && fn.params[i].type &&
                !fn.params[i].type->viewKind.empty()) {
                pattern->viewKind = fn.params[i].type->viewKind;
                pattern->category = TypeCategory::View;
            }
        } else if (explicitIndex < paramPatterns.size()) {
            pattern = paramPatterns[explicitIndex++];
        } else {
            ++explicitIndex;
            pattern = patternOf(fn.params[i].type.get());
        }
        setEnvPattern(param, pattern);
        param.paramIndex = i;
        FnClaimSummary::ClaimDep seed;
        seed.input = i;
        seed.identityPlaceholder = true;
        seed.placeholderId =
            "fn-param:" + std::to_string(i);
        param.prov.claim.paramDeps[""][0].insert(
            std::move(seed));
        // The input value may already hold a static
        // claim (a take handle handed over, a carrier
        // of one): seed it live under the held key
        // (depth delta 0), so a claim event beside
        // this parameter while it is still live
        // records a simultaneity pair. A plain value
        // resolves the held key to no root at the
        // importer, and a handle whose last use
        // precedes the claim is excluded by the
        // tracker's liveness, so sequential bodies
        // record no pair.
        if (!pattern.has_value() ||
            patternCarriesBorrow(*pattern) ||
            patternMayHoldFn(*pattern)) {
            EffectKey held;
            held.kind = EffectKey::Kind::Param;
            held.dep = {"", i, 0};
            addEventCount(param.prov, held, 1);
            param.liveClaims[held.encode()] = 1;
            param.liveClaimKeys[held.encode()] = held;
        }
        env[fn.params[i].name] = param;
    }
    std::vector<Provenance> returns;
    const auto tail =
        processBlock(fn.body.get(), env, returns, frame.selfType);
    // What the body may have stored into each input
    // place: the parameter's final env claim summary
    // minus its own symbolic identity.
    for (size_t i = 0; i < fn.params.size(); ++i) {
        const auto found = env.find(fn.params[i].name);
        if (found == env.end()) {
            continue;
        }
        FnClaimSummary effect = found->second.prov.claim;
        // Dependencies on the target input itself name
        // what the caller's place already carries;
        // keeping them made a recursive forwarder look
        // like it stored into a parameter it only
        // passed through, guarding that owner at the
        // importer.
        for (auto& [path, byDepth] : effect.paramDeps) {
            (void)path;
            for (auto& [depth, deps] : byDepth) {
                (void)depth;
                std::erase_if(deps, [&](const auto& dep) {
                    return dep.input == i;
                });
            }
        }
        std::erase_if(effect.paramDeps,
                      [](const auto& entry) {
                          return std::all_of(
                              entry.second.begin(),
                              entry.second.end(),
                              [](const auto& byDepth) {
                                  return byDepth.second
                                      .empty();
                              });
                      });
        if (effect.unknown || effect.hasClaims() ||
            !effect.paramDeps.empty() ||
            !effect.dispatches.empty()) {
            result.storeClaimSummaries[i] = effect;
        }
    }
    result.storeClaimSummariesProven = !currentStoreUnknown;
    Provenance joined;
    for (const auto& value : returns) {
        joined = joinProvenance(joined, value);
    }
    if (tail.has_value()) {
        joined = joinProvenance(joined, *tail);
    }
    {
        // The returned value escapes the frame, and
        // every owned parameter drops at exit: an
        // escaping closure borrowing an owned
        // parameter's owner conflicts with that drop.
        const auto returnPattern =
            patternOf(fn.returnType.get());
        if (tail.has_value()) {
            recordPairEscape(*tail, returnPattern);
        }
        for (size_t i = 0; i < fn.params.size(); ++i) {
            const auto found = env.find(fn.params[i].name);
            if (found == env.end() ||
                !found->second.typePattern.has_value()) {
                continue;
            }
            const ResolvedType& pattern =
                *found->second.typePattern;
            if (pattern.viewKind.empty() &&
                pairPatternChangeable(pattern)) {
                PairEvent drop;
                drop.kind = PairEvent::Kind::Mutation;
                drop.mutated = i;
                if (pairActive()) {
                    pairStack.back()
                        .mutatedPaths[i]
                        .insert({});
                }
                recordPairEvent(std::move(drop));
            }
        }
    }
    if (!tail.has_value() && returns.empty()) {
        result.storeEffects = currentStoreEffects;
        result.storeEffectsProven = !currentStoreUnknown;
        currentStoreEffects = savedStoreEffects;
        currentStoreUnknown = savedStoreUnknown;
        result.effects = effectStack.back().effects;
        effectStack.pop_back();
        finalizePairTracker(result);
        pairBranches = savedPairBranches;
        pairLoops = savedPairLoops;
        suppressEffects = suppressStack.back();
        suppressStack.pop_back();
        currentOrdinal = ordinalStack.back();
        ordinalStack.pop_back();
        stmtOrdinals = stmtOrdinalStack.back();
        stmtOrdinalStack.pop_back();
        lastUseOrdinals = lastUseOrdinalStack.back();
        lastUseOrdinalStack.pop_back();
        frames.pop_back();
        visiting.erase(&fn);
        return result;
    }
    result.storeEffects = currentStoreEffects;
    result.storeEffectsProven = !currentStoreUnknown;
    currentStoreEffects = savedStoreEffects;
    currentStoreUnknown = savedStoreUnknown;
    result.claim = joined.claim;
    result.effects = effectStack.back().effects;
    effectStack.pop_back();
    finalizePairTracker(result);
    pairBranches = savedPairBranches;
    pairLoops = savedPairLoops;
    suppressEffects = suppressStack.back();
    suppressStack.pop_back();
    currentOrdinal = ordinalStack.back();
    ordinalStack.pop_back();
    stmtOrdinals = stmtOrdinalStack.back();
    stmtOrdinalStack.pop_back();
    lastUseOrdinals = lastUseOrdinalStack.back();
    lastUseOrdinalStack.pop_back();
    frames.pop_back();
    visiting.erase(&fn);
    if (!joined.unknown) {
        result.sources = joined.sources;
    }
    result.staticClaims = joined.staticClaims;
    result.selfPaths = joined.expr.selfPaths;
    if (joined.exprKnown && !joined.expr.unknown) {
        result.expr = joined.expr;
    }
    return result;
}
} // namespace workspace_detail

} // namespace claw::workspace
