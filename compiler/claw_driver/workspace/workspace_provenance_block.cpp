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


// Processes one block, appending explicit returns, and
// yields the tail expression's provenance (the implicit
// return) computed before block-local bindings go out of
// scope. Bindings made in this block are restored on exit
// so a shadow cannot rewrite an outer variable's source;
// assignments to outer variables persist.
Provenance BodyProvenance::closureReturnValue(
    Provenance value, const Expr* expr, ProvenanceEnv& env,
    const std::string& selfType) {
    const auto pattern =
        expr ? inferTypePattern(expr, env, selfType)
             : std::nullopt;
    FnClaimSummary claim;
    if (!pattern.has_value() || patternMayHoldFn(*pattern)) {
        unionClaimSummary(
            claim, shiftedUpClaimSummary(value.claim));
    }
    if (!pattern.has_value() ||
        patternCarriesBorrow(*pattern)) {
        unionClaimSummary(claim, value.event);
    }
    value.claim = claim;
    value.event = FnClaimSummary{};
    value.eventCounts.clear();
    value.eventKeys.clear();
    value.eventPairs.clear();
    return value;
}


std::optional<Provenance> BodyProvenance::processBlock(
    const BlockStmt* block, ProvenanceEnv& env,
    std::vector<Provenance>& returns,
    const std::string& selfType, bool closureBody ) {
    if (!block) {
        return std::nullopt;
    }
    const ProvenanceEnv snapshot = env;
    std::unordered_set<std::string> boundHere;
    std::optional<Provenance> tail;
    for (size_t i = 0; i < block->statements.size(); ++i) {
        const Stmt* stmt = block->statements[i].get();
        const bool isLast = i + 1 == block->statements.size();
        const auto ordinalIt = stmtOrdinals.find(stmt);
        if (ordinalIt != stmtOrdinals.end()) {
            currentOrdinal = ordinalIt->second;
        }
        if (const auto* bind = dynamic_cast<const BindingStmt*>(stmt)) {
            boundHere.insert(bind->name);
            EnvValue value;
            if (bind->value && bind->tuplePattern) {
                classify(bind->value.get(), env, returns,
                         selfType);
                value.prov = unknownProvenance();
            } else {
                value.prov = bind->value
                    ? classify(bind->value.get(), env, returns,
                               selfType)
                    : unknownProvenance();
            }
            value.liveClaims = value.prov.eventCounts;
            value.liveClaimKeys = value.prov.eventKeys;
            std::optional<ResolvedType> pattern =
                bind->type
                    ? patternOf(bind->type.get())
                    : (bind->value
                           ? inferTypePattern(bind->value.get(), env,
                                              selfType)
                           : std::nullopt);
            // An owned local owner is not a static source:
            // forwarding it to a callee that may return a
            // borrow of it must poison the equation input,
            // exactly as semantic analysis records a local
            // variable's provenance unknown. The collapsed
            // set stays empty (it borrows no parameter);
            // only the equation input is unknown, so a
            // resolved non-source local stays legal.
            if (bind->value && pattern.has_value() &&
                !patternCarriesBorrow(*pattern) &&
                value.prov.sources.empty() &&
                value.prov.staticClaims.empty() &&
                !value.prov.unknown && value.prov.exprKnown) {
                value.prov.expr = ViewSourceExpr{};
                value.prov.expr.unknown = true;
            }
            setEnvPattern(value, pattern);
            env[bind->name] = value;
        } else if (const auto* tryStmt =
                       dynamic_cast<const TryStmt*>(stmt)) {
            boundHere.insert(tryStmt->name);
            EnvValue value;
            value.prov =
                classify(tryStmt->expr.get(), env, returns, selfType);
            value.prov.claim =
                claimSummaryAtPath(value.prov.claim, "[]");
            value.liveClaims = value.prov.eventCounts;
            value.liveClaimKeys = value.prov.eventKeys;
            std::optional<ResolvedType> pattern =
                tryStmt->type
                    ? patternOf(tryStmt->type.get())
                    : std::nullopt;
            if (!pattern.has_value()) {
                const auto exprPattern = inferTypePattern(
                    tryStmt->expr.get(), env, selfType);
                if (exprPattern.has_value() &&
                    !exprPattern->params.empty()) {
                    pattern = exprPattern->params.front();
                }
            }
            setEnvPattern(value, pattern);
            env[tryStmt->name] = value;
            if (tryStmt->failBlock) {
                ProvenanceEnv failEnv = env;
                processBlock(tryStmt->failBlock.get(), failEnv, returns,
                             selfType);
                mergeEnv(env, failEnv);
            }
        } else if (const auto* assign =
                       dynamic_cast<const AssignStmt*>(stmt)) {
            const Provenance value =
                classify(assign->value.get(), env, returns, selfType);
            recordPairMutationPlace(assign->target.get(), env);
            if (const auto* target =
                    dynamic_cast<const IdentExpr*>(assign->target.get())) {
                const bool writeThrough =
                    env.contains(target->name) &&
                    env[target->name].typePattern.has_value() &&
                    env[target->name].typePattern->viewKind ==
                        "ref mut" &&
                    patternMayCarry(
                        *env[target->name].typePattern);
                if (writeThrough && assign->op == "=") {
                    recordStorePlace(assign->target.get(), value,
                                     env);
                }
                const bool knownTarget = env.contains(target->name);
                EnvValue& slot = env[target->name];
                slot.prov = assign->op == "="
                    ? value
                    : knownTarget
                        ? joinProvenance(slot.prov, value)
                        : unknownProvenance();
                if (assign->op == "=") {
                    slot.liveClaims = value.eventCounts;
                    slot.liveClaimKeys = value.eventKeys;
                } else if (!knownTarget) {
                    slot.liveClaims.clear();
                    slot.liveClaimKeys.clear();
                }
                if (assign->op == "=") {
                    if (const auto pattern = inferTypePattern(
                            assign->value.get(), env, selfType)) {
                        setEnvPattern(slot, pattern);
                    }
                }
            } else {
                // Union (integration batch 32): a field/index
                // write stores the value into the
                // root place. The root binding joins
                // the stored borrow provenance (a
                // parameter root is a store effect,
                // a local root carries it when
                // returned) and the stored claim
                // summary at the written place path,
                // so a later `holder.f()` or a
                // returned holder names the claim
                // exactly where it sits. The claim
                // event that obtained the value is
                // held live by the root binding, and
                // a parameter root escapes the frame.
                const Expr* root = assign->target.get();
                while (true) {
                    if (const auto* member =
                            dynamic_cast<const MemberExpr*>(root)) {
                        root = member->object.get();
                    } else if (const auto* index =
                                   dynamic_cast<const IndexExpr*>(root)) {
                        root = index->object.get();
                    } else if (const auto* borrow =
                                   dynamic_cast<const BorrowExpr*>(root)) {
                        root = borrow->target.get();
                    } else {
                        break;
                    }
                }
                const auto* rootIdent =
                    dynamic_cast<const IdentExpr*>(root);
                std::string path;
                if (rootIdent && env.contains(rootIdent->name)) {
                    std::vector<std::string> parts;
                    const Expr* cursor =
                        assign->target.get();
                    while (cursor != root) {
                        if (const auto* member =
                                dynamic_cast<
                                    const MemberExpr*>(
                                    cursor)) {
                            parts.push_back(
                                "." + member->member);
                            cursor = member->object.get();
                        } else if (const auto* index =
                                       dynamic_cast<
                                           const IndexExpr*>(
                                           cursor)) {
                            parts.push_back("[]");
                            cursor = index->object.get();
                        } else if (const auto* borrow =
                                       dynamic_cast<
                                           const BorrowExpr*>(
                                           cursor)) {
                            cursor = borrow->target.get();
                        } else {
                            break;
                        }
                    }
                    for (auto it = parts.rbegin();
                         it != parts.rend(); ++it) {
                        path += *it;
                    }
                }
                Provenance stored = value;
                stored.claim = prefixedClaimSummary(
                    value.claim, path);
                stored.event = FnClaimSummary{};
                stored.eventCounts.clear();
                stored.eventKeys.clear();
                recordStorePlace(assign->target.get(),
                                 stored, env);
                if (rootIdent && env.contains(rootIdent->name)) {
                    EnvValue& slot = env[rootIdent->name];
                    for (const auto& [key, count] :
                         value.eventCounts) {
                        size_t& held = slot.liveClaims[key];
                        held = std::max(held, count);
                        const auto keyFound =
                            value.eventKeys.find(key);
                        if (keyFound !=
                            value.eventKeys.end()) {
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
                        noteEscapingClaim(value);
                    }
                }
            }
        } else if (const auto* ret =
                       dynamic_cast<const ReturnStmt*>(stmt)) {
            Provenance value = ret->value
                ? classify(ret->value.get(), env, returns,
                           selfType)
                : Provenance{};
            if (ret->value && closureReturnDepth == 0) {
                auto pattern = inferTypePattern(
                    ret->value.get(), env, selfType);
                if (!pattern.has_value() &&
                    !frames.empty()) {
                    pattern = frames.back().returnPattern;
                }
                recordPairEscape(value, pattern);
            }
            if (closureReturnDepth > 0) {
                value = closureReturnValue(
                    value, ret->value.get(), env, selfType);
            }
            if (ret->value && closureReturnDepth == 0) {
                // Returning a local container whose
                // stored closure borrows that same local
                // is self-referential; borrowing any
                // other local escapes (unproven here).
                const std::string root =
                    placeRootName(ret->value.get());
                const auto own =
                    value.expr.localPaths.find(root);
                if (!root.empty() &&
                    own != value.expr.localPaths.end() &&
                    dynamic_cast<const IdentExpr*>(
                        ret->value.get())) {
                    value.expr.selfPaths.insert(
                        own->second.begin(),
                        own->second.end());
                    value.expr.localPaths.erase(own);
                }
                if (!value.expr.localPaths.empty()) {
                    value.unknown = true;
                    value.expr.unknown = true;
                }
            }
            returns.push_back(value);
        } else if (const auto* ifStmt =
                       dynamic_cast<const IfStmt*>(stmt)) {
            classify(ifStmt->condition.get(), env, returns, selfType);
            const ProvenanceEnv base = env;
            ProvenanceEnv thenEnv = base;
            pairBranches.emplace_back(stmt, size_t{0},
                                      pairLoops);
            processBlock(ifStmt->thenBlock.get(), thenEnv, returns,
                         selfType);
            pairBranches.pop_back();
            mergeEnv(env, thenEnv);
            if (ifStmt->elseBlock) {
                ProvenanceEnv elseEnv = base;
                pairBranches.emplace_back(stmt, size_t{1},
                                          pairLoops);
                processBlock(ifStmt->elseBlock.get(), elseEnv, returns,
                             selfType);
                pairBranches.pop_back();
                mergeEnv(env, elseEnv);
            }
        } else if (const auto* loop =
                       dynamic_cast<const LoopStmt*>(stmt)) {
            if (loop->condition) {
                classify(loop->condition.get(), env, returns, selfType);
            }
            // Two passes so a source assigned late in the
            // body is visible to a return early in the
            // next iteration. Claim effects record on
            // the first pass only; a claim still live
            // after the loop is live again when the
            // next iteration claims before rebinding.
            const size_t loopOrdinal = currentOrdinal;
            const ProvenanceEnv beforeLoop = env;
            for (int pass = 0; pass < 2; ++pass) {
                ProvenanceEnv bodyEnv = env;
                if (pass == 1) {
                    ++suppressEffects;
                }
                pairLoops.push_back(stmt);
                processBlock(loop->body.get(), bodyEnv, returns,
                             selfType);
                pairLoops.pop_back();
                if (pass == 1) {
                    --suppressEffects;
                }
                if (pass == 0) {
                    for (const auto& [name, held] : bodyEnv) {
                        if (held.liveClaims.empty()) {
                            continue;
                        }
                        const auto lastUse =
                            lastUseOrdinals.find(name);
                        if (lastUse == lastUseOrdinals.end() ||
                            lastUse->second <= loopOrdinal) {
                            continue;
                        }
                        Provenance again;
                        again.eventCounts = held.liveClaims;
                        again.eventKeys = held.liveClaimKeys;
                        recordClaimEvent(again, bodyEnv);
                    }
                }
                mergeEnv(env, bodyEnv);
                // Second pass only when a pre-loop entry
                // changed (provenanceBaselineChanged);
                // otherwise nested loops multiply work
                // exponentially for identical results.
                if (!provenanceBaselineChanged(beforeLoop,
                                               env)) {
                    break;
                }
            }
        } else if (const auto* scan =
                       dynamic_cast<const ScanStmt*>(stmt)) {
            const Provenance item =
                classify(scan->iterable.get(), env, returns, selfType);
            const auto iterablePattern =
                inferTypePattern(scan->iterable.get(), env, selfType);
            const size_t scanOrdinal = currentOrdinal;
            const ProvenanceEnv beforeScan = env;
            for (int pass = 0; pass < 2; ++pass) {
                ProvenanceEnv bodyEnv = env;
                EnvValue itemValue;
                itemValue.prov = item;
                itemValue.prov.claim =
                    claimSummaryAtPath(item.claim, "[]");
                if (iterablePattern.has_value() &&
                    iterablePattern->name == "Map") {
                    // Entry tuple: value claim at `.1`.
                    itemValue.prov.claim =
                        prefixedClaimSummary(
                            itemValue.prov.claim, ".1");
                }
                itemValue.liveClaims = item.eventCounts;
                itemValue.liveClaimKeys = item.eventKeys;
                std::optional<ResolvedType> elem;
                if (iterablePattern.has_value() &&
                    !iterablePattern->params.empty()) {
                    elem = iterablePattern->params.front();
                }
                setEnvPattern(itemValue, elem);
                bodyEnv[scan->itemName] = itemValue;
                if (!scan->indexName.empty()) {
                    bodyEnv[scan->indexName] = EnvValue{};
                }
                if (pass == 1) {
                    ++suppressEffects;
                }
                pairLoops.push_back(stmt);
                processBlock(scan->body.get(), bodyEnv, returns,
                             selfType);
                pairLoops.pop_back();
                if (pass == 1) {
                    --suppressEffects;
                }
                bodyEnv.erase(scan->itemName);
                bodyEnv.erase(scan->indexName);
                if (pass == 0) {
                    for (const auto& [name, held] : bodyEnv) {
                        if (held.liveClaims.empty()) {
                            continue;
                        }
                        const auto lastUse =
                            lastUseOrdinals.find(name);
                        if (lastUse == lastUseOrdinals.end() ||
                            lastUse->second <= scanOrdinal) {
                            continue;
                        }
                        Provenance again;
                        again.eventCounts = held.liveClaims;
                        again.eventKeys = held.liveClaimKeys;
                        recordClaimEvent(again, bodyEnv);
                    }
                }
                mergeEnv(env, bodyEnv);
                if (!provenanceBaselineChanged(beforeScan,
                                               env)) {
                    break;
                }
            }
        } else if (const auto* pick =
                       dynamic_cast<const PickStmt*>(stmt)) {
            const Provenance scrutinee =
                classify(pick->value.get(), env, returns, selfType);
            const auto scrutineePattern =
                inferTypePattern(pick->value.get(), env, selfType);
            const ProvenanceEnv base = env;
            size_t branchIndex = 0;
            for (const auto& branch : pick->branches) {
                ProvenanceEnv branchEnv = base;
                pairBranches.emplace_back(stmt, branchIndex++,
                                          pairLoops);
                for (const auto& binding : branch.bindings) {
                    EnvValue bound;
                    bound.prov = scrutinee;
                    bound.prov.claim = claimSummaryAtPath(
                        scrutinee.claim, "[]");
                    bound.liveClaims = scrutinee.eventCounts;
                    bound.liveClaimKeys = scrutinee.eventKeys;
                    std::optional<ResolvedType> payload;
                    if (scrutineePattern.has_value() &&
                        !scrutineePattern->params.empty()) {
                        payload =
                            scrutineePattern->params.front();
                    }
                    setEnvPattern(bound, payload);
                    branchEnv[binding] = bound;
                }
                processBlock(branch.body.get(), branchEnv, returns,
                             selfType);
                pairBranches.pop_back();
                for (const auto& binding : branch.bindings) {
                    branchEnv.erase(binding);
                }
                mergeEnv(env, branchEnv);
            }
        } else if (const auto* scope =
                       dynamic_cast<const ScopeStmt*>(stmt)) {
            processBlock(scope->body.get(), env, returns, selfType);
        } else if (dynamic_cast<const RawStmt*>(stmt)) {
            // Raw code may retarget any carrier it can name.
            for (auto& [name, value] : env) {
                (void)name;
                value.prov = unknownProvenance();
            }
            if (!effectStack.empty() && suppressEffects == 0) {
                effectStack.back().effects.unknown = true;
            }
            if (pairActive()) {
                pairStack.back().unknown = true;
            }
            returns.push_back(unknownProvenance());
        } else if (const auto* exprStmt =
                       dynamic_cast<const ExprStmt*>(stmt)) {
            Provenance value =
                classify(exprStmt->expr.get(), env, returns, selfType);
            if (isLast) {
                if (closureBody) {
                    value = closureReturnValue(
                        value, exprStmt->expr.get(), env,
                        selfType);
                }
                tail = value;
            }
        } else if (const auto* nested =
                       dynamic_cast<const BlockStmt*>(stmt)) {
            processBlock(nested, env, returns, selfType);
        }
    }
    for (auto it = env.begin(); it != env.end();) {
        if (!snapshot.contains(it->first) ||
            boundHere.contains(it->first)) {
            const auto saved = snapshot.find(it->first);
            if (saved == snapshot.end()) {
                it = env.erase(it);
                continue;
            }
            it->second = saved->second;
        }
        ++it;
    }
    return tail;
}
} // namespace workspace_detail

} // namespace claw::workspace
