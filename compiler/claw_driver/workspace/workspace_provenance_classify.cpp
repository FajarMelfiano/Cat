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


void BodyProvenance::collectFreeExpr(const Expr* expr,
                     std::set<std::string> bound,
                     ClosureFreeVars& out) const {
    if (!expr) {
        return;
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(expr)) {
        if (!bound.contains(ident->name)) {
            out.names.insert(ident->name);
        }
        return;
    }
    if (const auto* closure =
            dynamic_cast<const ClosureExpr*>(expr)) {
        for (const auto& param : closure->params) {
            bound.insert(param.name);
        }
        collectFreeExpr(closure->bodyExpr.get(), bound, out);
        collectFreeBlock(closure->bodyBlock.get(), bound, out);
        return;
    }
    if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
        // A storing builtin or any call handing a free
        // `ref mut` place to a callee may store into it
        // when the closure is called.
        for (const auto& arg : call->args) {
            if (const auto* borrow =
                    dynamic_cast<const BorrowExpr*>(arg.get());
                borrow && borrow->isMutable &&
                !placeRootName(borrow->target.get()).empty() &&
                !bound.contains(
                    placeRootName(borrow->target.get()))) {
                out.storesThroughFreePlace = true;
            }
        }
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get())) {
            const std::string root =
                placeRootName(member->object.get());
            if (!root.empty() && !bound.contains(root) &&
                (member->member == "push" ||
                 member->member == "try_push" ||
                 member->member == "insert" ||
                 member->member == "replace" ||
                 member->member == "alloc" ||
                 member->member == "try_alloc")) {
                out.storesThroughFreePlace = true;
            }
        }
        collectFreeExpr(call->callee.get(), bound, out);
        for (const auto& arg : call->args) {
            collectFreeExpr(arg.get(), bound, out);
        }
        return;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        collectFreeExpr(member->object.get(), bound, out);
        return;
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(expr)) {
        collectFreeExpr(index->object.get(), bound, out);
        collectFreeExpr(index->index.get(), bound, out);
        return;
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(expr)) {
        collectFreeExpr(borrow->target.get(), bound, out);
        return;
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        collectFreeExpr(binary->left.get(), bound, out);
        collectFreeExpr(binary->right.get(), bound, out);
        return;
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr)) {
        collectFreeExpr(unary->operand.get(), bound, out);
        return;
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            collectFreeExpr(element.get(), bound, out);
        }
        return;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            collectFreeExpr(element.get(), bound, out);
        }
        return;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const auto& field : shape->fields) {
            collectFreeExpr(field.value.get(), bound, out);
        }
        return;
    }
    if (const auto* fstring =
            dynamic_cast<const FStringExpr*>(expr)) {
        for (const auto& part : fstring->parts) {
            collectFreeExpr(part.expr.get(), bound, out);
        }
        return;
    }
    if (const auto* ifExpr =
            dynamic_cast<const IfExpr*>(expr)) {
        collectFreeExpr(ifExpr->condition.get(), bound, out);
        collectFreeBlock(ifExpr->thenBlock.get(), bound, out);
        collectFreeBlock(ifExpr->elseBlock.get(), bound, out);
        return;
    }
    if (const auto* pick =
            dynamic_cast<const PickExpr*>(expr)) {
        collectFreeExpr(pick->value.get(), bound, out);
        for (const auto& branch : pick->branches) {
            std::set<std::string> branchBound = bound;
            for (const auto& binding : branch.bindings) {
                branchBound.insert(binding);
            }
            collectFreeBlock(branch.body.get(), branchBound, out);
        }
        return;
    }
}


void BodyProvenance::collectFreeBlock(const BlockStmt* block,
                      std::set<std::string> bound,
                      ClosureFreeVars& out) const {
    if (!block) {
        return;
    }
    for (const auto& stmtPtr : block->statements) {
        const Stmt* stmt = stmtPtr.get();
        if (const auto* bind =
                dynamic_cast<const BindingStmt*>(stmt)) {
            collectFreeExpr(bind->value.get(), bound, out);
            bound.insert(bind->name);
        } else if (const auto* tryStmt =
                       dynamic_cast<const TryStmt*>(stmt)) {
            collectFreeExpr(tryStmt->expr.get(), bound, out);
            bound.insert(tryStmt->name);
            if (!tryStmt->failName.empty()) {
                std::set<std::string> failBound = bound;
                failBound.insert(tryStmt->failName);
                collectFreeBlock(tryStmt->failBlock.get(),
                                 failBound, out);
            } else {
                collectFreeBlock(tryStmt->failBlock.get(), bound,
                                 out);
            }
        } else if (const auto* assign =
                       dynamic_cast<const AssignStmt*>(stmt)) {
            collectFreeExpr(assign->value.get(), bound, out);
            const std::string root =
                placeRootName(assign->target.get());
            if (!root.empty() && !bound.contains(root)) {
                out.names.insert(root);
                if (dynamic_cast<const IdentExpr*>(
                        assign->target.get())) {
                    out.assignments.emplace_back(
                        root, assign->value.get());
                } else {
                    out.storesThroughFreePlace = true;
                }
            }
            collectFreeExpr(assign->target.get(), bound, out);
        } else if (const auto* ret =
                       dynamic_cast<const ReturnStmt*>(stmt)) {
            collectFreeExpr(ret->value.get(), bound, out);
        } else if (const auto* ifStmt =
                       dynamic_cast<const IfStmt*>(stmt)) {
            collectFreeExpr(ifStmt->condition.get(), bound, out);
            collectFreeBlock(ifStmt->thenBlock.get(), bound, out);
            collectFreeBlock(ifStmt->elseBlock.get(), bound, out);
        } else if (const auto* loop =
                       dynamic_cast<const LoopStmt*>(stmt)) {
            collectFreeExpr(loop->condition.get(), bound, out);
            collectFreeBlock(loop->body.get(), bound, out);
        } else if (const auto* scan =
                       dynamic_cast<const ScanStmt*>(stmt)) {
            collectFreeExpr(scan->iterable.get(), bound, out);
            std::set<std::string> bodyBound = bound;
            bodyBound.insert(scan->itemName);
            if (!scan->indexName.empty()) {
                bodyBound.insert(scan->indexName);
            }
            collectFreeBlock(scan->body.get(), bodyBound, out);
        } else if (const auto* pick =
                       dynamic_cast<const PickStmt*>(stmt)) {
            collectFreeExpr(pick->value.get(), bound, out);
            for (const auto& branch : pick->branches) {
                std::set<std::string> branchBound = bound;
                for (const auto& binding : branch.bindings) {
                    branchBound.insert(binding);
                }
                collectFreeBlock(branch.body.get(), branchBound,
                                 out);
            }
        } else if (const auto* scope =
                       dynamic_cast<const ScopeStmt*>(stmt)) {
            collectFreeBlock(scope->body.get(), bound, out);
        } else if (dynamic_cast<const RawStmt*>(stmt)) {
            out.hasRaw = true;
        } else if (const auto* exprStmt =
                       dynamic_cast<const ExprStmt*>(stmt)) {
            collectFreeExpr(exprStmt->expr.get(), bound, out);
        } else if (const auto* nested =
                       dynamic_cast<const BlockStmt*>(stmt)) {
            collectFreeBlock(nested, bound, out);
        }
    }
}


// Provenance of a closure value: the union of its
// captured carrier/fn bindings' provenance. An owning
// (`move`) capture of an owned/plain value contributes
// nothing -- the environment owns it. A borrow capture
// of an owned/plain value keeps the stack environment
// in the value, so its provenance is unproven here and
// semantic analysis rejects its escape by name. A
// captured static Pool claims its root. Assignments to
// captured bindings and stores through captured places
// happen when the closure is called, so they widen the
// environment / unprove the store effects.
Provenance BodyProvenance::classifyClosure(const ClosureExpr* closure,
                           ProvenanceEnv& env,
                           std::vector<Provenance>& returns,
                           const std::string& selfType) {
    ClosureFreeVars freeVars;
    std::set<std::string> bound;
    for (const auto& param : closure->params) {
        bound.insert(param.name);
    }
    collectFreeExpr(closure->bodyExpr.get(), bound, freeVars);
    collectFreeBlock(closure->bodyBlock.get(), bound, freeVars);
    if (freeVars.hasRaw) {
        for (auto& [name, value] : env) {
            (void)name;
            value.prov = unknownProvenance();
        }
        currentStoreUnknown = true;
        return unknownProvenance();
    }
    if (freeVars.storesThroughFreePlace) {
        currentStoreUnknown = true;
    }
    Provenance joined;
    for (const std::string& name : freeVars.names) {
        const auto found = env.find(name);
        if (found == env.end()) {
            if (staticPools.contains(name)) {
                const std::string claim = nominalTypeIdentity(
                    context.moduleName, name);
                joined.staticClaims.insert(claim);
                joined.expr.staticClaims.insert(claim);
            }
            continue;
        }
        const bool carries =
            found->second.typePattern.has_value() &&
            patternMayCarry(*found->second.typePattern);
        const bool tracked = carries ||
            !found->second.prov.sources.empty() ||
            !found->second.prov.staticClaims.empty() ||
            found->second.prov.unknown;
        if (!tracked) {
            if (!closure->isMove) {
                // Borrow environment over an owned/plain
                // capture: escape is rejected by name in
                // the defining module; stay unproven.
                joined = joinProvenance(joined,
                                        unknownProvenance());
            }
            continue;
        }
        joined = joinProvenance(joined, found->second.prov);
    }
    for (const auto& [name, value] : freeVars.assignments) {
        const auto found = env.find(name);
        if (found != env.end()) {
            found->second.prov = joinProvenance(
                found->second.prov,
                classify(value, env, returns, selfType));
        }
    }
    return joined;
}


Provenance BodyProvenance::classify(const Expr* expr, ProvenanceEnv& env,
                    std::vector<Provenance>& returns,
                    const std::string& selfType) {
    if (!expr) {
        return unknownProvenance();
    }
    if (dynamic_cast<const StringExpr*>(expr)) {
        return Provenance{};
    }
    if (const auto* fstring =
            dynamic_cast<const FStringExpr*>(expr)) {
        for (const FStringPart& part : fstring->parts) {
            if (part.expr) {
                classify(part.expr.get(), env, returns,
                         selfType);
            }
        }
        return Provenance{};
    }
    if (dynamic_cast<const BoolExpr*>(expr) ||
        dynamic_cast<const IntExpr*>(expr) ||
        dynamic_cast<const FloatExpr*>(expr) ||
        dynamic_cast<const CharExpr*>(expr)) {
        Provenance result;
        result.unknown = true;
        result.exprKnown = false;
        return result;
    }
    if (const auto* closure =
            dynamic_cast<const ClosureExpr*>(expr)) {
        // Union (integration batch 32): the closure value
        // carries both summaries. Its implicit
        // provenance is the captured bindings'
        // may-set (classifyClosure: which source
        // parameters it may borrow from, which
        // static Pools it claims); its nested claim
        // summary comes from analyzing the body
        // (a closure returning a claiming closure
        // claims one depth deeper, a closure
        // returning a claimed view claims at
        // depth 1). Effects inside the body happen
        // when it is called, not when it is
        // created, so they do not count as this
        // body's effects, and neither do the
        // captured-assignment right-hand sides
        // classifyClosure widens with.
        ++suppressEffects;
        Provenance captured = classifyClosure(
            closure, env, returns, selfType);
        --suppressEffects;
        ProvenanceEnv bodyEnv = env;
        std::set<std::string> ownPlaceholderIds;
        for (size_t i = 0; i < closure->params.size();
             ++i) {
            const ClosureParam& param =
                closure->params[i];
            EnvValue value;
            value.prov = unknownProvenance();
            FnClaimSummary::ClaimDep seed;
            seed.input = i;
            seed.identityPlaceholder = true;
            seed.placeholderId =
                "closure-param:" +
                std::to_string(
                    reinterpret_cast<uintptr_t>(
                        closure)) +
                ":" + param.name;
            ownPlaceholderIds.insert(seed.placeholderId);
            // Provenance stays unknown (the captured
            // sources are the actual closure's), but
            // the claim summary is the symbolic seed,
            // not unknown.
            value.prov.claim = FnClaimSummary{};
            value.prov.event = FnClaimSummary{};
            value.prov.claim.callDeps[""][1].insert(
                std::move(seed));
            setEnvPattern(value,
                          patternOf(param.type.get()));
            bodyEnv[param.name] = value;
        }
        FnClaimSummary claim;
        ++suppressEffects;
        ++closureReturnDepth;
        closureClaimSinks.push_back(
            ClosureClaimSink{suppressEffects, {}});
        if (closure->bodyExpr) {
            const Provenance body = classify(
                closure->bodyExpr.get(), bodyEnv, returns,
                selfType);
            const auto pattern = inferTypePattern(
                closure->bodyExpr.get(), bodyEnv, selfType);
            if (!pattern.has_value() ||
                patternMayHoldFn(*pattern)) {
                unionClaimSummary(
                    claim,
                    shiftedUpClaimSummary(body.claim));
            }
            // The claim event the body makes when
            // called counts whatever it returns: a
            // scalar-returning claimer claims at
            // depth 1 exactly as a view-returning
            // one does.
            unionClaimSummary(claim, body.event);
        } else if (closure->bodyBlock) {
            std::vector<Provenance> closureReturns;
            const auto tail = processBlock(
                closure->bodyBlock.get(), bodyEnv,
                closureReturns, selfType, true);
            for (const Provenance& part : closureReturns) {
                unionClaimSummary(claim, part.claim);
                unionClaimSummary(claim, part.event);
            }
            if (tail.has_value()) {
                unionClaimSummary(claim, tail->claim);
                unionClaimSummary(claim, tail->event);
            }
            if (closureReturns.empty() && !tail.has_value()) {
                claim = unknownClaimSummary();
            }
        } else {
            claim = unknownClaimSummary();
        }
        const std::set<std::string> bodyClaimRoots =
            closureClaimSinks.back().roots;
        closureClaimSinks.pop_back();
        if (!bodyClaimRoots.empty() && !claim.unknown) {
            claim.claims[""][1].insert(bodyClaimRoots.begin(),
                                       bodyClaimRoots.end());
        }
        routeClosureClaimDeps(claim, ownPlaceholderIds);
        --closureReturnDepth;
        --suppressEffects;
        // A closure body may assign a captured
        // binding when called later: the binding's
        // claim summary and live claims union what
        // the body may have stored. Its borrow
        // provenance keeps the widening
        // classifyClosure already joined from the
        // assignment right-hand sides, so an exact
        // source set proven before the closure
        // stays exact after it.
        for (auto& [name, value] : env) {
            const auto bodyFound = bodyEnv.find(name);
            if (bodyFound == bodyEnv.end()) {
                continue;
            }
            unionClaimSummary(
                value.prov.claim,
                bodyFound->second.prov.claim);
            unionClaimSummary(
                value.prov.event,
                bodyFound->second.prov.event);
            for (const auto& [key, count] :
                 bodyFound->second.liveClaims) {
                size_t& stored = value.liveClaims[key];
                stored = std::max(stored, count);
                const auto keyFound =
                    bodyFound->second.liveClaimKeys.find(
                        key);
                if (keyFound !=
                    bodyFound->second.liveClaimKeys.end()) {
                    value.liveClaimKeys[key] =
                        keyFound->second;
                }
            }
        }
        // Creating the closure makes no claim
        // event, and a captured closure's own
        // summary is not this value's: only the
        // body-derived summary above is, shifted
        // by the call that runs the body.
        captured.claim = claim;
        captured.event = FnClaimSummary{};
        captured.eventCounts.clear();
        captured.eventKeys.clear();
        captured.eventPairs.clear();
        return captured;
    }
    if (const auto* ident = dynamic_cast<const IdentExpr*>(expr)) {
        const auto found = env.find(ident->name);
        if (found != env.end()) {
            return found->second.prov;
        }
        if (statics.contains(ident->name) || ident->name == "None") {
            // A static Pool named in a view exclusively
            // claims its root; a scalar/text static is
            // shared and borrows no owner.
            Provenance result;
            if (staticPools.contains(ident->name)) {
                const std::string claim = nominalTypeIdentity(
                    context.moduleName, ident->name);
                result.staticClaims.insert(claim);
                result.expr.staticClaims.insert(claim);
                result.event.claims[""][1].insert(claim);
                EffectKey key;
                key.kind = EffectKey::Kind::Root;
                key.root = claim;
                addEventCount(result, key, 1);
            }
            return result;
        }
        return unknownProvenance();
    }
    if (const auto* member = dynamic_cast<const MemberExpr*>(expr)) {
        Provenance object =
            classify(member->object.get(), env, returns, selfType);
        object.claim = claimSummaryAtPath(
            object.claim, "." + member->member);
        object.event = FnClaimSummary{};
        object.eventCounts.clear();
        object.eventKeys.clear();
        if (!object.expr.selfPaths.empty()) {
            const std::string root =
                placeRootName(member->object.get());
            const auto found = env.find(root);
            if (!root.empty() && found != env.end() &&
                !found->second.paramIndex.has_value()) {
                object.expr.localPaths[root].insert(
                    object.expr.selfPaths.begin(),
                    object.expr.selfPaths.end());
            } else if (found != env.end() &&
                       found->second.paramIndex
                           .has_value()) {
                const size_t place =
                    *found->second.paramIndex;
                object.sources.insert(place);
                object.expr.params.insert(place);
                object.expr.paramPaths[place].insert(
                    object.expr.selfPaths.begin(),
                    object.expr.selfPaths.end());
            }
            object.expr.selfPaths.clear();
        }
        return object;
    }
    if (const auto* index = dynamic_cast<const IndexExpr*>(expr)) {
        Provenance object =
            classify(index->object.get(), env, returns, selfType);
        classify(index->index.get(), env, returns, selfType);
        std::optional<size_t> literalIndex;
        if (const auto* literal =
                dynamic_cast<const IntExpr*>(
                    index->index.get());
            literal && !literal->value.empty() &&
            std::all_of(literal->value.begin(),
                        literal->value.end(),
                        [](char c) {
                            return c >= '0' && c <= '9';
                        })) {
            literalIndex = static_cast<size_t>(
                std::stoull(literal->value));
        }
        object.claim = claimSummaryAtElement(
            object.claim, literalIndex);
        object.event = FnClaimSummary{};
        object.eventCounts.clear();
        object.eventKeys.clear();
        return object;
    }
    if (const auto* borrow = dynamic_cast<const BorrowExpr*>(expr)) {
        Provenance result = classify(
            borrow->target.get(), env, returns, selfType);
        const std::string root =
            placeRootName(borrow->target.get());
        const auto found = env.find(root);
        if (!root.empty() && found != env.end() &&
            !found->second.paramIndex.has_value()) {
            std::vector<std::string> placePath;
            for (const Expr* place =
                     borrow->target.get();
                 place;) {
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            place)) {
                    placePath.insert(placePath.begin(),
                                     member->member);
                    place = member->object.get();
                } else if (const auto* index =
                               dynamic_cast<
                                   const IndexExpr*>(
                                   place)) {
                    placePath.insert(placePath.begin(),
                                     "[]");
                    place = index->object.get();
                } else if (const auto* inner =
                               dynamic_cast<
                                   const BorrowExpr*>(
                                   place)) {
                    place = inner->target.get();
                } else {
                    break;
                }
            }
            result.expr.localPaths[root].insert(placePath);
        }
        return result;
    }
    if (const auto* ifExpr = dynamic_cast<const IfExpr*>(expr)) {
        classify(ifExpr->condition.get(), env, returns, selfType);
        const ProvenanceEnv base = env;
        Provenance joined;
        bool any = false;
        bool tailMissing = false;
        size_t branchIndex = 0;
        for (const BlockStmt* branch :
             {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
            if (!branch) {
                ++branchIndex;
                continue;
            }
            ProvenanceEnv branchEnv = base;
            pairBranches.emplace_back(ifExpr, branchIndex++,
                                      pairLoops);
            const auto tail =
                processBlock(branch, branchEnv, returns, selfType);
            pairBranches.pop_back();
            // Assignments to outer carriers inside the
            // branch survive it on that path; every branch
            // must be walked before the unknown verdict
            // (adversarial audit (integration batch 26)).
            mergeEnv(env, branchEnv);
            if (!tail.has_value()) {
                tailMissing = true;
                continue;
            }
            joined = joinProvenance(joined, *tail);
            any = true;
        }
        return any && !tailMissing ? joined
                                    : unknownProvenance();
    }
    if (const auto* pick = dynamic_cast<const PickExpr*>(expr)) {
        const Provenance scrutinee =
            classify(pick->value.get(), env, returns, selfType);
        const auto scrutineePattern =
            inferTypePattern(pick->value.get(), env, selfType);
        const ProvenanceEnv base = env;
        Provenance joined;
        bool tailMissing = false;
        size_t branchIndex = 0;
        for (const auto& branch : pick->branches) {
            if (!branch.body) {
                tailMissing = true;
                ++branchIndex;
                continue;
            }
            ProvenanceEnv branchEnv = base;
            pairBranches.emplace_back(pick, branchIndex++,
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
                    payload = scrutineePattern->params.front();
                }
                setEnvPattern(bound, payload);
                branchEnv[binding] = bound;
            }
            const auto tail =
                processBlock(branch.body.get(), branchEnv, returns,
                             selfType);
            pairBranches.pop_back();
            for (const auto& binding : branch.bindings) {
                branchEnv.erase(binding);
            }
            mergeEnv(env, branchEnv);
            if (!tail.has_value()) {
                tailMissing = true;
                continue;
            }
            joined = joinProvenance(joined, *tail);
        }
        return pick->branches.empty() || tailMissing
            ? unknownProvenance()
            : joined;
    }
    if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
        Provenance result =
            classifyCall(call, env, returns, selfType);
        recordClaimEvent(result, env);
        return result;
    }
    if (const auto* tuple = dynamic_cast<const TupleExpr*>(expr)) {
        Provenance joined;
        FnClaimSummary claim;
        for (size_t i = 0; i < tuple->elements.size(); ++i) {
            const Provenance element = classify(
                tuple->elements[i].get(), env, returns, selfType);
            unionClaimSummary(
                claim,
                prefixedClaimSummary(
                    element.claim, "." + std::to_string(i)));
            joined = joinProvenance(joined, element, true);
        }
        joined.claim = claim;
        recordClaimEvent(joined, env);
        return joined;
    }
    if (const auto* array = dynamic_cast<const ArrayExpr*>(expr)) {
        Provenance joined;
        FnClaimSummary claim;
        for (size_t i = 0; i < array->elements.size();
             ++i) {
            const Provenance value = classify(
                array->elements[i].get(), env, returns,
                selfType);
            const std::string prefix =
                array->isSet || array->isMap
                    ? "[]"
                    : "[]" + std::to_string(i);
            unionClaimSummary(
                claim,
                prefixedClaimSummary(value.claim, prefix));
            joined = joinProvenance(joined, value, true);
        }
        joined.claim = claim;
        recordClaimEvent(joined, env);
        return joined;
    }
    if (const auto* shape = dynamic_cast<const ShapeInitExpr*>(expr)) {
        Provenance joined;
        FnClaimSummary claim;
        for (const auto& field : shape->fields) {
            const Provenance value = classify(
                field.value.get(), env, returns, selfType);
            unionClaimSummary(
                claim,
                prefixedClaimSummary(value.claim,
                                     "." + field.name));
            joined = joinProvenance(joined, value, true);
        }
        joined.claim = claim;
        recordClaimEvent(joined, env);
        return joined;
    }
    if (const auto* binary = dynamic_cast<const BinaryExpr*>(expr)) {
        Provenance result =
            classifyBinary(binary, env, returns, selfType);
        recordClaimEvent(result, env);
        return result;
    }
    if (const auto* unary = dynamic_cast<const UnaryExpr*>(expr)) {
        Provenance operand =
            classify(unary->operand.get(), env, returns, selfType);
        operand.claim = FnClaimSummary{};
        operand.event = FnClaimSummary{};
        operand.eventCounts.clear();
        operand.eventKeys.clear();
        return operand;
    }
    Provenance result = unknownProvenance();
    const auto pattern =
        inferTypePattern(expr, env, selfType);
    if (pattern.has_value() && !patternMayHoldFn(*pattern)) {
        result.claim = FnClaimSummary{};
    }
    if (pattern.has_value() &&
        !patternCarriesBorrow(*pattern)) {
        result.event = FnClaimSummary{};
    }
    return result;
}


Provenance BodyProvenance::classifyBinary(const BinaryExpr* binary,
                          ProvenanceEnv& env,
                          std::vector<Provenance>& returns,
                          const std::string& selfType) {
    Provenance left =
        classify(binary->left.get(), env, returns, selfType);
    if (binary->op == "and" || binary->op == "or") {
        // The right operand may not execute; its
        // assignments merge with the pre-operand state.
        ProvenanceEnv rightEnv = env;
        const Provenance right =
            classify(binary->right.get(), rightEnv, returns,
                     selfType);
        mergeEnv(env, rightEnv);
        Provenance joined = joinProvenance(left, right);
        joined.claim = FnClaimSummary{};
        joined.event = FnClaimSummary{};
        joined.eventCounts.clear();
        joined.eventKeys.clear();
        return joined;
    }
    const Provenance right =
        classify(binary->right.get(), env, returns, selfType);
    const std::string methodName =
        binary->op == "+"   ? "add"
        : binary->op == "-" ? "sub"
        : binary->op == "*" ? "mul"
        : binary->op == "/" ? "div"
                            : "";
    if (!methodName.empty()) {
        // An operator is an implicit method call: record
        // the same term the explicit call records, so a
        // bound operator's subset narrows per
        // instantiation instead of joining both operands
        // forever.
        const auto leftPattern =
            inferTypePattern(binary->left.get(), env, selfType);
        const auto rightPattern =
            inferTypePattern(binary->right.get(), env, selfType);
        if (leftPattern.has_value() && leftPattern->isGeneric) {
            const BorrowContract* contract = nullptr;
            if (const BoundInfo* bound = boundProviding(
                    leftPattern->name, methodName, contract)) {
                recordPairUnknownCall(
                    {left, right},
                    {binary->left.get(), binary->right.get()},
                    {leftPattern, rightPattern}, env);
                return dispatchTerm(*bound, *contract, methodName,
                                    *leftPattern, left, {right});
            }
        } else if (leftPattern.has_value()) {
            const auto siblings =
                methods.find(leftPattern->name + "." + methodName);
            if (siblings != methods.end() &&
                siblings->second.size() == 1) {
                const ProveResult proven =
                    proveSibling(siblings->second.front());
                if (proven.fnConflictProven &&
                    !visiting.contains(
                        siblings->second.front().fn)) {
                    recordPairProvenCall(
                        proven.fnConflictPairs,
                        proven.fnMutatedPaths, {left, right},
                        {binary->left.get(),
                         binary->right.get()},
                        {leftPattern, rightPattern}, env);
                } else {
                    recordPairUnknownCall(
                        {left, right},
                        {binary->left.get(),
                         binary->right.get()},
                        {leftPattern, rightPattern}, env);
                }
                return siblingTerm(
                    siblings->second.front(), true, left, {right},
                    leftPattern, {rightPattern}, nullptr);
            }
            if (const auto* imported = importedMethod(
                    *leftPattern, methodName)) {
                if (imported->fnConflictProven) {
                    recordPairProvenCall(
                        imported->fnConflictPairs,
                        imported->fnMutatedPaths, {left, right},
                        {binary->left.get(),
                         binary->right.get()},
                        {leftPattern, rightPattern}, env);
                } else {
                    recordPairUnknownCall(
                        {left, right},
                        {binary->left.get(),
                         binary->right.get()},
                        {leftPattern, rightPattern}, env);
                }
                return importedTerm(*imported, true, left, {right},
                                    leftPattern, {rightPattern},
                                    nullptr);
            }
        }
    }
    Provenance joined = joinProvenance(left, right);
    joined.claim = FnClaimSummary{};
    joined.event = FnClaimSummary{};
    joined.eventCounts.clear();
    joined.eventKeys.clear();
    return joined;
}


// The one imported method matching this receiver
// pattern and name, by nominal identity when both sides
// carry one. Nullptr when none or several distinct
// declarations match: the walk then joins candidates.
const FunctionSignature* BodyProvenance::importedMethod(
    const ResolvedType& receiverPattern,
    const std::string& methodName) const {
    const FunctionSignature* found = nullptr;
    for (const auto& signature : context.importedMethods) {
        if (!signature.receiverType.has_value() ||
            signature.identity.empty()) {
            continue;
        }
        const size_t dot = signature.identity.rfind('.');
        if (dot == std::string::npos ||
            signature.identity.substr(dot + 1) != methodName) {
            continue;
        }
        const ResolvedType& pattern = *signature.receiverType;
        const bool matches =
            !pattern.nominalIdentity.empty() &&
                    !receiverPattern.nominalIdentity.empty()
                ? pattern.nominalIdentity ==
                      receiverPattern.nominalIdentity
                : canonicalHead(pattern.name) ==
                      canonicalHead(receiverPattern.name);
        if (!matches) {
            continue;
        }
        if (found && found->identity != signature.identity) {
            return nullptr;
        }
        found = &signature;
    }
    return found;
}


// Provenance of a closure call's result (union
// integration batch 32): the result may borrow from the
// closure value's own captures and from every
// provenance-carrying argument, so its implicit
// provenance is that union -- a parameter maker
// `wrap(m) { return m() }` borrows from `m`, exactly
// as returning `m` itself would. An input whose
// provenance is unproven poisons the result; the
// export summary then falls back conservatively,
// never to a guessed source. `inputs[0]` is the
// closure value (or its holder), the rest arguments.
Provenance BodyProvenance::closureCallProvenance(
    const std::vector<Provenance>& inputs,
    const std::vector<std::optional<ResolvedType>>& patterns) {
    Provenance result;
    for (size_t i = 0; i < inputs.size(); ++i) {
        const bool carries =
            i == 0 || i >= patterns.size() ||
            !patterns[i].has_value() ||
            patternMayCarry(*patterns[i]);
        if (!carries) {
            continue;
        }
        if (inputs[i].unknown) {
            result.unknown = true;
            result.exprKnown = false;
        }
        result.sources.insert(inputs[i].sources.begin(),
                              inputs[i].sources.end());
        result.staticClaims.insert(
            inputs[i].staticClaims.begin(),
            inputs[i].staticClaims.end());
        if (result.exprKnown && inputs[i].exprKnown) {
            result.expr = unionViewSources(
                std::move(result.expr), inputs[i].expr);
        } else {
            result.exprKnown = false;
            result.expr = ViewSourceExpr{};
        }
    }
    return result;
}
} // namespace workspace_detail

} // namespace claw::workspace
