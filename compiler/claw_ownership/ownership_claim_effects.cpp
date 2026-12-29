#include "claw_ownership/ownership_claim_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cstdint>

namespace claw::frontend {

using namespace ownership_detail;

// Record a binding/place summary from an adopted value:
// union across paths, unknown poisons and never
// downgrades, exactly as the literal-claim record did.
void OwnershipChecker::recordClaimSummary(
    const std::string& key, const std::string& name,
    const Summary& summary) {
    // An unknown summary still carries its proven
    // claims: store and union them (the unknown flag
    // rides along) instead of erasing the binding's
    // summary, or a known claim root merging with an
    // unknown side vanishes before it can stamp.
    if (!name.empty()) {
        Summary& stored = claimSummaryByName[name];
        unionClaimSummary(stored, summary);
    }
    if (key.empty()) {
        return;
    }
    if (summary.unknown) {
        claimSummaryUnknownKeys.insert(key);
    }
    {
        Summary& stored = claimSummaryByKey[key];
        unionClaimSummary(stored, summary);
    }
    // Decompose place paths so `holder.f` resolves
    // directly from its place key.
    std::set<std::string> paths;
    for (const auto& [path, byDepth] : summary.claims) {
        (void)byDepth;
        if (!path.empty()) {
            paths.insert(path);
        }
    }
    for (const auto& [path, byDepth] : summary.paramDeps) {
        (void)byDepth;
        if (!path.empty()) {
            paths.insert(path);
        }
    }
    for (const auto& [path, byDepth] : summary.callDeps) {
        (void)byDepth;
        if (!path.empty()) {
            paths.insert(path);
        }
    }
    for (const std::string& path : paths) {
        const std::string placeKey = key + "|" + path;
        if (summary.unknown) {
            claimSummaryUnknownKeys.insert(placeKey);
        }
        Summary& stored = claimSummaryByKey[placeKey];
        unionClaimSummary(stored, claimSummaryAtPath(summary, path));
    }
}

// Static roots the value of `expr` already holds
// claimed when handed over. Three proven spellings of
// the same fact are unioned: the candidate may-set's
// static tokens (a take handle, a forwarding call
// whose source is one, a carrier of one), the claim
// event obtaining the value (a `claim()` result, a
// closure call returning the handle, a branch merge),
// and the guard tokens a binding carries (a local
// handle, a container a helper stored one into, a
// parameter this recheck seeded). A claiming closure
// value itself holds nothing yet: its candidate set
// names no static root and its claim event is the
// call, not the value, so it contributes nothing --
// seeding it as held would reject the one legal
// claim through it. Unknown provenance contributes
// nothing either; it is never guessed.
std::set<std::string> OwnershipChecker::heldClaimRootsOf(
    const Expr* expr) const {
    std::set<std::string> roots;
    if (!expr) {
        return roots;
    }
    const std::string prefix = "static:";
    const auto addToken = [&](const BorrowToken& token) {
        if (token.rootBindingIdentity.rfind(prefix, 0) == 0) {
            roots.insert(
                token.rootBindingIdentity.substr(prefix.size()));
        }
    };
    // Only a value that can carry a handle holds a
    // claim: a scalar read off a handle (`claim().len()`)
    // is dead before the callee runs, however the
    // candidate set spells its provenance.
    const ResolvedType type = typeOfExpr(expr);
    // A callable value (a closure, a maker result, a
    // container/field of closures) claims when called,
    // not by being handed over: its static candidate
    // token guards the root for the call result, and
    // counting it as held would reject the one legal
    // claim through it beside a different handle. Its
    // handle-carrying parts still count through the
    // literal recursion below, and a binding whose
    // closure already captured a taken handle counts
    // through its capture guard in the ident branch:
    // that claim is already held, not a future claim.
    const bool callableOnly = typeContainsFnDeep(type);
    const bool mayHold = !callableOnly &&
        (type.isView() || type.isGeneric ||
         type.isUnknown() || isBorrowCarrierType(type) ||
         dynamic_cast<const ShapeInitExpr*>(expr) ||
         dynamic_cast<const TupleExpr*>(expr) ||
         dynamic_cast<const ArrayExpr*>(expr) ||
         (semantic && semantic->lookupShapeForType(type)));
    if (mayHold) {
        if (const auto candidates = borrowCandidateSet(
                const_cast<Expr*>(expr))) {
            for (const BorrowToken& token : *candidates) {
                addToken(token);
            }
        }
        ClaimEnv env;
        const Summary event = claimEventSummaryIn(expr, env, 0);
        if (!event.unknown) {
            const Summary resolved =
                resolveClaimDispatches(event);
            if (!resolved.unknown) {
                for (const std::string& root :
                     rootsAtClaimDepth(resolved, 1)) {
                    roots.insert(root);
                }
            }
        }
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(expr)) {
        const auto found = varStates.find(ident->name);
        if (found != varStates.end()) {
            if (mayHold &&
                found->second.lexicalBorrow.has_value()) {
                addToken(*found->second.lexicalBorrow);
            }
            for (const std::string& key :
                 {ident->backendBindingKey,
                  found->second.backendBindingKey.str()}) {
                if (key.empty()) {
                    continue;
                }
                for (const auto& [ownerName, ownerState] :
                     varStates) {
                    (void)ownerName;
                    for (const BorrowToken& active :
                         ownerState.activeBorrows) {
                        if (active.carrierBindingKey != key) {
                            continue;
                        }
                        // A fn-deep binding (a shape or
                        // container of closures, a reader
                        // closure) may already hold a
                        // taken handle through a capture:
                        // its capture guard names the
                        // captured binding, unlike the
                        // candidate token a claiming
                        // closure carries for its future
                        // claim, and unlike a held-claim
                        // seed this recheck planted on a
                        // parameter. Only those two held
                        // spellings count for a callable
                        // value; counting every guard
                        // would seed a claiming closure
                        // as holding its own future claim
                        // and reject its one legal call.
                        if (mayHold ||
                            !active.captureSourceName.empty() ||
                            active.heldClaimGuard) {
                            addToken(active);
                        }
                    }
                }
            }
        }
        return roots;
    }
    // A value built from parts holds what its parts
    // hold: a shape/tuple/array literal carrying a
    // handle in a field/element. A closure literal is
    // not recursed into -- its body's claim is the
    // call's, and its captures are the candidate
    // tokens above.
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            for (const std::string& root :
                 heldClaimRootsOf(field.value.get())) {
                roots.insert(root);
            }
        }
    } else if (const auto* tuple =
                   dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            for (const std::string& root :
                 heldClaimRootsOf(element.get())) {
                roots.insert(root);
            }
        }
    } else if (const auto* array =
                   dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            for (const std::string& root :
                 heldClaimRootsOf(element.get())) {
                roots.insert(root);
            }
        }
    } else if (const auto* borrow =
                   dynamic_cast<const BorrowExpr*>(expr)) {
        for (const std::string& root :
             heldClaimRootsOf(borrow->target.get())) {
            roots.insert(root);
        }
    }
    return roots;
}

// Static roots the caller holds live across this call.
// A root whose only live token guards an argument
// binding at its last use in this very call is not
// held across it: the claim moves into the callee as
// that parameter's held claim, and its liveness
// inside the body (live beside the claim, or dead
// before it) decides -- seeding it live for the whole
// call would reject a sequential body whose handle
// dies before the claim, which compiles and panics
// by the take-once contract in one body.
std::set<std::string> OwnershipChecker::liveClaimRootsForCall(
    const CallExpr* call,
    const std::vector<const Expr*>& inputs) const {
    // Inside a closure literal body the call runs at
    // invocation, not at creation: a handle live in the
    // outer frame now may be dead (or the closure
    // dropped uncalled, `alloc` then `reset`) by then.
    // The closure's claim summary names the root at its
    // invocation depth, and every invocation site --
    // direct, extracted, through a helper parameter, or
    // dispatch -- checks it against the roots live
    // there, so seeding the outer frame's roots here
    // only rejected the legal create/store/drop and
    // call-after-handle forms.
    if (closureBodyDepth > 0) {
        return {};
    }
    std::set<std::string> transferredKeys;
    for (const Expr* input : inputs) {
        const auto* ident =
            dynamic_cast<const IdentExpr*>(input);
        if (!ident || escapingUseNames.contains(ident->name)) {
            continue;
        }
        const auto lastUse = lastUseByName.find(ident->name);
        if (lastUse == lastUseByName.end() ||
            lastUse->second.line != ident->span.line ||
            lastUse->second.column != ident->span.column) {
            continue;
        }
        const auto found = varStates.find(ident->name);
        if (found != varStates.end() &&
            !found->second.backendBindingKey.empty()) {
            transferredKeys.insert(
                found->second.backendBindingKey);
        }
        if (!ident->backendBindingKey.empty()) {
            transferredKeys.insert(ident->backendBindingKey);
        }
    }
    (void)call;
    std::set<std::string> liveRoots;
    const std::string prefix = "static:";
    for (const auto& [name, state] : varStates) {
        (void)name;
        for (const BorrowToken& token : state.activeBorrows) {
            if (token.rootBindingIdentity.rfind(prefix, 0) != 0 ||
                transferredKeys.contains(
                    token.carrierBindingKey)) {
                continue;
            }
            liveRoots.insert(
                token.rootBindingIdentity.substr(prefix.size()));
        }
    }
    return liveRoots;
}

// A callee handed a proven claiming closure through a
// `fn` parameter (or a receiver field) is rechecked with
// that summary seeded on the parameter: two live claims
// through the parameter then conflict at `check` exactly
// as they do in the caller, instead of passing to panic
// at runtime. One claim, and a second claim after the
// first result's last use, stay legal in the recheck
// exactly as in the definition check -- the second still
// panics by the take-once contract, unchanged. Each
// distinct instantiation is rechecked once; the caller's
// checker state is restored whole, and only diagnostics
// survive.
void OwnershipChecker::maybeRecheckClaimInstantiation(
    CallExpr* call, const FunctionSignature* signature,
    const std::optional<MethodSignature>& methodSignature) {
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    if (!sig || sig->identity.empty()) {
        return;
    }
    const auto declIt = fnDeclsByIdentity.find(sig->identity);
    if (declIt == fnDeclsByIdentity.end() || !declIt->second->body) {
        return;
    }
    FnDecl* callee = declIt->second;
    std::vector<const Expr*> inputs;
    if (methodSignature.has_value()) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get())) {
            inputs.push_back(member->object.get());
        }
    }
    for (const auto& arg : call->args) {
        inputs.push_back(arg.get());
    }
    std::unordered_map<std::string, Summary> seed;
    std::unordered_map<std::string, std::set<std::string>>
        heldSeed;
    std::string key = sig->identity;
    bool anyClaims = false;
    bool anyHeld = false;
    for (size_t i = 0; i < inputs.size() && i < callee->params.size();
         ++i) {
        // A handle argument (`pool.take()`, `claim()`)
        // holds its root claimed for as long as the
        // parameter lives in the body: seed it as the
        // parameter's guard, so claiming through
        // another parameter beside it conflicts. The
        // transient argument borrow itself is already
        // released by the time this runs, which is why
        // the caller-held live roots below never saw it.
        const std::set<std::string> held =
            heldClaimRootsOf(inputs[i]);
        if (!held.empty()) {
            anyHeld = true;
            heldSeed[callee->params[i].name] = held;
            key += "|held:" + callee->params[i].name;
            for (const std::string& root : held) {
                key += ":" + root;
            }
        }
        if (!typeContainsFnDeep(typeOfExpr(inputs[i]))) {
            continue;
        }
        const Summary summary =
            resolveClaimDispatches(claimSummaryOf(inputs[i]));
        if (summary.unknown || !summary.hasClaims()) {
            continue;
        }
        anyClaims = true;
        seed[callee->params[i].name] = summary;
        key += "|" + callee->params[i].name;
        for (const auto& [path, byDepth] :
             summary.callDeps) {
            for (const auto& [depth, deps] : byDepth) {
                for (const auto& dep : deps) {
                    key += "|#" + path + ":" +
                        std::to_string(depth) + ":" +
                        dep.path + ":" +
                        std::to_string(dep.input) + "+" +
                        std::to_string(dep.delta) + ":" +
                        dep.placeholderId + ":" +
                        std::to_string(dep.args.size());
                }
            }
        }
        for (const auto& [path, byDepth] :
             summary.paramDeps) {
            for (const auto& [depth, deps] : byDepth) {
                for (const auto& dep : deps) {
                    key += "|@" + path + ":" +
                        std::to_string(depth) + ":" +
                        dep.path + ":" +
                        std::to_string(dep.input) + "+" +
                        std::to_string(dep.delta) + ":" +
                        dep.placeholderId + ":" +
                        std::to_string(dep.args.size());
                }
            }
        }
        for (const auto& [path, byDepth] : summary.claims) {
            for (const auto& [depth, roots] : byDepth) {
                for (const std::string& root : roots) {
                    key += "|" + path + ":" +
                        std::to_string(depth) + ":" + root;
                }
            }
        }
    }
    // A generic instantiation of a body that may claim
    // through a bound dispatch, and any call of a body
    // that may claim while the caller holds a claim
    // live, recheck with those facts seeded: the
    // definition check alone cannot see either.
    const auto bindings =
        claimCallTypeBindings(call, sig, methodSignature);
    bool concreteBindings = !sig->typeParams.empty();
    for (const std::string& param : sig->typeParams) {
        const auto found = bindings.find(param);
        if (found == bindings.end() || found->second.isGeneric ||
            found->second.isUnknown()) {
            concreteBindings = false;
        } else {
            key += "|T:" + param + "=" +
                found->second.describeQualified();
        }
    }
    std::set<std::string> liveRoots =
        liveClaimRootsForCall(call, inputs);
    // A root an argument already holds claimed is
    // guarded by that parameter's seed token, whose
    // liveness inside the body decides: seeding it
    // live for the whole call as well would conflict
    // with the body's own uses of the handle, and
    // would reject a sequential claim after the
    // handle's last use even though the claim result
    // dies before the caller reads its handle again.
    // A claim result escaping to the caller still
    // conflicts with the caller's handle at the
    // binding that receives it.
    for (const auto& [name, held] : heldSeed) {
        (void)name;
        for (const std::string& root : held) {
            liveRoots.erase(root);
        }
    }
    for (const std::string& root : liveRoots) {
        key += "|live:" + root;
    }
    const bool mayClaim = fnMayClaim.contains(sig->identity);
    const bool worthRecheck = anyClaims ||
        (mayClaim && concreteBindings) ||
        (mayClaim && !liveRoots.empty()) ||
        (mayClaim && anyHeld);
    if (!worthRecheck || claimRecheckVisited.contains(key) ||
        claimRecheckVisited.size() >= 256) {
        return;
    }
    claimRecheckVisited.insert(key);

    const auto savedVarStates = varStates;
    const bool savedReachable = pathReachable;
    const auto savedScopes = scopeStack;
    const auto savedResult = ownershipResult;
    const auto savedProvenance = borrowProvenance;
    const auto savedTransient = transientCarrierTokens;
    const auto savedLastUse = lastUseByName;
    const auto savedMentioned = closureMentionedNames;
    const auto savedEscaping = escapingUseNames;
    const auto savedLoopCondition = loopConditionUseNames;
    const auto savedEvents = carrierEventsByName;
    const auto savedNameInfo = carrierNameInfo;
    const auto savedExits = carrierExits;
    const auto savedContexts = carrierContexts;
    const auto savedAltGroups = carrierAltGroups;
    const auto savedStmtSequence = stmtSequence;
    const auto savedStmtContext = stmtContext;
    const auto savedFlowSegmentCache = flowSegmentCache;
    const auto savedFlowChainFailsClosed =
        flowChainFailsClosed;
    const auto savedFlowSharedSegmentCache =
        flowSharedSegmentCache;
    const auto savedReleasedGuards = releasedLexicalGuards;
    const auto savedPending = pendingClosureCaptureFrames;
    const auto savedEnded = endedCaptureSourceIds;
    const auto savedOrphaned = orphanedCaptureTokens;
    const auto savedByName = claimSummaryByName;
    const auto savedByKey = claimSummaryByKey;
    const auto savedUnknownKeys = claimSummaryUnknownKeys;
    const auto savedReturnClaims = closureReturnClaimsByKey;
    const auto savedReturnUnknown = closureReturnClaimUnknownKeys;
    const auto savedEnvKnowledge = closureEnvKnowledgeByKey;
    const auto savedLoopEdges = loopEdgeStack;
    const auto savedRepeatedClaims = repeatedClaimFrames;
    const size_t savedLoopDepth = loopDepth;
    const size_t savedClosureBodyDepth = closureBodyDepth;
    const size_t savedDeadDepth = deadBranchDepth;
    const auto savedTypeBindings = claimTypeBindings;

    pendingParamClaimSeed = seed;
    pendingParamHeldClaimSeed = heldSeed;
    pendingTypeBindingSeed = bindings;
    pendingLiveClaimRoots = liveRoots;
    checkFnDecl(callee);

    varStates = savedVarStates;
    pathReachable = savedReachable;
    scopeStack = savedScopes;
    ownershipResult = savedResult;
    borrowProvenance = savedProvenance;
    transientCarrierTokens = savedTransient;
    lastUseByName = savedLastUse;
    closureMentionedNames = savedMentioned;
    escapingUseNames = savedEscaping;
    loopConditionUseNames = savedLoopCondition;
    carrierEventsByName = savedEvents;
    carrierNameInfo = savedNameInfo;
    carrierExits = savedExits;
    carrierContexts = savedContexts;
    carrierAltGroups = savedAltGroups;
    stmtSequence = savedStmtSequence;
    stmtContext = savedStmtContext;
    flowSegmentCache = savedFlowSegmentCache;
    flowChainFailsClosed = savedFlowChainFailsClosed;
    flowSharedSegmentCache =
        savedFlowSharedSegmentCache;
    releasedLexicalGuards = savedReleasedGuards;
    pendingClosureCaptureFrames = savedPending;
    endedCaptureSourceIds = savedEnded;
    orphanedCaptureTokens = savedOrphaned;
    claimSummaryByName = savedByName;
    claimSummaryByKey = savedByKey;
    claimSummaryUnknownKeys = savedUnknownKeys;
    closureReturnClaimsByKey = savedReturnClaims;
    closureReturnClaimUnknownKeys = savedReturnUnknown;
    closureEnvKnowledgeByKey = savedEnvKnowledge;
    loopEdgeStack = savedLoopEdges;
    repeatedClaimFrames = savedRepeatedClaims;
    loopDepth = savedLoopDepth;
    closureBodyDepth = savedClosureBodyDepth;
    deadBranchDepth = savedDeadDepth;
    claimTypeBindings = savedTypeBindings;
}

bool OwnershipChecker::provenAtMostOneElement(
    const Expr* expr) const {
    if (!expr) {
        return false;
    }
    const ResolvedType type = stripClaimView(typeOfExpr(expr));
    if (type.name == "Array" && type.params.size() == 2 &&
        (type.params[1].name == "0" ||
         type.params[1].name == "1")) {
        return true;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        return array->elements.size() <=
            (array->isMap ? size_t{2} : size_t{1});
    }
    if (const auto* text =
            dynamic_cast<const StringExpr*>(expr)) {
        return text->value.size() <= 1;
    }
    if (const auto* range =
            dynamic_cast<const BinaryExpr*>(expr);
        range && (range->op == ".." || range->op == "..=")) {
        const auto bound = [](const Expr* side)
            -> std::optional<long long> {
            bool negative = false;
            if (const auto* unary =
                    dynamic_cast<const UnaryExpr*>(side);
                unary && unary->op == "-") {
                negative = true;
                side = unary->operand.get();
            }
            const auto* literal =
                dynamic_cast<const IntExpr*>(side);
            if (!literal || literal->value.empty() ||
                literal->value.size() > 6) {
                return std::nullopt;
            }
            long long value = 0;
            for (const char digit : literal->value) {
                if (digit < '0' || digit > '9') {
                    return std::nullopt;
                }
                value = value * 10 + (digit - '0');
            }
            return negative ? -value : value;
        };
        const auto start = bound(range->left.get());
        const auto end = bound(range->right.get());
        if (!start.has_value() || !end.has_value()) {
            return false;
        }
        const long long length =
            *end - *start + (range->op == "..=" ? 1 : 0);
        return length <= 1;
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(expr)) {
        const auto found = varStates.find(ident->name);
        return found != varStates.end() &&
            found->second.provenAtMostOneElement;
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(expr)) {
        return provenAtMostOneElement(borrow->target.get());
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        // A span/clone of a proven collection holds no
        // more elements than its source; a bounded span
        // proves nothing here (its bounds may cover
        // many), so only the whole-collection forms.
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            member &&
            ((member->member == "span" &&
              call->args.empty()) ||
             member->member == "clone")) {
            return provenAtMostOneElement(
                member->object.get());
        }
    }
    return false;
}

void OwnershipChecker::recordRepeatedClaim(const Expr* expr) {
    if (!expr || repeatedClaimFrames.empty() ||
        deadBranchDepth > 0 || !pathReachable) {
        return;
    }
    bool anyMayRepeat = false;
    for (const RepeatedClaimFrame& frame :
         repeatedClaimFrames) {
        anyMayRepeat = anyMayRepeat ||
            (frame.mayRepeat &&
             frame.closureDepth == closureBodyDepth);
    }
    if (!anyMayRepeat) {
        return;
    }
    ClaimEnv env;
    const Summary event = resolveClaimDispatches(
        claimEventSummaryIn(expr, env, 0));
    for (const std::string& root :
         rootsAtClaimDepth(event, 1)) {
        for (RepeatedClaimFrame& frame :
             repeatedClaimFrames) {
            if (!frame.mayRepeat ||
                frame.closureDepth != closureBodyDepth) {
                continue;
            }
            const auto claim = std::make_pair(expr, root);
            if (std::find(frame.claims.begin(),
                          frame.claims.end(),
                          claim) == frame.claims.end()) {
                frame.claims.push_back(claim);
            }
        }
    }
}

// Calling a closure value whose summary names a
// depth-1 claim root while another binding still
// holds that root claimed: the claim happens at this
// call whatever the closure returns, so a
// scalar-returning claimer beside a live handle
// conflicts exactly as a second direct take does.
// Roots the callee value itself already holds (a
// reader closure returning a view of its captured
// handle) are not a new claim. A sequential claim
// after the handle's last use sees no live root and
// stays legal to compile, panicking by the take-once
// contract exactly as a sequential named claim does.
void OwnershipChecker::checkClosureClaimCall(CallExpr* call) {
    if (!call) {
        return;
    }
    recordRepeatedClaim(call);
    // A bound dispatch has no local declaration under
    // the contract identity to recheck, and its scalar
    // claim event is not stamped as a view token: the
    // resolved event is checked against live roots
    // here, exactly as a closure call is. Local named
    // callees are rechecked and imported callees are
    // decided by their effect summary, so neither is
    // reported twice.
    const FunctionSignature* signature =
        resolveCallSignature(call->callee.get());
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    if (sig) {
        const bool boundDispatch =
            (!sig->contractName.empty() ||
             !sig->contractIdentity.empty()) &&
            !fnDeclsByIdentity.contains(sig->identity);
        if (!boundDispatch) {
            return;
        }
    }
    ClaimEnv env;
    const Summary event =
        resolveClaimDispatches(claimEventSummaryIn(call, env, 0));
    // An unknown claim event that is not symbolic (no
    // parameter dependency or dispatch term for an
    // instantiation recheck to resolve) cannot prove
    // this call does not claim a static Pool: past the
    // summary recursion guard a 70-deep nested claiming
    // closure's summary is unknown, and treating
    // unknown as proven-empty let its full invocation
    // beside a live handle pass check and panic
    // `already taken` at runtime. Unknown is therefore
    // conservative beside a live claim -- every live
    // root conflicts -- and stays legal with no live
    // handle, exactly as a proven claim does. Symbolic
    // unknowns keep their known roots only; the
    // instantiation recheck decides the rest.
    const bool symbolicUnknown = event.unknown &&
        (!event.paramDeps.empty() ||
         !event.callDeps.empty() ||
         !event.dispatches.empty());
    const bool conservativeUnknown =
        event.unknown && !symbolicUnknown;
    std::set<std::string> claimRoots =
        rootsAtClaimDepth(event, 1);
    if (claimRoots.empty() && !conservativeUnknown) {
        return;
    }
    std::vector<const Expr*> inputs;
    inputs.push_back(call->callee.get());
    for (const auto& arg : call->args) {
        inputs.push_back(arg.get());
    }
    std::set<std::string> liveRoots =
        liveClaimRootsForCall(call, inputs);
    for (const std::string& root :
         heldClaimRootsOf(call->callee.get())) {
        liveRoots.erase(root);
    }
    if (conservativeUnknown) {
        claimRoots.insert(liveRoots.begin(),
                          liveRoots.end());
    }
    for (const std::string& root : claimRoots) {
        if (!liveRoots.contains(root)) {
            continue;
        }
        BorrowToken token;
        token.rootName = root;
        token.viewKind = "ref mut";
        token.rootBindingIdentity = "static:" + root;
        reportError(call, borrowConflictMessage(token, token));
    }
}

// An imported callee's claim effects: its body cannot
// be rechecked here, so the export summary's maximum
// simultaneously live claims and simultaneity pairs
// decide. Two live claims of one root inside the
// callee, one claim while the caller holds that root
// live, or a claim through a plain `fn` parameter
// beside a handle argument claiming the same root is
// the same CAT0202 a second live claim in this module
// reports. A sequential body records no pair, so the
// same arguments stay legal to compile there.
void OwnershipChecker::checkClaimEffects(
    CallExpr* call, const FunctionSignature* signature,
    const std::optional<MethodSignature>& methodSignature) {
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    if (!sig || !sig->claimEffects.has_value() ||
        sig->claimEffects->unknown ||
        fnDeclsByIdentity.contains(sig->identity)) {
        return;
    }
    const ClaimEffectSummary& effects = *sig->claimEffects;
    if (!effects.hasEffects()) {
        return;
    }
    ClaimEnv env;
    const std::vector<Summary> inputs =
        claimCallInputs(call, methodSignature, env, 0);
    std::vector<const Expr*> inputExprs;
    if (methodSignature.has_value()) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get())) {
            inputExprs.push_back(member->object.get());
        }
    }
    for (const auto& arg : call->args) {
        inputExprs.push_back(arg.get());
    }
    const auto bindings =
        claimCallTypeBindings(call, sig, methodSignature);
    // The concrete roots one effect key names at this
    // call: a root key itself, an input claim at its
    // depth (depth 0 is the claim the argument value
    // already holds), or a resolved bound dispatch.
    const auto rootsOfKey =
        [&](const ClaimEffectSummary::Key& key) {
            std::set<std::string> roots;
            if (key.kind ==
                ClaimEffectSummary::Key::Kind::Root) {
                roots.insert(key.root);
                return roots;
            }
            if (key.kind ==
                ClaimEffectSummary::Key::Kind::Param) {
                const auto& [path, input, delta] = key.dep;
                if (input >= inputs.size()) {
                    return roots;
                }
                if (delta == 0) {
                    if (input < inputExprs.size()) {
                        roots = heldClaimRootsOf(
                            inputExprs[input]);
                    }
                    return roots;
                }
                if (delta < 0) {
                    return roots;
                }
                const Summary actual =
                    resolveClaimDispatches(inputs[input]);
                const Summary place =
                    claimSummaryAtPath(actual, path);
                std::set<std::string> roots =
                    rootsAtClaimDepth(
                        place, static_cast<size_t>(delta));
                if (key.argsRecorded) {
                    if (const auto pathIt =
                            place.callDeps.find("");
                        pathIt != place.callDeps.end()) {
                        std::set<Summary::ClaimDep> deps;
                        for (const size_t depDepth :
                             {size_t{0},
                              static_cast<size_t>(delta)}) {
                            if (const auto found =
                                    pathIt->second.find(
                                        depDepth);
                                found !=
                                pathIt->second.end()) {
                                deps.insert(
                                    found->second.begin(),
                                    found->second.end());
                            }
                        }
                        if (!deps.empty()) {
                            std::vector<Summary>
                                invocationArgs;
                            for (const Summary& arg :
                                 key.args) {
                                invocationArgs.push_back(
                                    applyClaimSummary(
                                        arg, inputs,
                                        &bindings));
                            }
                            const Summary composed =
                                resolveClaimDispatches(
                                    applyClaimCallDeps(
                                        deps,
                                        invocationArgs));
                            const std::set<std::string>
                                composedRoots =
                                    rootsAtClaimDepth(
                                        composed, 1);
                            roots.insert(
                                composedRoots.begin(),
                                composedRoots.end());
                        }
                    }
                }
                return roots;
            }
            const auto& effect = key.dispatch;
            Summary summary;
            auto term = effect.term;
            for (Summary& input : term.inputs) {
                input =
                    applyClaimSummary(input, inputs, &bindings);
            }
            term.receiverType =
                substituteType(term.receiverType, bindings);
            for (ResolvedType& arg : term.contractArgs) {
                arg = substituteType(arg, bindings);
            }
            summary.dispatches.push_back(std::move(term));
            const Summary resolved =
                resolveClaimDispatches(summary);
            const Summary place = claimSummaryAtPath(
                resolved, effect.term.path);
            return rootsAtClaimDepth(place, effect.depth);
        };
    std::map<std::string, size_t> liveMax = effects.rootLiveMax;
    const auto addRoot = [&](const std::string& root,
                             size_t count) {
        size_t& stored = liveMax[root];
        stored = std::max(stored, count);
    };
    for (const auto& [dep, count] : effects.paramLiveMax) {
        const auto argsIt = effects.paramArgs.find(dep);
        if (argsIt == effects.paramArgs.end() ||
            argsIt->second.empty()) {
            ClaimEffectSummary::Key key;
            key.kind = ClaimEffectSummary::Key::Kind::Param;
            key.dep = dep;
            for (const std::string& root : rootsOfKey(key)) {
                addRoot(root, count);
            }
        } else {
            for (const auto& argList : argsIt->second) {
                ClaimEffectSummary::Key key;
                key.kind =
                    ClaimEffectSummary::Key::Kind::Param;
                key.dep = dep;
                key.args = argList;
                key.argsRecorded = true;
                for (const std::string& root :
                     rootsOfKey(key)) {
                    addRoot(root, count);
                }
            }
        }
    }
    for (const auto& effect : effects.dispatches) {
        ClaimEffectSummary::Key key;
        key.kind = ClaimEffectSummary::Key::Kind::Dispatch;
        key.dispatch = effect;
        for (const std::string& root : rootsOfKey(key)) {
            addRoot(root, effect.liveMax);
        }
    }
    std::set<std::string> liveRoots =
        liveClaimRootsForCall(call, inputExprs);
    // As in the local recheck, a root an argument
    // already holds claimed is decided by the body's
    // simultaneity pair, not by seeding it live for
    // the whole call: a sequential body records no
    // pair and compiles, an escaping claim result
    // still conflicts at its receiving binding.
    for (const Expr* input : inputExprs) {
        for (const std::string& root :
             heldClaimRootsOf(input)) {
            liveRoots.erase(root);
        }
    }
    std::set<std::string> reported;
    const auto reportRoot = [&](const std::string& root) {
        if (!reported.insert(root).second) {
            return;
        }
        BorrowToken token;
        token.rootName = root;
        token.viewKind = "ref mut";
        token.rootBindingIdentity = "static:" + root;
        reportError(call, borrowConflictMessage(token, token));
    };
    for (const auto& [root, count] : liveMax) {
        if (count >= 2 ||
            (count >= 1 && liveRoots.contains(root))) {
            reportRoot(root);
        }
    }
    for (const auto& [left, right] : effects.livePairs) {
        const std::set<std::string> leftRoots = rootsOfKey(left);
        if (leftRoots.empty()) {
            continue;
        }
        for (const std::string& root : rootsOfKey(right)) {
            if (leftRoots.contains(root)) {
                reportRoot(root);
            }
        }
    }
}

} // namespace claw::frontend
