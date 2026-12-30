#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

namespace claw::frontend {

using namespace ownership_detail;

OwnershipChecker::ClosureEnvKnowledge
OwnershipChecker::closureEnvKnowledgeOf(const Expr* expr) const {
    if (!expr) {
        return ClosureEnvKnowledge::Unknown;
    }
    const auto combine = [](ClosureEnvKnowledge left,
                            ClosureEnvKnowledge right) {
        if (left == ClosureEnvKnowledge::Unknown ||
            right == ClosureEnvKnowledge::Unknown) {
            return ClosureEnvKnowledge::Unknown;
        }
        if (left == ClosureEnvKnowledge::ProvenEnvMay ||
            right == ClosureEnvKnowledge::ProvenEnvMay) {
            return ClosureEnvKnowledge::ProvenEnvMay;
        }
        return ClosureEnvKnowledge::ProvenNoEnv;
    };
    if (const auto* closure =
            dynamic_cast<const ClosureExpr*>(expr)) {
        if (!closure->isMove) {
            // Borrow captures root at their owners (tagged
            // capture tokens), never at the closure slot.
            return ClosureEnvKnowledge::ProvenNoEnv;
        }
        for (const ClosureCapture& capture : closure->captures) {
            const auto found = varStates.find(capture.name);
            if (found == varStates.end()) {
                return ClosureEnvKnowledge::Unknown;
            }
            const ResolvedType& type = found->second.type;
            if (type.isOwned() && !type.isPlain() &&
                !type.isView() && !isBorrowCarrierType(type)) {
                return ClosureEnvKnowledge::ProvenEnvMay;
            }
        }
        return ClosureEnvKnowledge::ProvenNoEnv;
    }
    if (const auto* ident = dynamic_cast<const IdentExpr*>(expr)) {
        const auto found =
            closureEnvKnowledgeByKey.find(ident->backendBindingKey);
        return found == closureEnvKnowledgeByKey.end()
            ? ClosureEnvKnowledge::Unknown
            : found->second;
    }
    const auto branchTail = [](const BlockStmt* block) -> const Expr* {
        if (!block || block->statements.empty()) return nullptr;
        const auto* stmt =
            dynamic_cast<const ExprStmt*>(block->statements.back().get());
        return stmt ? stmt->expr.get() : nullptr;
    };
    if (const auto* ifExpr = dynamic_cast<const IfExpr*>(expr)) {
        return combine(
            closureEnvKnowledgeOf(branchTail(ifExpr->thenBlock.get())),
            closureEnvKnowledgeOf(branchTail(ifExpr->elseBlock.get())));
    }
    if (const auto* pick = dynamic_cast<const PickExpr*>(expr)) {
        ClosureEnvKnowledge result =
            ClosureEnvKnowledge::ProvenNoEnv;
        for (const PickBranch& branch : pick->branches) {
            result = combine(
                result,
                closureEnvKnowledgeOf(branchTail(branch.body.get())));
        }
        return pick->branches.empty()
            ? ClosureEnvKnowledge::Unknown
            : result;
    }
    if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
        // A returned closure's environment is owned by the
        // returned value (a move capture inside the callee)
        // or travels with an Fn argument it hands back; the
        // adopting slot is the root either way. Only an
        // argument proven no-env keeps the result proven.
        ClosureEnvKnowledge result =
            ClosureEnvKnowledge::ProvenEnvMay;
        bool sawFnArg = false;
        for (const auto& arg : call->args) {
            if (typeContainsFnDeep(typeOfExpr(arg.get()))) {
                const ClosureEnvKnowledge argKnowledge =
                    closureEnvKnowledgeOf(arg.get());
                result = sawFnArg ? combine(result, argKnowledge)
                                  : argKnowledge;
                sawFnArg = true;
            }
        }
        return result;
    }
    if (const auto* tuple = dynamic_cast<const TupleExpr*>(expr)) {
        ClosureEnvKnowledge result =
            ClosureEnvKnowledge::ProvenNoEnv;
        for (const auto& element : tuple->elements) {
            if (typeContainsFnDeep(typeOfExpr(element.get()))) {
                result = combine(
                    result, closureEnvKnowledgeOf(element.get()));
            }
        }
        return result;
    }
    if (const auto* array = dynamic_cast<const ArrayExpr*>(expr)) {
        ClosureEnvKnowledge result =
            ClosureEnvKnowledge::ProvenNoEnv;
        for (const auto& element : array->elements) {
            if (typeContainsFnDeep(typeOfExpr(element.get()))) {
                result = combine(
                    result, closureEnvKnowledgeOf(element.get()));
            }
        }
        return result;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        ClosureEnvKnowledge result =
            ClosureEnvKnowledge::ProvenNoEnv;
        for (const auto& field : shape->fields) {
            if (typeContainsFnDeep(typeOfExpr(field.value.get()))) {
                result = combine(
                    result, closureEnvKnowledgeOf(field.value.get()));
            }
        }
        return result;
    }
    if (const auto* borrow = dynamic_cast<const BorrowExpr*>(expr)) {
        return closureEnvKnowledgeOf(borrow->target.get());
    }
    return ClosureEnvKnowledge::Unknown;
}


// Static Pool claims a closure value's call result is
// proven to carry: the depth-1 roots of its nested
// claim summary (ownership_claims.cpp), which propagates
// through a maker returning the closure, triple nesting,
// a generic or parameter forwarder, and a field holding
// it, exactly as a direct `claim()` result is stamped.
// Unknown provenance stays unknown and is never stamped
// by guessing which static the closure might claim.
std::optional<std::vector<BorrowToken>>
OwnershipChecker::closureReturnStaticClaims(
    const Expr* source) const {
    if (!source) {
        return std::nullopt;
    }
    const FnClaimSummary summary =
        resolveClaimDispatches(claimSummaryOf(source));
    // A symbolic parameter dependency at depth 1 (a
    // closure forwarding an input closure's claim, in a
    // definition checked before instantiation) names no
    // concrete root yet; the instantiation recheck seeds
    // it. An unknown summary, an unresolved dispatch,
    // or such a dependency is not proven empty, so with
    // no proven root it stays unknown. Proven roots
    // stamp regardless: an unknown or dispatch side
    // merging in must not erase a claim root the other
    // side proved, or calling the merged closure beside
    // a live handle of that root passes check and
    // panics at runtime.
    const bool symbolic =
        summary.unknown || !summary.dispatches.empty() ||
        (summary.paramDeps.contains("") &&
         (summary.paramDeps.at("").contains(0) ||
          summary.paramDeps.at("").contains(1)));
    std::vector<BorrowToken> claims;
    const auto pathIt = summary.claims.find("");
    if (pathIt != summary.claims.end()) {
        if (const auto depthIt = pathIt->second.find(1);
            depthIt != pathIt->second.end()) {
            for (const std::string& root : depthIt->second) {
                BorrowToken token;
                token.rootName = root;
                token.viewKind = "ref mut";
                token.rootBindingIdentity = "static:" + root;
                claims.push_back(std::move(token));
            }
        }
    }
    if (claims.empty() && symbolic) {
        return std::nullopt;
    }
    return claims;
}


std::optional<BorrowToken>
OwnershipChecker::ownerPlaceToken(Expr* expr) const {
    if (!expr) {
        return std::nullopt;
    }
    const ResolvedType type = typeOfExpr(expr);
    if (type.isView()) {
        return std::nullopt;
    }
    static const std::unordered_set<std::string> storageOwners = {
        "Vec", "Array", "Map", "Set", "Queue", "Arena", "Pool"};
    const bool storageOwner = storageOwners.count(type.name) ||
        (semantic && semantic->lookupShapeForType(type));
    if (!storageOwner) {
        return std::nullopt;
    }
    const auto token = resolveBorrowPath(expr);
    if (!token.has_value() || token->rootBindingIdentity.empty()) {
        return std::nullopt;
    }
    return token;
}

std::optional<std::vector<BorrowToken>>
OwnershipChecker::borrowCandidateSet(Expr* expr) const {
    if (!expr) return std::nullopt;
    if (const auto cached = borrowProvenance.find(expr);
        cached != borrowProvenance.end() &&
        cached->second.candidatesKnown) {
        return cached->second.candidates;
    }
    // A payload-less/static carrier borrows no owner: the
    // empty may-set is proven, so it adds nothing to a merge.
    if (isStaticBorrowExpr(expr)) {
        return std::vector<BorrowToken>{};
    }
    if (const auto variant = borrowCarrierVariant(expr)) {
        auto* call = dynamic_cast<CallExpr*>(expr);
        if ((*variant == "Some" || *variant == "Ok") && call &&
            call->args.size() == 1) {
            return borrowCandidateSet(call->args.front().get());
        }
        return std::nullopt;
    }
    if (auto* ident = dynamic_cast<IdentExpr*>(expr)) {
        const auto it = varStates.find(ident->name);
        if (it == varStates.end()) return std::nullopt;
        if (it->second.isStaticBorrow) {
            return std::vector<BorrowToken>{};
        }
        // Every token this binding acquired as a carrier: a
        // multi-candidate call result tags one token per
        // candidate owner with the binding key, and a
        // borrow-capture closure tags its capture tokens the
        // same way. The lexical token alone names only the
        // first candidate.
        std::vector<BorrowToken> candidates;
        // The binding's lexical token leads: it is the
        // authorizing borrow a derived guard nests under.
        // A tagged guard at the same place (the pick
        // scrutinee token a payload binding adopted)
        // winning the dedup instead made a closure
        // capturing the payload conflict with the
        // payload's own lexical borrow, which no
        // ancestor exemption named.
        if (it->second.lexicalBorrow.has_value()) {
            addBorrowCandidate(
                candidates, *it->second.lexicalBorrow);
        }
        // The binding's own key names its guard tokens
        // even when this use ident carries no key (a
        // maker-call result, a container slot): without
        // it the candidate set named only the slot and
        // the captured owner went unguarded through a
        // plain `fn` parameter (integration batch 34).
        for (const std::string& key :
             {ident->backendBindingKey,
              it->second.backendBindingKey.str()}) {
            if (key.empty()) {
                continue;
            }
            for (const auto& [ownerName, ownerState] : varStates) {
                (void)ownerName;
                for (const BorrowToken& active :
                     ownerState.activeBorrows) {
                    if (active.carrierBindingKey == key &&
                        active.rootBindingIdentity.rfind(
                            "envguard:", 0) != 0 &&
                        active.rootBindingIdentity.rfind(
                            "aggregate:", 0) != 0) {
                        // The aggregate envguard stamp is
                        // not a provenance candidate: naming
                        // its synthetic root made the whole
                        // candidate set unusable and dropped
                        // the real owner guard beside it.
                        addBorrowCandidate(candidates, active);
                    }
                }
            }
        }
        if (isBorrowCarrierType(it->second.type) &&
            typeContainsFnDeep(it->second.type)) {
            // A view carrier that merely contains an fn in its
            // payload (`Span[fn]`, `Maybe[Span[fn]]`,
            // `ref Vec[fn]`, `Result[ref fn, ArenaError]`)
            // borrows its owner place first: the lexical token
            // when the binding acquired one, else the parameter
            // slot itself, exactly like the same carrier over a
            // plain payload. Capture tokens tagged on the
            // binding (a `ref` to a borrow-capture closure)
            // guard their captured owners in addition, never
            // instead: the closure provenance below names only
            // captures, so a non-capturing payload proved the
            // empty set and the span guarded no owner at all
            // (push under a live `Span[fn]` passed `check`).
            if (it->second.lexicalBorrow.has_value()) {
                addBorrowCandidate(
                    candidates, *it->second.lexicalBorrow);
            } else if (isBorrowRootType(it->second.type) &&
                       it->second.type->name != "Fn" &&
                       (it->second.type->isView() ||
                        it->second.type->name == "Span" ||
                        isBorrowedSpanMaybeType(
                            it->second.type))) {
                // The slot token is added even when tagged
                // capture clones already name other owners:
                // a `ref mut` parameter container that
                // adopted a guarded sibling (`makers.push(m)`)
                // has a clone rooted at the sibling carrier,
                // and without the place token a later
                // `makers.pop()` acquired only that clone
                // and never conflicted with the stored
                // element guard on the container itself
                // (integrasi47 audit).
                BorrowToken token;
                token.rootName = ident->name;
                token.rootBindingIdentity =
                    it->second.bindingIdentity;
                addBorrowCandidate(candidates, token);
            }
            if (!borrowCandidatesUsable(candidates)) {
                return std::nullopt;
            }
            return candidates;
        }
        if (typeContainsFnDeep(it->second.type)) {
            // A closure value's candidates are its captures
            // plus, when it may hold an owned environment,
            // the closure slot itself: a call result may
            // point into that environment, so dropping or
            // rebinding the slot under the result conflicts.
            // A proven no-environment literal (borrow, static,
            // plain, or carrier-only captures) adds no slot
            // root, so rebinding it under a live result stays
            // legal. An unknown environment (parameter,
            // payload) with no tagged captures stays unproven
            // here and merges stay conservative; acquire adds
            // the slot root conservatively.
            const ClosureEnvKnowledge knowledge =
                closureEnvKnowledgeOf(ident);
            if (knowledge == ClosureEnvKnowledge::ProvenNoEnv) {
                if (!borrowCandidatesUsable(candidates)) {
                    return std::nullopt;
                }
                return candidates;
            }
            if (it->second.type->name == "Fn" &&
                (knowledge == ClosureEnvKnowledge::ProvenEnvMay ||
                 !candidates.empty())) {
                BorrowToken slot;
                slot.rootName = ident->name;
                slot.viewKind = "ref";
                slot.rootBindingIdentity = it->second.bindingIdentity;
                addBorrowCandidate(candidates, slot);
                if (!borrowCandidatesUsable(candidates)) {
                    return std::nullopt;
                }
                return candidates;
            }
            return std::nullopt;
        }
        if (it->second.lexicalBorrow.has_value()) {
            addBorrowCandidate(
                candidates, *it->second.lexicalBorrow);
        }
        if (!candidates.empty()) {
            if (!borrowCandidatesUsable(candidates)) {
                return std::nullopt;
            }
            return candidates;
        }
        if (isBorrowRootType(it->second.type)) {
            BorrowToken token;
            token.rootName = ident->name;
            token.rootBindingIdentity =
                it->second.bindingIdentity;
            if (!borrowCandidatesUsable({token})) {
                return std::nullopt;
            }
            return std::vector<BorrowToken>{token};
        }
        return std::nullopt;
    }
    if (auto* member = dynamic_cast<MemberExpr*>(expr)) {
        auto candidates = borrowCandidateSet(member->object.get());
        if (!candidates.has_value()) return std::nullopt;
        if (candidates->empty()) {
            // Projection of a proven-no-capture fn container
            // (`holder.fs` over a non-capturing `Vec[fn]`):
            // the field place itself is the owner a derived
            // view borrows, so the empty capture set must not
            // propagate as a proven no-owner set.
            if (const auto place = resolveBorrowPath(expr);
                place.has_value() &&
                !place->rootBindingIdentity.empty()) {
                return std::vector<BorrowToken>{*place};
            }
            return candidates;
        }
        if (!typeContainsFnDeep(typeOfExpr(member))) {
            for (BorrowToken& token : *candidates) {
                token.accessPath.push_back(member->member);
            }
        }
        return candidates;
    }
    if (auto* index = dynamic_cast<IndexExpr*>(expr)) {
        auto candidates = borrowCandidateSet(index->object.get());
        if (!candidates.has_value()) return std::nullopt;
        if (candidates->empty()) {
            // Element place of a proven-no-capture fn
            // container (`fs[0]`, `bags[0].span()` receiver):
            // same owner-place rule as the field projection.
            if (const auto place = resolveBorrowPath(expr);
                place.has_value() &&
                !place->rootBindingIdentity.empty()) {
                return std::vector<BorrowToken>{*place};
            }
            return candidates;
        }
        if (!typeContainsFnDeep(typeOfExpr(index))) {
            for (BorrowToken& token : *candidates) {
                token.accessPath.push_back("[]");
            }
        }
        return candidates;
    }
    if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
        auto candidates = borrowCandidateSet(borrow->target.get());
        // An explicit `ref` borrows the target place itself,
        // in addition to whatever the target value's closure
        // provenance names: `ref fs` over a non-capturing
        // `Vec[fn]` proved the empty capture set and guarded
        // no owner, and `ref f` over a borrow-capture closure
        // guarded only the captures, so rebinding the slot
        // under the live ref passed. The place token leads,
        // so a receiving carrier's lexical token names the
        // borrowed place. A target whose value provenance is
        // unknown (a fn parameter slot) still proves its
        // place token.
        const auto place = resolveBorrowPath(borrow->target.get());
        if (!place.has_value() ||
            place->rootBindingIdentity.empty()) {
            return candidates;
        }
        if (!candidates.has_value()) {
            return std::vector<BorrowToken>{*place};
        }
        std::vector<BorrowToken> withPlace;
        addBorrowCandidate(withPlace, *place);
        for (const BorrowToken& token : *candidates) {
            addBorrowCandidate(withPlace, token);
        }
        return withPlace;
    }
    const auto branchTail = [](const BlockStmt* block) -> Expr* {
        if (!block || block->statements.empty()) return nullptr;
        auto* stmt =
            dynamic_cast<ExprStmt*>(block->statements.back().get());
        return stmt ? stmt->expr.get() : nullptr;
    };
    if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        std::vector<BorrowToken> candidates;
        for (Expr* tail : {branchTail(ifExpr->thenBlock.get()),
                           branchTail(ifExpr->elseBlock.get())}) {
            const auto branchSet = borrowCandidateSet(tail);
            if (!branchSet.has_value()) return std::nullopt;
            for (const BorrowToken& token : *branchSet) {
                addBorrowCandidate(candidates, token);
            }
        }
        return candidates;
    }
    if (auto* pick = dynamic_cast<PickExpr*>(expr)) {
        if (pick->branches.empty()) return std::nullopt;
        std::vector<BorrowToken> candidates;
        for (const auto& branch : pick->branches) {
            const auto branchSet =
                borrowCandidateSet(branchTail(branch.body.get()));
            if (!branchSet.has_value()) return std::nullopt;
            for (const BorrowToken& token : *branchSet) {
                addBorrowCandidate(candidates, token);
            }
        }
        return candidates;
    }
    if (auto* shapeInit = dynamic_cast<ShapeInitExpr*>(expr)) {
        // A view-shape literal borrows exactly the owners its
        // borrowed fields borrow: the candidate set is the
        // union over fields whose value carries a borrow.
        // Without it the receiving binding acquired no token,
        // so moving the view shape into a closure dropped the
        // guard and the owner could change under the closure
        // (the MIR stamp caught the plain binding, not the
        // capture). An owned field contributes nothing; a
        // borrowed field with unknown provenance keeps the
        // whole set unknown (conservative).
        if (!typeCarriesBorrow(typeOfExpr(shapeInit)) &&
            !typeContainsFnDeep(typeOfExpr(shapeInit))) {
            return std::nullopt;
        }
        std::vector<BorrowToken> candidates;
        for (const auto& field : shapeInit->fields) {
            if (!field.value ||
                (!typeCarriesBorrow(typeOfExpr(field.value.get())) &&
                 !typeContainsFnDeep(
                     typeOfExpr(field.value.get())))) {
                continue;
            }
            const auto fieldSet =
                borrowCandidateSet(field.value.get());
            if (!fieldSet.has_value()) {
                return std::nullopt;
            }
            for (const BorrowToken& token : *fieldSet) {
                addBorrowCandidate(candidates, token);
            }
        }
        return candidates;
    }
    if (auto* array = dynamic_cast<ArrayExpr*>(expr)) {
        if (!typeContainsFnDeep(typeOfExpr(array)) &&
            !typeCarriesBorrow(typeOfExpr(array))) {
            return std::nullopt;
        }
        std::vector<BorrowToken> candidates;
        for (const auto& element : array->elements) {
            const ResolvedType elementType =
                typeOfExpr(element.get());
            if (!typeContainsFnDeep(elementType) &&
                !typeCarriesBorrow(elementType)) {
                continue;
            }
            const auto elementSet =
                borrowCandidateSet(element.get());
            if (!elementSet.has_value()) {
                return std::nullopt;
            }
            for (const BorrowToken& token : *elementSet) {
                addBorrowCandidate(candidates, token);
            }
        }
        return candidates;
    }
    if (auto* tuple = dynamic_cast<TupleExpr*>(expr)) {
        if (!typeContainsFnDeep(typeOfExpr(tuple)) &&
            !typeCarriesBorrow(typeOfExpr(tuple))) {
            return std::nullopt;
        }
        std::vector<BorrowToken> candidates;
        for (const auto& element : tuple->elements) {
            const ResolvedType elementType =
                typeOfExpr(element.get());
            if (!typeContainsFnDeep(elementType) &&
                !typeCarriesBorrow(elementType)) {
                continue;
            }
            const auto elementSet =
                borrowCandidateSet(element.get());
            if (!elementSet.has_value()) {
                return std::nullopt;
            }
            for (const BorrowToken& token : *elementSet) {
                addBorrowCandidate(candidates, token);
            }
        }
        return candidates;
    }
    if (auto* binary = dynamic_cast<BinaryExpr*>(expr)) {
        // An operator is an implicit method call: a
        // borrow-carrying result (`a + b -> Str/Span/
        // Maybe[Span]`) proves exactly what the explicit
        // call proves -- the body-proven source operand, the
        // empty set for a proven static return, or the
        // candidate may-set of both borrow-typed operands
        // when no source is proven. Without this branch the
        // result provenance was unknown: the receiving
        // binding acquired no token, so mutating the source
        // owner under the result passed the frontend (only
        // the MIR gate's operator stamp caught it), and a
        // merge with a payload-less branch stayed rejected.
        if (!isBorrowCarrierType(typeOfExpr(binary)) &&
            !typeContainsFnDeep(typeOfExpr(binary))) {
            return std::nullopt;
        }
        const FunctionSignature* signature =
            resolveOperatorSignature(binary);
        if (!signature) {
            return std::nullopt;
        }
        if (signature->viewReturnSourceProven &&
            signature->hasViewReturnSourceSummary()) {
            // The proven may-set names exactly the source
            // operands (both, one, or none for a static
            // return): bind those owners and no other, so
            // mutating a non-source operand stays legal even
            // when the other operand's provenance is unknown
            // (an owned temporary receiver the resolved
            // implementation never returns).
            std::vector<BorrowToken> candidates;
            for (const size_t source :
                 signature->viewReturnSources()) {
                if (source >= 2) {
                    return std::nullopt;
                }
                Expr* operand = source == 0 ? binary->left.get()
                                             : binary->right.get();
                const auto inputSet = borrowCandidateSet(operand);
                if (!inputSet.has_value()) {
                    return std::nullopt;
                }
                const auto sourcePaths =
                    signature->viewReturnSourcePaths.find(source);
                const auto addConfined =
                    [&](const BorrowToken& token) {
                        if (sourcePaths ==
                            signature->viewReturnSourcePaths.end()) {
                            addBorrowCandidate(candidates, token);
                            return;
                        }
                        for (const auto& path : sourcePaths->second) {
                            BorrowToken confined = token;
                            confined.accessPath.insert(
                                confined.accessPath.end(),
                                path.begin(), path.end());
                            addBorrowCandidate(candidates,
                                               confined);
                        }
                    };
                if (inputSet->empty()) {
                    // A storage-owner operand whose fn payload
                    // proved the empty capture set: the result
                    // view borrows that place itself.
                    if (const auto place = ownerPlaceToken(operand)) {
                        addConfined(*place);
                    }
                }
                for (const BorrowToken& token : *inputSet) {
                    addConfined(token);
                }
            }
            addStaticClaimCandidates(candidates, signature);
            if (!borrowCandidatesUsable(candidates)) {
                return std::nullopt;
            }
            return candidates;
        }
        std::vector<BorrowToken> candidates;
        bool known = true;
        const auto addInput = [&](Expr* input) {
            const auto inputSet = borrowCandidateSet(input);
            if (!inputSet.has_value()) {
                known = false;
                return;
            }
            for (const BorrowToken& token : *inputSet) {
                addBorrowCandidate(candidates, token);
            }
        };
        if (signature->receiverType.has_value() &&
            isBorrowCarrierType(*signature->receiverType)) {
            addInput(binary->left.get());
        } else if (!signature->receiverType.has_value() ||
                   signature->receiverType->isUnknown()) {
            known = false;
        }
        // An owned receiver is not a candidate: the defining
        // body cannot return a borrow of it (CAT0114).
        const ResolvedType rightType = typeOfExpr(binary->right.get());
        const bool rightBorrowInput =
            (!signature->paramTypes.empty() &&
             (isBorrowCarrierType(signature->paramTypes.front()) ||
              typeContainsFnDeep(signature->paramTypes.front()))) ||
            isBorrowCarrierType(rightType) ||
            typeContainsFnDeep(rightType);
        if (rightBorrowInput) {
            addInput(binary->right.get());
        }
        if (!known || candidates.empty() ||
            !borrowCandidatesUsable(candidates)) {
            return std::nullopt;
        }
        return candidates;
    }
    if (auto* closure = dynamic_cast<ClosureExpr*>(expr)) {
        // A closure literal carries its captures'
        // provenance, and a maker literal also the
        // provenance of the closure it returns.
        return closureLiteralCandidates(closure, 0);
    }
    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        if (!isBorrowCarrierType(typeOfExpr(call)) &&
            !typeContainsFnDeep(typeOfExpr(call))) {
            return std::nullopt;
        }
        const FunctionSignature* signature =
            resolveCallSignature(call->callee.get());
        const auto methodSignature =
            resolveMethodSignature(call->callee.get());
        const bool foreign =
            (signature && signature->externalInfo.has_value()) ||
            (methodSignature.has_value() &&
             methodSignature->function.externalInfo.has_value());
        if (foreign) {
            // A foreign body is not safe-checked: its result
            // provenance stays unknown, as in the MIR gate.
            return std::nullopt;
        }
        if (auto sourceInputs =
                callSourceInputExprs(call, signature, methodSignature)) {
            // A proven bound-result store or
            // extraction helper hands an element out
            // of its target place: the result does
            // not borrow that place itself, exactly
            // as a direct pop/insert result does not
            // borrow its receiver (integrasi60
            // residual).
            const std::vector<Expr*> provenTargets =
                provenHandBackTargetExprs(call);
            std::erase_if(
                *sourceInputs,
                [&](const CallSourceInput& input) {
                    return std::find(
                               provenTargets.begin(),
                               provenTargets.end(),
                               input.expr) !=
                        provenTargets.end();
                });
            // Builtin or body-proven may-set: the result
            // borrows exactly the union of its source inputs'
            // candidate sets (empty for a static return), so
            // a multi-source return binds every named owner
            // and no other. An input whose own provenance is
            // unknown (a carrier fn parameter, an owned
            // temporary receiver) keeps the set unknown,
            // with the legacy single token as fallback.
            std::vector<BorrowToken> candidates;
            bool known = true;
            for (const CallSourceInput& sourceInput : *sourceInputs) {
                Expr* input = sourceInput.expr;
                const auto inputSet = borrowCandidateSet(input);
                if (!inputSet.has_value()) {
                    known = false;
                    break;
                }
                // Confine each candidate token to the paths
                // the callee equation proved for this source:
                // `grab(ref s, ...)` where the resolved
                // implementation returns `self.values.span()`
                // guards `s.values`, so `s.name` may mutate.
                const auto addConfined =
                    [&](const BorrowToken& token) {
                        if (!sourceInput.paths.has_value()) {
                            addBorrowCandidate(candidates, token);
                            return;
                        }
                        for (const auto& path :
                             *sourceInput.paths) {
                            BorrowToken confined = token;
                            confined.accessPath.insert(
                                confined.accessPath.end(),
                                path.begin(), path.end());
                            addBorrowCandidate(candidates,
                                               confined);
                        }
                    };
                if (inputSet->empty()) {
                    // A storage-owner source whose fn payload
                    // proved the empty capture set (the
                    // `fs.span()` receiver over a non-capturing
                    // `Vec[fn]`, a `Map[String, fn]` get
                    // receiver): the result view borrows that
                    // place itself, so the proven set names it
                    // instead of proving no owner.
                    if (const auto place = ownerPlaceToken(input)) {
                        addConfined(*place);
                    }
                }
                for (const BorrowToken& token : *inputSet) {
                    addConfined(token);
                }
            }
            addStaticClaimCandidates(
                candidates,
                methodSignature.has_value()
                    ? &methodSignature->function
                    : signature);
            for (const BorrowToken& token :
                 claimEventStaticTokens(call)) {
                addBorrowCandidate(candidates, token);
            }
            if (known && borrowCandidatesUsable(candidates)) {
                return candidates;
            }
            if (const auto token = resolveBorrowPath(call)) {
                if (!borrowCandidatesUsable({*token})) {
                    return std::nullopt;
                }
                return std::vector<BorrowToken>{*token};
            }
            return std::nullopt;
        }
        if (methodSignature.has_value() &&
            methodSignature->isBuiltin) {
            // A builtin without an exact receiver/argument
            // source keeps unknown provenance.
            return std::nullopt;
        }
        // Unproven call: the result may borrow any
        // borrow-typed input and no owner outside that set,
        // because a safe body may only return a borrow of a
        // borrow-typed parameter/receiver or a static --
        // returning a view of an owned receiver/argument is
        // rejected in the defining body (CAT0114). This is
        // the candidate may-set the MIR gate stamps for the
        // same call, so a merge binds exactly those owners,
        // however many distinct candidates the set names.
        std::vector<BorrowToken> candidates;
        bool known = true;
        const auto addInput = [&](Expr* input) {
            const auto inputSet = borrowCandidateSet(input);
            if (!inputSet.has_value()) {
                known = false;
                return;
            }
            for (const BorrowToken& token : *inputSet) {
                addBorrowCandidate(candidates, token);
            }
        };
        if (methodSignature.has_value()) {
            if (isBorrowCarrierType(
                    methodSignature->receiverType)) {
                auto* member =
                    dynamic_cast<MemberExpr*>(call->callee.get());
                if (member) {
                    addInput(member->object.get());
                } else {
                    known = false;
                }
            } else if (methodSignature->receiverType
                           .isUnknown()) {
                known = false;
            }
            // An owned receiver is not a candidate: the
            // defining body cannot return a borrow of it.
        } else if (!signature) {
            // A closure call may also hand back a capture.
            // Only a closure binding with tagged capture
            // tokens proves that part of the set; a fn
            // parameter's captures are unknown here. A
            // literal/binding whose every return path is
            // proven to forward a static Pool claim stamps
            // that root on the result, so a second live
            // claim through the closure conflicts exactly
            // as a second direct `claim()` does; unknown
            // return provenance stamps nothing.
            // The callee may itself be a call result
            // (`maker(ref text)()`), a field, or an
            // element: its candidate set names the
            // owners the returned closure may borrow
            // exactly as a named closure binding's does.
            const auto calleeSet =
                borrowCandidateSet(call->callee.get());
            const auto claims =
                closureReturnStaticClaims(call->callee.get());
            if (!calleeSet.has_value() && !claims.has_value()) {
                known = false;
            } else {
                if (calleeSet.has_value()) {
                    for (const BorrowToken& token : *calleeSet) {
                        addBorrowCandidate(candidates, token);
                    }
                }
                if (claims.has_value()) {
                    for (const BorrowToken& token : *claims) {
                        addBorrowCandidate(candidates, token);
                    }
                }
            }
        }
        const std::vector<ResolvedType>* paramTypes =
            signature ? &signature->paramTypes
            : methodSignature.has_value()
                ? &methodSignature->function.paramTypes
                : nullptr;
        for (size_t i = 0; i < call->args.size(); ++i) {
            Expr* arg = call->args[i].get();
            const ResolvedType argType = typeOfExpr(arg);
            const ResolvedType paramType =
                paramTypes && i < paramTypes->size()
                    ? (*paramTypes)[i]
                    : makeUnknownType();
            const bool borrowInput =
                isBorrowCarrierType(paramType) ||
                typeContainsFnDeep(paramType) ||
                isBorrowCarrierType(argType) ||
                typeContainsFnDeep(argType);
            if (borrowInput) {
                addInput(arg);
            }
        }
        addStaticClaimCandidates(
            candidates,
            methodSignature.has_value()
                ? &methodSignature->function
                : signature);
        for (const BorrowToken& token :
             claimEventStaticTokens(call)) {
            addBorrowCandidate(candidates, token);
        }
        if (!known || candidates.empty() ||
            !borrowCandidatesUsable(candidates)) {
            // No borrow-typed input at all also stays
            // unknown: the MIR gate records no provenance
            // for such a result, so claiming the empty set
            // here would diverge from build.
            return std::nullopt;
        }
        return candidates;
    }
    return std::nullopt;
}


std::vector<BorrowToken>
OwnershipChecker::acquireCarrierCandidateTokens(
    Expr* source, const ResolvedType& carrierType,
    const std::string& carrierKey, const AstNode* node,
    size_t targetDepth, bool checkScope) {
    if (!source) {
        return {};
    }
    std::vector<BorrowToken> candidates;
    const auto addCandidate = [&](const BorrowToken& token) {
        if (token.rootBindingIdentity.empty()) {
            return;
        }
        for (const BorrowToken& existing : candidates) {
            if (existing.rootBindingIdentity ==
                    token.rootBindingIdentity &&
                existing.accessPath == token.accessPath) {
                return;
            }
        }
        candidates.push_back(token);
    };
    const auto addCarrierTokens = [&](const std::string& key) {
        if (key.empty() || key == carrierKey) {
            return;
        }
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            for (const BorrowToken& active : ownerState.activeBorrows) {
                if (active.carrierBindingKey == key) {
                    addCandidate(active);
                }
            }
        }
    };
    const std::function<void(Expr*)> collectCallee =
        [&](Expr* callee) {
        if (!callee) {
            return;
        }
        if (auto* ident = dynamic_cast<IdentExpr*>(callee)) {
            addCarrierTokens(ident->backendBindingKey);
            // The receiver slot itself roots a result that may
            // point into the closure environment, unless the
            // binding proves no owned environment.
            if (closureEnvKnowledgeOf(ident) !=
                ClosureEnvKnowledge::ProvenNoEnv) {
                const auto found = varStates.find(ident->name);
                if (found != varStates.end()) {
                    BorrowToken slot;
                    slot.rootName = ident->name;
                    slot.viewKind = "ref";
                    slot.rootBindingIdentity =
                        found->second.bindingIdentity;
                    addCandidate(slot);
                }
            }
            return;
        }
        if (dynamic_cast<MemberExpr*>(callee) ||
            dynamic_cast<IndexExpr*>(callee)) {
            // `holder.f()` / `fs[i]()`: the projection place
            // is the environment root (field-path precision
            // keeps disjoint field mutation legal), plus any
            // capture tokens tagged on the root binding.
            if (const auto path = resolveBorrowPath(callee)) {
                addCandidate(*path);
            }
            const Expr* root = callee;
            while (root) {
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
            if (const auto* rootIdent =
                    dynamic_cast<const IdentExpr*>(root)) {
                addCarrierTokens(rootIdent->backendBindingKey);
            }
            return;
        }
        if (auto* ifExpr = dynamic_cast<IfExpr*>(callee)) {
            for (BlockStmt* block :
                 {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
                if (!block || block->statements.empty()) continue;
                if (auto* tail = dynamic_cast<ExprStmt*>(
                        block->statements.back().get())) {
                    collectCallee(tail->expr.get());
                }
            }
            return;
        }
        if (auto* pick = dynamic_cast<PickExpr*>(callee)) {
            for (auto& branch : pick->branches) {
                if (!branch.body || branch.body->statements.empty()) {
                    continue;
                }
                if (auto* tail = dynamic_cast<ExprStmt*>(
                        branch.body->statements.back().get())) {
                    collectCallee(tail->expr.get());
                }
            }
            return;
        }
        if (dynamic_cast<ClosureExpr*>(callee)) {
            // Immediate literal: its capture tokens are the
            // pending frame just created. An owned-environment
            // literal has no named slot; binding its result
            // is the MIR temporary-escape check's rejection.
            if (!pendingClosureCaptureFrames.empty()) {
                const std::unordered_set<size_t> pending(
                    pendingClosureCaptureFrames.back().borrowIds.begin(),
                    pendingClosureCaptureFrames.back().borrowIds.end());
                for (const auto& [ownerName, ownerState] : varStates) {
                    (void)ownerName;
                    for (const BorrowToken& active :
                         ownerState.activeBorrows) {
                        if (pending.count(active.borrowId)) {
                            addCandidate(active);
                        }
                    }
                }
            }
            return;
        }
        if (auto* call = dynamic_cast<CallExpr*>(callee)) {
            // `identity(f)()`, `arena.get(id)()`: collect the
            // closure-producing call's inputs (the handed-back
            // closure, the arena/pool receiver place).
            if (auto* member =
                    dynamic_cast<MemberExpr*>(call->callee.get())) {
                if (const auto path =
                        resolveBorrowPath(member->object.get())) {
                    addCandidate(*path);
                }
                if (auto* rootIdent = dynamic_cast<IdentExpr*>(
                        member->object.get())) {
                    addCarrierTokens(rootIdent->backendBindingKey);
                }
            }
            for (auto& arg : call->args) {
                if (typeContainsFnDeep(typeOfExpr(arg.get()))) {
                    collectCallee(arg.get());
                }
            }
            return;
        }
    };
    const std::function<void(Expr*)> collect = [&](Expr* current) {
        if (!current) {
            return;
        }
        if (!dynamic_cast<CallExpr*>(current)) {
            if (const auto path = resolveBorrowPath(current)) {
                addCandidate(*path);
                return;
            }
        }
        if (auto* call = dynamic_cast<CallExpr*>(current)) {
            const FunctionSignature* signature =
                resolveCallSignature(call->callee.get());
            const auto methodSignature =
                resolveMethodSignature(call->callee.get());
            if (auto sourceInputs = callSourceInputExprs(
                    call, signature, methodSignature)) {
                const std::vector<Expr*> provenTargets =
                    provenHandBackTargetExprs(call);
                std::erase_if(
                    *sourceInputs,
                    [&](const CallSourceInput& input) {
                        return std::find(
                                   provenTargets.begin(),
                                   provenTargets.end(),
                                   input.expr) !=
                            provenTargets.end();
                    });
                // Exact may-set (builtin source, body-proven
                // set, or static): collect exactly the named
                // source inputs. This path is the fallback
                // when an input's candidate set is unknown
                // (a carrier fn parameter), so collecting
                // every argument would over-bind and
                // collecting one representative would miss
                // the other sources.
                for (const CallSourceInput& input : *sourceInputs) {
                    collect(input.expr);
                }
                return;
            }
            if (const auto path = resolveBorrowPath(current)) {
                addCandidate(*path);
            }
            if (!signature && !methodSignature.has_value()) {
                // Closure call: captures plus the receiver
                // environment place.
                collectCallee(call->callee.get());
            } else if (auto* calleeIdent =
                    dynamic_cast<IdentExpr*>(call->callee.get())) {
                addCarrierTokens(calleeIdent->backendBindingKey);
            }
            // A conservative summary (a contract method, an
            // export the body walk could not prove) and a
            // closure prove nothing narrower: the result may
            // borrow the receiver, any borrow-typed argument,
            // or both, so collect every candidate owner.
            // Collecting only a derived receiver source would
            // miss an argument-sourced result and let the
            // caller mutate that argument's owner under the
            // view (borrow re-audit 2026-12-24).
            if (methodSignature.has_value() &&
                isBorrowCarrierType(typeOfExpr(call))) {
                if (auto* member =
                        dynamic_cast<MemberExpr*>(call->callee.get())) {
                    collect(member->object.get());
                }
            }
            for (auto& arg : call->args) {
                const ResolvedType argType = typeOfExpr(arg.get());
                if (isBorrowCarrierType(argType) ||
                    typeContainsFnDeep(argType)) {
                    collect(arg.get());
                }
            }
            return;
        }
        if (auto* binary = dynamic_cast<BinaryExpr*>(current)) {
            // An operator carrier whose candidate set stayed
            // unknown (an operand provenance the set could
            // not name): collect the proven source operands,
            // or every borrow-typed operand when the set is
            // the conservative bound-dispatch one. Collecting
            // nothing left the binding unguarded, so mutating
            // the source owner under a bound-operator result
            // passed the frontend.
            const FunctionSignature* signature =
                resolveOperatorSignature(binary);
            if (signature &&
                isBorrowCarrierType(typeOfExpr(binary))) {
                Expr* operands[2] = {binary->left.get(),
                                     binary->right.get()};
                if (signature->viewReturnSourceProven &&
                    signature->hasViewReturnSourceSummary()) {
                    for (const size_t source :
                         signature->viewReturnSources()) {
                        if (source < 2) {
                            collect(operands[source]);
                        }
                    }
                } else {
                    for (Expr* operand : operands) {
                        const ResolvedType operandType =
                            typeOfExpr(operand);
                        if (isBorrowCarrierType(operandType) ||
                            typeContainsFnDeep(operandType)) {
                            collect(operand);
                        }
                    }
                }
            }
            return;
        }
        if (auto* ident = dynamic_cast<IdentExpr*>(current)) {
            addCarrierTokens(ident->backendBindingKey);
            return;
        }
        if (auto* borrow = dynamic_cast<BorrowExpr*>(current)) {
            collect(borrow->target.get());
            return;
        }
        if (auto* ifExpr = dynamic_cast<IfExpr*>(current)) {
            for (BlockStmt* block :
                 {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
                if (!block || block->statements.empty()) {
                    continue;
                }
                if (auto* tail = dynamic_cast<ExprStmt*>(
                        block->statements.back().get())) {
                    collect(tail->expr.get());
                }
            }
            return;
        }
        if (auto* pick = dynamic_cast<PickExpr*>(current)) {
            for (auto& branch : pick->branches) {
                if (!branch.body || branch.body->statements.empty()) {
                    continue;
                }
                if (auto* tail = dynamic_cast<ExprStmt*>(
                        branch.body->statements.back().get())) {
                    collect(tail->expr.get());
                }
            }
        }
    };
    // The proven may-set is complete: a safe body may only
    // return a borrow of a borrow-typed input or a static
    // (CAT0114 in the defining body), and a branch merge
    // borrows exactly its branch candidates. Acquire exactly
    // that set. Only an unproven set (a closure call through
    // a fn parameter, a foreign result) falls back to the
    // conservative collection above.
    if (const auto proven = borrowCandidateSet(source)) {
        candidates.clear();
        for (const BorrowToken& token : *proven) {
            addCandidate(token);
        }
    } else {
        collect(source);
    }

    // A proven static claim the obtaining call makes
    // guards the carrier even when the candidate set
    // itself is unproven: a literal accessor closure
    // (`call_any[Holder](ref h, |x| x.f())`) has no
    // candidate set (its return names its parameter),
    // so the fallback collection above named only the
    // holder place and dropped the claim root the
    // event summary proves -- the first result held
    // no static guard, a second live claim passed
    // `check`, and the program aborted `already
    // taken` (Koda release-alpha residual; the bound
    // accessor form was already CAT0202). Only an
    // obtaining expression stamps: holding a closure
    // value claims nothing until it is called.
    if (dynamic_cast<const CallExpr*>(source) ||
        dynamic_cast<const BinaryExpr*>(source) ||
        dynamic_cast<const IfExpr*>(source) ||
        dynamic_cast<const PickExpr*>(source)) {
        for (const BorrowToken& token :
             claimEventStaticTokens(source)) {
            addCandidate(token);
        }
    }

    // A Span carrier that contains an fn (`Span[fn]`,
    // `Maybe[Span[fn]]`) takes this candidate path so the
    // capture owners are guarded too, but the candidate
    // reset below downgraded its own owner token to a
    // shared borrow, losing the proven-mutable proof a
    // plain `Span[String]` keeps through
    // resolveBorrowToken: a writable Span[fn] could not be
    // created at all. Resolve the single-token span proof
    // once and restore `ref mut` on exactly the candidate
    // naming that owner place; capture-guard candidates on
    // other owners stay shared, and a shared span source
    // resolves to `ref` and upgrades nothing.
    std::optional<BorrowToken> spanProofToken;
    if (carrierType.name == "Span" ||
        isBorrowedSpanMaybeType(carrierType)) {
        spanProofToken =
            resolveBorrowToken(source, carrierType, false, true);
    }
    // A view over an fn container (`ref mut Vec[fn]`,
    // `ref mut Holder` with an fn field) is exclusive over
    // the container place only; the capture owners a
    // stored closure views stay guarded at their own
    // kind, exactly as the Span[fn] proof above keeps
    // capture candidates shared. Resetting every
    // candidate to the view kind upgraded a shared
    // capture guard to `ref mut` of its owner, so handing
    // an already-stashed container to a second helper
    // (`stash(ref text, ref mut box)` twice, `val r =
    // ref mut box`) conflicted with the very closure it
    // holds. The place candidate is the one naming the
    // borrowed place itself; every other candidate keeps
    // its source kind and nests under its source token.
    std::optional<BorrowToken> viewPlaceToken;
    // The carrier spelling may be generic (`ref mut
    // Vec[T]`) while the actual source value carries the
    // fn element (`ref mut Vec[fn]`): the place/guard
    // split below is a fact about the value being
    // guarded, so the actual source type names it too.
    // Reading only the generic spelling upgraded every
    // candidate to `ref mut` of the whole owner and the
    // exact generic self-store conflicted with itself
    // (integrasi46 audit).
    if (carrierType.isView() &&
        (typeContainsFnDeep(carrierType) ||
         typeContainsFnDeep(typeOfExpr(source)))) {
        const Expr* placeExpr = source;
        if (const auto* borrow =
                dynamic_cast<const BorrowExpr*>(source)) {
            placeExpr = borrow->target.get();
        }
        if (dynamic_cast<const IdentExpr*>(placeExpr) ||
            dynamic_cast<const MemberExpr*>(placeExpr) ||
            dynamic_cast<const IndexExpr*>(placeExpr)) {
            viewPlaceToken = resolveBorrowPath(
                const_cast<Expr*>(placeExpr));
        }
    }
    // The place token of a view/Span carrier over an
    // fn container (`val fs = ref mut self.fs`, a Span
    // derived from that alias) and the capture guard
    // naming an ancestor place of the same root (the
    // stored closures may borrow a sibling field, so
    // the guard names the whole owner) are one borrow
    // family: the guard nests under the place token,
    // exactly as a reborrow nests under its source.
    // Without the nesting the guard conflicted with
    // the very alias it protects, so a `ref mut` alias
    // to an fn-carrying field was rejected while the
    // direct field form was exact. The guard still
    // conflicts with every other borrow/mutation of
    // the owner (a sibling field change while the
    // alias or its Span is live), and it releases at
    // the carrier's last use like any capture guard.
    // The source binding a derived carrier names
    // through its root ident (`g`, `g.get(...)`,
    // `g.span()`): its lexical token is the place
    // token when no view/Span spelling named one
    // (a `Maybe[ref fn]` picked from an Arena slot
    // carrier), so the family scan below can nest
    // the place clone under the carrier's own
    // guard clone exactly as the receiver form does.
    const IdentExpr* sourceIdent = nullptr;
    {
        const Expr* root = source;
        while (root && !sourceIdent) {
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(root)) {
                sourceIdent = ident;
            } else if (const auto* call =
                           dynamic_cast<const CallExpr*>(
                               root)) {
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                root = member ? member->object.get()
                              : nullptr;
            } else if (const auto* member =
                           dynamic_cast<const MemberExpr*>(
                               root)) {
                root = member->object.get();
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(
                               root)) {
                root = index->object.get();
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(
                               root)) {
                root = borrow->target.get();
            } else {
                root = nullptr;
            }
        }
    }
    std::optional<size_t> placeTokenId;
    std::optional<BorrowToken> placeToken;
    if (viewPlaceToken.has_value()) {
        placeToken = viewPlaceToken;
    } else if (spanProofToken.has_value() &&
               spanProofToken->viewKind == "ref mut") {
        placeToken = spanProofToken;
    } else if (sourceIdent) {
        const auto sourceIt =
            varStates.find(sourceIdent->name);
        if (sourceIt != varStates.end() &&
            sourceIt->second.lexicalBorrow.has_value()) {
            for (const BorrowToken& candidate :
                 candidates) {
                if (candidate.rootBindingIdentity ==
                        sourceIt->second.lexicalBorrow
                            ->rootBindingIdentity &&
                    candidate.accessPath ==
                        sourceIt->second.lexicalBorrow
                            ->accessPath) {
                    placeToken =
                        *sourceIt->second.lexicalBorrow;
                    break;
                }
            }
            // A place rooted at the carrier binding
            // (`g.fs.push(...)`, `val fs = ref mut
            // g.fs` where `g` is an Arena/Pool
            // `try_get_mut` payload holding a shape
            // with an fn field) names no candidate at
            // the lexical path itself: the place
            // candidate sits one field step deeper,
            // and without naming it the family scan
            // below never ran, so the receiver/alias
            // reborrow conflicted with the carrier's
            // own guard clone while the Map `get_mut`
            // and direct forms were exact. The place
            // candidate is the deepest candidate under
            // the lexical path on the same root; only
            // a carrier binding (view/carrier type)
            // has a family to suspend this way.
            if (!placeToken.has_value() &&
                (sourceIt->second.type->isView() ||
                 isBorrowCarrierType(
                     sourceIt->second.type))) {
                const BorrowToken& lexical =
                    *sourceIt->second.lexicalBorrow;
                for (const BorrowToken& candidate :
                     candidates) {
                    if (candidate.rootBindingIdentity ==
                            lexical.rootBindingIdentity &&
                        candidate.accessPath.size() >
                            lexical.accessPath.size() &&
                        std::equal(
                            lexical.accessPath.begin(),
                            lexical.accessPath.end(),
                            candidate.accessPath.begin()) &&
                        (!placeToken.has_value() ||
                         candidate.accessPath.size() >
                             placeToken->accessPath
                                 .size())) {
                        placeToken = candidate;
                    }
                }
            }
        }
    }
    if (placeToken.has_value()) {
        for (const BorrowToken& candidate : candidates) {
            if (candidate.rootBindingIdentity ==
                    placeToken->rootBindingIdentity &&
                candidate.accessPath ==
                    placeToken->accessPath &&
                candidate.borrowId != 0) {
                // The place candidate derives from a live
                // carrier token (an alias's lexical
                // token): its acquired clone nests under
                // that token, whose id is the ancestor
                // the guard must also name.
                placeTokenId = candidate.borrowId;
            }
        }
    }
    // The place candidate's acquired clone must also
    // nest under the ancestor guard tokens already
    // live on the owner (tagged with the source
    // carrier): acquiring the receiver/Span reborrow
    // of an fn-field alias otherwise conflicted with
    // the guard that protects that very alias, while
    // the direct field form acquired no guard at all.
    std::vector<size_t> ancestorGuardIds;
    if (placeToken.has_value()) {
        for (const BorrowToken& candidate : candidates) {
            if (candidate.borrowId != 0 &&
                candidate.rootBindingIdentity ==
                    placeToken->rootBindingIdentity &&
                candidate.accessPath.size() <
                    placeToken->accessPath.size() &&
                std::equal(candidate.accessPath.begin(),
                           candidate.accessPath.end(),
                           placeToken->accessPath.begin())) {
                ancestorGuardIds.push_back(candidate.borrowId);
            }
        }
        // The source carrier's own borrow family: a
        // guard clone tagged with the source binding
        // at the place path itself (an Arena/Pool
        // `try_get_mut` payload, whose place path is
        // the container root with no element step, so
        // the guard naming that same root is not a
        // strict ancestor and the candidate dedup by
        // root+path dropped it from the set above).
        // The receiver reborrow of that carrier
        // suspends its family exactly as the
        // single-token path does; without this every
        // storing builtin with an fn-deep argument
        // through an Arena/Pool slot carrier
        // (`g.push(closure)`) conflicted with the
        // carrier's own guard clone, while the Map
        // `get_mut` form (place path one element step
        // deeper than its guard) was exact. A
        // stored-element guard is never in this
        // family scan: it is tagged with the sibling
        // carrier, not the source binding, so an
        // extracting receiver still conflicts with it.
        // A carrier derived from the source binding
        // (`g.get(...)`, `g.span()` bound or picked)
        // names the same family through its root
        // ident, exactly as the direct receiver does.
        // Only a carrier binding (view/carrier type)
        // has a family to suspend: an owned root
        // (`go(ref mut h)` over a holder whose stored
        // closure borrows its sibling) must keep
        // conflicting with the guard tagged with
        // that root, or the callee could grow the
        // sibling and call the stored closure.
        const auto sourceStateIt =
            sourceIdent
                ? varStates.find(sourceIdent->name)
                : varStates.end();
        if (sourceIdent &&
            sourceStateIt != varStates.end() &&
            (sourceStateIt->second.type->isView() ||
             isBorrowCarrierType(
                 sourceStateIt->second.type))) {
            std::vector<std::string> sourceKeys;
            if (!sourceIdent->backendBindingKey.empty()) {
                sourceKeys.push_back(
                    sourceIdent->backendBindingKey);
            }
            const auto sourceIt =
                varStates.find(sourceIdent->name);
            if (sourceIt != varStates.end() &&
                !sourceIt->second.backendBindingKey
                     .empty()) {
                sourceKeys.push_back(
                    sourceIt->second.backendBindingKey
                        .str());
            }
            // A pick payload's guard clone is tagged
            // with the pattern binding's key, which
            // neither the ident nor the tracked
            // state spells: the lexical token's own
            // carrier key names it (the field-place
            // receiver `g.fs.push(...)` conflicted
            // with that clone while the direct
            // receiver nested under it by source id).
            if (sourceIt != varStates.end() &&
                sourceIt->second.lexicalBorrow
                    .has_value() &&
                !sourceIt->second.lexicalBorrow
                     ->carrierBindingKey.empty()) {
                sourceKeys.push_back(
                    sourceIt->second.lexicalBorrow
                        ->carrierBindingKey);
            }
            for (const auto& [ownerName, ownerState] :
                 varStates) {
                (void)ownerName;
                for (const BorrowToken& active :
                     ownerState.activeBorrows) {
                    if (active.borrowId != 0 &&
                        !active.storedElementGuard &&
                        std::find(sourceKeys.begin(),
                                  sourceKeys.end(),
                                  active.carrierBindingKey) !=
                            sourceKeys.end() &&
                        active.rootBindingIdentity ==
                            placeToken->rootBindingIdentity &&
                        active.accessPath.size() <=
                            placeToken->accessPath.size() &&
                        std::equal(active.accessPath.begin(),
                                   active.accessPath.end(),
                                   placeToken->accessPath
                                       .begin())) {
                        ancestorGuardIds.push_back(
                            active.borrowId);
                    }
                }
            }
        }
        // Guards already cloned onto this carrier by
        // adoptClosureValue (`var v = fs.span()` clones
        // the alias guard onto `v` before candidate
        // acquisition) are the same family: the place
        // clone nests under them too.
        if (!carrierKey.empty()) {
            for (const auto& [ownerName, ownerState] :
                 varStates) {
                (void)ownerName;
                for (const BorrowToken& active :
                     ownerState.activeBorrows) {
                    if (active.carrierBindingKey ==
                            carrierKey &&
                        active.borrowId != 0 &&
                        active.rootBindingIdentity ==
                            placeToken->rootBindingIdentity &&
                        active.accessPath.size() <
                            placeToken->accessPath.size() &&
                        std::equal(active.accessPath.begin(),
                                   active.accessPath.end(),
                                   placeToken->accessPath
                                       .begin())) {
                        ancestorGuardIds.push_back(
                            active.borrowId);
                    }
                }
            }
        }
    }
    if (placeToken.has_value()) {
        // Acquire the place token before its ancestor
        // guards: the guard clone then nests under the
        // acquired place clone (placeTokenId below),
        // and the place clone nests under the live
        // guard tokens (ancestorGuardIds above). The
        // reverse order left the place clone
        // conflicting with the guard clone just
        // acquired for the same carrier.
        std::stable_partition(
            candidates.begin(), candidates.end(),
            [&](const BorrowToken& candidate) {
                return candidate.rootBindingIdentity ==
                           placeToken->rootBindingIdentity &&
                       candidate.accessPath ==
                           placeToken->accessPath;
            });
    }
    std::vector<BorrowToken> acquired;
    for (BorrowToken candidate : candidates) {
        const auto ownerPosition =
            findBindingPosition(candidate.rootBindingIdentity);
        if (checkScope && ownerPosition.has_value() &&
            ownerPosition->first > targetDepth) {
            reportError(
                node,
                "Borrowed view `" + carrierType.describeDiagnostic() +
                    "` would still be in use after the value it "
                    "refers to is gone. Hint: keep the view inside "
                    "the block where its owner lives, or return a "
                    "view only from a ref parameter.");
            continue;
        }
        const std::string sourceKind = candidate.viewKind;
        const size_t sourceBorrowId = candidate.borrowId;
        candidate.viewKind = carrierType.name == "MutBytes"
            ? "ref mut"
            : carrierType.viewKind == "raw" ? "ref"
            : carrierType.isView() ? carrierType.viewKind
            : isBorrowedArenaResultType(carrierType)
                ? carrierType.params.front().viewKind
                : "ref";
        if (viewPlaceToken.has_value() &&
            !(candidate.rootBindingIdentity ==
                  viewPlaceToken->rootBindingIdentity &&
              candidate.accessPath ==
                  viewPlaceToken->accessPath)) {
            candidate.viewKind =
                sourceKind.empty() ? "ref" : sourceKind;
        }
        const bool spanProofMatched =
            spanProofToken.has_value() &&
            spanProofToken->viewKind == "ref mut" &&
            candidate.rootBindingIdentity ==
                spanProofToken->rootBindingIdentity &&
            candidate.accessPath == spanProofToken->accessPath;
        if (spanProofMatched) {
            candidate.viewKind = "ref mut";
            // The proof token's ancestors (the
            // closure capture guard family it
            // derives from) suspend for this
            // clone exactly as for the proof
            // token itself.
            for (const size_t ancestor :
                 spanProofToken
                     ->reborrowAncestorIds) {
                if (std::find(
                        candidate.reborrowAncestorIds
                            .begin(),
                        candidate.reborrowAncestorIds
                            .end(),
                        ancestor) ==
                    candidate.reborrowAncestorIds
                        .end()) {
                    candidate.reborrowAncestorIds
                        .push_back(ancestor);
                }
            }
        }
        if (!spanProofMatched &&
            sourceBorrowId != 0 && sourceKind == "ref" &&
            candidate.viewKind == "ref mut" &&
            candidate.rootBindingIdentity.rfind("static:", 0) !=
                0) {
            // A candidate nested under a live shared carrier
            // (the `Maybe[ref fn]` a Map `get` hands back,
            // whose payload closure then claims a static)
            // guards its owner shared: upgrading it to
            // `ref mut` conflicted with the very carrier
            // borrow it derives from, so one extracted
            // claim through Map get/get_mut could never be
            // legal. A `ref mut` result's exclusive source
            // is already `ref mut` (or the static claim
            // below); a shared source cannot be upgraded by
            // a safe body, and the shared guard still blocks
            // mutating/moving the owner while the result
            // lives. A proven writable Span derivation
            // is the exception (integrasi63 residual):
            // a local closure capturing the `ref mut`
            // owner and returning its `try_span`
            // wrapper carries a shared-kind capture
            // clone as its candidate source, but the
            // body proof derives the view from the
            // exclusive capture, so the bound wrapper
            // is the unique mutable view exactly as
            // the direct bound form is; a shared
            // capture proves nothing and never
            // matches the span proof.
            candidate.viewKind = "ref";
        }
        if (candidate.rootBindingIdentity.rfind("static:", 0) ==
                0 &&
            sourceKind == "ref mut") {
            // The claim is exclusive whatever the receiving
            // view kind; seed the root entry an imported
            // claim names (a local root is seeded per
            // function in checkFnDecl).
            candidate.viewKind = "ref mut";
            if (!varStates.contains(candidate.rootName)) {
                TrackedVar root;
                root.type.mut().name = "Pool";
                root.type.mut().category = TypeCategory::Owned;
                root.storageState = StorageState::Initialized;
                root.bindingIdentity =
                    candidate.rootBindingIdentity;
                varStates[candidate.rootName] = std::move(root);
            }
        }
        candidate.borrowId = nextBorrowId++;
        // A token derived from a live carrier token (a copy, a
        // merge branch naming that carrier, a pick payload) is
        // nested under it, as a reborrow is: the source token
        // and its ancestors are suspended, every other active
        // borrow still conflicts. Upgrading a shared source to
        // `ref mut` earns no exemption and conflicts with the
        // source token itself. A proven writable
        // Span derivation through a local closure
        // (integrasi63 residual) is the exception:
        // its candidate source is the closure's
        // shared-kind capture guard, and the bound
        // wrapper is nested under that guard
        // exactly as the direct bound form nests
        // under its receiver borrow, so assigning
        // through the picked view does not
        // conflict with the capture it derives
        // from.
        if (sourceBorrowId != 0 &&
            (spanProofMatched ||
             !(candidate.viewKind == "ref mut" &&
               sourceKind != "ref mut")) &&
            std::find(candidate.reborrowAncestorIds.begin(),
                      candidate.reborrowAncestorIds.end(),
                      sourceBorrowId) ==
                candidate.reborrowAncestorIds.end()) {
            candidate.reborrowAncestorIds.push_back(
                sourceBorrowId);
            // The source token's own ancestors are
            // suspended with it (a pick payload
            // nested under its wrapper, itself
            // nested under a closure capture
            // guard, integrasi63 residual).
            for (const auto& [ownerName, ownerState] :
                 varStates) {
                (void)ownerName;
                for (const BorrowToken& active :
                     ownerState.activeBorrows) {
                    if (active.borrowId ==
                        sourceBorrowId) {
                        for (const size_t ancestor :
                             active
                                 .reborrowAncestorIds) {
                            if (std::find(
                                    candidate
                                        .reborrowAncestorIds
                                        .begin(),
                                    candidate
                                        .reborrowAncestorIds
                                        .end(),
                                    ancestor) ==
                                candidate
                                    .reborrowAncestorIds
                                    .end()) {
                                candidate
                                    .reborrowAncestorIds
                                    .push_back(ancestor);
                            }
                        }
                    }
                }
            }
        }
        // A live token nested under the candidate's
        // source token is the very borrow this guard
        // derives from (a pick payload's lexical token
        // under its scrutinee guard, captured by a
        // closure): the shared guard clone coexists with
        // it, exactly as it coexists with the source.
        // Without this the closure capturing the payload
        // conflicted with the payload's own borrow.
        if (sourceBorrowId != 0 &&
            candidate.viewKind != "ref mut") {
            for (const auto& [ownerName, ownerState] :
                 varStates) {
                (void)ownerName;
                for (const BorrowToken& active :
                     ownerState.activeBorrows) {
                    if (active.rootBindingIdentity ==
                            candidate.rootBindingIdentity &&
                        std::find(
                            active.reborrowAncestorIds.begin(),
                            active.reborrowAncestorIds.end(),
                            sourceBorrowId) !=
                            active.reborrowAncestorIds.end() &&
                        std::find(
                            candidate.reborrowAncestorIds
                                .begin(),
                            candidate.reborrowAncestorIds
                                .end(),
                            active.borrowId) ==
                            candidate.reborrowAncestorIds
                                .end()) {
                        candidate.reborrowAncestorIds.push_back(
                            active.borrowId);
                    }
                }
            }
        }
        candidate.carrierBindingKey = carrierKey;
        std::optional<BorrowToken> alreadyTagged;
        if (!carrierKey.empty()) {
            for (const auto& [ownerName, ownerState] : varStates) {
                (void)ownerName;
                for (const BorrowToken& active :
                     ownerState.activeBorrows) {
                    if (active.carrierBindingKey == carrierKey &&
                        active.rootBindingIdentity ==
                            candidate.rootBindingIdentity &&
                        active.accessPath == candidate.accessPath &&
                        (active.viewKind == candidate.viewKind ||
                         (active.viewKind == "ref mut" &&
                          candidate.viewKind == "ref"))) {
                        // An exclusive guard already tagged
                        // with this carrier covers a shared
                        // candidate for the same place: the
                        // move-capture clone of a `ref mut`
                        // carrier guards its owner `ref mut`,
                        // while candidate provenance names
                        // the same owner `ref` through the
                        // capture's lexical token.
                        alreadyTagged = active;
                    }
                }
            }
        }
        if (placeToken.has_value() &&
            candidate.rootBindingIdentity ==
                placeToken->rootBindingIdentity &&
            candidate.accessPath.size() <
                placeToken->accessPath.size() &&
            std::equal(candidate.accessPath.begin(),
                       candidate.accessPath.end(),
                       placeToken->accessPath.begin()) &&
            (candidate.viewKind != "ref mut" ||
             std::find(ancestorGuardIds.begin(),
                       ancestorGuardIds.end(),
                       sourceBorrowId) !=
                 ancestorGuardIds.end())) {
            // Ancestor capture guard of the place token:
            // nest under the place borrow (acquired in
            // this loop, or the live carrier token it
            // derives from) so the alias/Span itself is
            // exact while sibling mutation still
            // conflicts with the guard. An Arena/Pool
            // carrier's guard clone is `ref mut`-kind
            // where a Map carrier's is shared, so the
            // kind gate alone left the field-place
            // receiver (`g.fs.push(...)`) conflicting
            // with its own carrier family: a guard the
            // family scan proved the source carrier's
            // own (its source id is an ancestor guard)
            // nests whatever its kind, and suspends
            // the whole family exactly as the place
            // clone does below. A stored-element guard
            // is never in that scan, so extracting the
            // guarded sibling still conflicts.
            const std::optional<size_t> ancestorId =
                placeTokenId.has_value()
                    ? placeTokenId
                    : (acquired.empty()
                           ? std::nullopt
                           : std::optional<size_t>(
                                 acquired.front().borrowId));
            if (ancestorId.has_value() &&
                std::find(candidate.reborrowAncestorIds.begin(),
                          candidate.reborrowAncestorIds.end(),
                          *ancestorId) ==
                    candidate.reborrowAncestorIds.end()) {
                candidate.reborrowAncestorIds.push_back(
                    *ancestorId);
            }
            if (std::find(ancestorGuardIds.begin(),
                          ancestorGuardIds.end(),
                          sourceBorrowId) !=
                ancestorGuardIds.end()) {
                for (const size_t guardId :
                     ancestorGuardIds) {
                    if (std::find(
                            candidate
                                .reborrowAncestorIds
                                .begin(),
                            candidate
                                .reborrowAncestorIds
                                .end(),
                            guardId) ==
                        candidate.reborrowAncestorIds
                            .end()) {
                        candidate.reborrowAncestorIds
                            .push_back(guardId);
                    }
                }
            }
        }
        if (placeToken.has_value() &&
            candidate.rootBindingIdentity ==
                placeToken->rootBindingIdentity &&
            candidate.accessPath ==
                placeToken->accessPath) {
            // The place clone nests under the ancestor
            // guards whatever its kind: a shared
            // receiver through the carrier (`g.get`)
            // is the carrier's own reborrow exactly as
            // the `ref mut` storing receiver is, and
            // an Arena/Pool carrier's guard clone is
            // `ref mut`-kind where a Map carrier's is
            // shared, so gating on `ref mut` left the
            // shared form conflicting with its own
            // carrier family. Only the one candidate
            // at the exact place path reaches here
            // (candidates dedup by root+path); guard
            // candidates at an ancestor path nest
            // under the place borrow above instead.
            for (const size_t guardId : ancestorGuardIds) {
                if (std::find(candidate.reborrowAncestorIds.begin(),
                              candidate.reborrowAncestorIds.end(),
                              guardId) ==
                    candidate.reborrowAncestorIds.end()) {
                    candidate.reborrowAncestorIds.push_back(
                        guardId);
                }
            }
        }
        if (spanProofMatched && !carrierKey.empty()) {
            // A guard clone already tagged with
            // this carrier (adoptClosureValue
            // cloned the closure capture guard
            // onto the bound wrapper before
            // candidate acquisition) is the same
            // borrow family: the proven writable
            // clone nests under it instead of
            // conflicting with its own guard.
            for (const auto& [ownerName, ownerState] :
                 varStates) {
                (void)ownerName;
                for (const BorrowToken& active :
                     ownerState.activeBorrows) {
                    if (active.carrierBindingKey ==
                            carrierKey &&
                        active.rootBindingIdentity ==
                            candidate
                                .rootBindingIdentity &&
                        active.accessPath ==
                            candidate.accessPath &&
                        active.borrowId != 0 &&
                        std::find(
                            candidate
                                .reborrowAncestorIds
                                .begin(),
                            candidate
                                .reborrowAncestorIds
                                .end(),
                            active.borrowId) ==
                            candidate
                                .reborrowAncestorIds
                                .end()) {
                        candidate.reborrowAncestorIds
                            .push_back(active.borrowId);
                    }
                }
            }
        }
        if (alreadyTagged.has_value()) {
            // Report the guard already in place: the
            // receiving carrier's lexical token names it
            // (a writable `Span[fn]` binding whose
            // candidate tokens adoptClosureValue acquired
            // first keeps its proven-mutable lexical
            // token, instead of an empty acquired set
            // leaving the binding proof-less). Transient
            // acquisitions pass an empty carrier key and
            // never take this path, so no caller releases
            // a guard it did not acquire here.
            acquired.push_back(*alreadyTagged);
            continue;
        }
        if (!candidate.originSpan.isValid()) {
            candidate.originSpan = source->span;
        }
        if (acquireBorrowToken(candidate, source)) {
            if (placeToken.has_value() &&
                candidate.rootBindingIdentity ==
                    placeToken->rootBindingIdentity &&
                candidate.accessPath ==
                    placeToken->accessPath) {
                placeTokenId = candidate.borrowId;
            }
            acquired.push_back(candidate);
        }
    }
    return acquired;
}

} // namespace claw::frontend
