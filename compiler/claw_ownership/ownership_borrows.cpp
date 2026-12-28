#include "claw_ownership/ownership_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

namespace claw::frontend {

using namespace ownership_detail;

void OwnershipChecker::acquireView(Expr* expr, const ResolvedType& viewType, bool spanReceiver) {
    // A carrier temporary whose may-set names several owners
    // (a branch merge passed by value, an unproven contract
    // call) is held across the remaining arguments and the
    // call: guard every candidate owner, not only the one
    // resolved token, so a later `ref mut` argument aliasing
    // any candidate conflicts at `check`.
    if (!spanReceiver && isBorrowCarrierType(viewType) &&
        carrierNeedsCandidateTokens(expr)) {
        auto acquired = acquireCarrierCandidateTokens(
            expr, viewType, {}, expr,
            scopeStack.empty() ? 0 : scopeStack.size() - 1,
            false);
        if (!acquired.empty()) {
            auto& held = transientCarrierTokens[expr];
            held.insert(held.end(), acquired.begin(),
                        acquired.end());
        }
        return;
    }
    if (const auto token = resolveBorrowToken(expr, viewType, spanReceiver)) {
        acquireBorrowToken(*token, expr);
    }
}

void OwnershipChecker::releaseView(Expr* expr, const ResolvedType& viewType, bool spanReceiver) {
    if (const auto held = transientCarrierTokens.find(expr);
        held != transientCarrierTokens.end()) {
        for (const BorrowToken& token : held->second) {
            releaseBorrowTokenById(token);
        }
        transientCarrierTokens.erase(held);
        return;
    }
    if (const auto token = resolveBorrowToken(expr, viewType, spanReceiver)) {
        releaseBorrowToken(*token);
    }
}

void OwnershipChecker::acquireReceiverView(Expr* expr, const ResolvedType& viewType) {
    // A merged/unproven carrier receiver guards every
    // candidate owner across the call's arguments, exactly
    // like a carrier argument above.
    if (isBorrowCarrierType(viewType) &&
        carrierNeedsCandidateTokens(expr)) {
        auto acquired = acquireCarrierCandidateTokens(
            expr, viewType, {}, expr,
            scopeStack.empty() ? 0 : scopeStack.size() - 1,
            false);
        if (!acquired.empty()) {
            auto& held = transientCarrierTokens[expr];
            held.insert(held.end(), acquired.begin(),
                        acquired.end());
        }
        return;
    }
    auto token = resolveBorrowToken(expr, viewType);
    if (!token.has_value()) {
        return;
    }
    const ResolvedType receiverExprType = typeOfExpr(expr);
    if (receiverExprType.isView()) {
        if (const auto source = resolveSpanReborrowSource(expr);
            source.has_value() && source->hasLexicalChain &&
            !(token->viewKind == "ref mut" && source->viewKind != "ref mut")) {
            token->reborrowAncestorIds = source->ancestorIds;
        }
    }
    acquireBorrowToken(*token, expr);
}

void OwnershipChecker::releaseReceiverView(Expr* expr, const ResolvedType& viewType) {
    if (const auto held = transientCarrierTokens.find(expr);
        held != transientCarrierTokens.end()) {
        for (const BorrowToken& token : held->second) {
            releaseBorrowTokenById(token);
        }
        transientCarrierTokens.erase(held);
        return;
    }
    if (const auto token = resolveBorrowToken(expr, viewType)) {
        releaseBorrowToken(*token);
    }
}

bool OwnershipChecker::carrierNeedsCandidateTokens(
    Expr* source) const {
    // A view-shape value carries borrowed fields without a
    // top-level carrier spelling; its candidate owners guard
    // the binding exactly like a Span/Str carrier's do.
    if (!source || !typeCarriesBorrow(typeOfExpr(source))) {
        return false;
    }
    if (callResultSourceUnproven(source) ||
        operatorResultSourceUnproven(source)) {
        return true;
    }
    const auto candidates = borrowCandidateSet(source);
    if (typeContainsFnDeep(typeOfExpr(source))) {
        // A borrow carrier containing an fn (`Span[fn]`,
        // `ref Vec[fn]`, `ref fn`) guards the whole proven
        // candidate set: the owner place the view borrows
        // plus any capture owners tagged on it. The
        // single-token path would name only one of those, so
        // a one-candidate set still takes this path; an
        // unproven set keeps the conservative slot token.
        return candidates.has_value();
    }
    if (!candidates.has_value()) {
        return false;
    }
    if (candidates->size() > 1) {
        return true;
    }
    // A single candidate confined to a field path by a
    // callee return equation (`self.values.span()` through
    // a contract dispatch): the representative token would
    // name the whole owner root and block disjoint-field
    // mutation, so guard the confined candidate instead.
    if (candidates->size() == 1 &&
        !candidates->front().accessPath.empty() &&
        (dynamic_cast<CallExpr*>(source) ||
         dynamic_cast<BinaryExpr*>(source))) {
        return true;
    }
    // A single static Pool claim temporary (`use(claim())`
    // beside a live claim, two claim arguments in one call)
    // has no representative input token to hold: the claim
    // token itself is the guard across the remaining
    // arguments and the call.
    return candidates->size() == 1 &&
        candidates->front().rootBindingIdentity.rfind(
            "static:", 0) == 0;
}

void OwnershipChecker::releaseBorrowTokenById(
    const BorrowToken& token) {
    if (token.borrowId == 0 ||
        token.rootBindingIdentity.empty()) {
        return;
    }
    const auto it = varStates.find(borrowTokenRootEntryKey(token));
    if (it == varStates.end() ||
        it->second.bindingIdentity !=
            token.rootBindingIdentity) {
        return;
    }
    auto& borrows = it->second.activeBorrows;
    borrows.eraseIf([&](const BorrowToken& active) {
                return active.borrowId == token.borrowId;
            });
}

std::optional<std::string> OwnershipChecker::borrowCarrierVariant(
    const Expr* expr) const {
    if (!expr || !semantic) return std::nullopt;
    const auto it = semantic->result().choiceConstructors.find(expr);
    if (it == semantic->result().choiceConstructors.end() ||
        !(isBorrowedStrMaybeType(it->second.resultType) ||
          isBorrowedSpanMaybeType(it->second.resultType) ||
          isBorrowedArenaResultType(it->second.resultType))) {
        return std::nullopt;
    }
    return it->second.variantName;
}

bool OwnershipChecker::isStaticBorrowExpr(Expr* expr) const {
    if (!expr) return false;
    const auto cached = borrowProvenance.find(expr);
    if (cached != borrowProvenance.end()) return cached->second.isStaticBorrow;
    if (dynamic_cast<StringExpr*>(expr)) return true;
    // A payload-less carrier borrows no owner, and a carrier
    // wrapping a static payload borrows none either: `None`,
    // `Fail(...)`, and `Some("static")` merge with a
    // view-carrying branch without adding an owner.
    if (const auto variant = borrowCarrierVariant(expr)) {
        if (*variant == "None" || *variant == "Fail") return true;
        if ((*variant == "Some" || *variant == "Ok") &&
            dynamic_cast<CallExpr*>(expr) &&
            dynamic_cast<CallExpr*>(expr)->args.size() == 1) {
            return isStaticBorrowExpr(
                dynamic_cast<CallExpr*>(expr)->args.front().get());
        }
        return false;
    }
    if (auto* ident = dynamic_cast<IdentExpr*>(expr)) {
        const auto it = varStates.find(ident->name);
        return it != varStates.end() && it->second.isStaticBorrow;
    }
    if (auto* borrow = dynamic_cast<BorrowExpr*>(expr))
        return isStaticBorrowExpr(borrow->target.get());
    if (auto* binary = dynamic_cast<BinaryExpr*>(expr)) {
        // A body-proven static operator return borrows no
        // owner, like a proven static call.
        const FunctionSignature* signature =
            resolveOperatorSignature(binary);
        return signature && signature->viewReturnSourceProven &&
            signature->hasViewReturnSourceSummary() &&
            signature->viewReturnSources().empty();
    }
    if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        const auto tail = [](const BlockStmt* block) -> Expr* {
            if (!block || block->statements.empty()) return nullptr;
            auto* stmt = dynamic_cast<ExprStmt*>(block->statements.back().get());
            return stmt ? stmt->expr.get() : nullptr;
        };
        return isStaticBorrowExpr(tail(ifExpr->thenBlock.get())) &&
            isStaticBorrowExpr(tail(ifExpr->elseBlock.get()));
    }
    if (auto* pick = dynamic_cast<PickExpr*>(expr)) {
        return !pick->branches.empty() && std::all_of(pick->branches.begin(), pick->branches.end(),
            [&](const PickBranch& branch) {
                if (!branch.body || branch.body->statements.empty()) return false;
                auto* stmt = dynamic_cast<ExprStmt*>(branch.body->statements.back().get());
                return stmt && isStaticBorrowExpr(stmt->expr.get());
            });
    }
    return false;
}

namespace {

// Candidate identity is the owner binding plus access path:
// the same owner reached through two borrow-typed inputs
// (`inner2(ref v, ref v)`) is one candidate, while two
// fields of one owner stay two, exactly as branch tokens
// compare. View kind and borrow id are not identity.
void addBorrowCandidate(std::vector<BorrowToken>& candidates,
                        const BorrowToken& token) {
    for (const BorrowToken& existing : candidates) {
        if (existing.rootBindingIdentity ==
                token.rootBindingIdentity &&
            existing.accessPath == token.accessPath) {
            return;
        }
    }
    candidates.push_back(token);
}

bool borrowCandidatesUsable(
    const std::vector<BorrowToken>& candidates) {
    return std::all_of(
        candidates.begin(), candidates.end(),
        [](const BorrowToken& token) {
            return !token.rootBindingIdentity.empty();
        });
}

// Exclusive root tokens for a signature's evaluated static
// Pool claims: `ref mut` whatever the returned view kind,
// because the claim itself is the one exclusive handle --
// downgrading the view to a shared `ref` does not make a
// second live claim legal. The root keys on the claim
// identity (`src.lib::pool`), never on a local name another
// module's same-named static could collide with.
void addStaticClaimCandidates(
    std::vector<BorrowToken>& candidates,
    const FunctionSignature* signature) {
    if (!signature) {
        return;
    }
    for (const std::string& claim :
         signature->viewReturnStaticClaims) {
        BorrowToken token;
        token.rootName = claim;
        token.viewKind = "ref mut";
        token.rootBindingIdentity = "static:" + claim;
        addBorrowCandidate(candidates, token);
    }
}

// Input expressions a call result may borrow from when the
// callee summary is exact: a builtin receiver/argument
// source, a body-proven return may-set (local fixpoint or
// export walk, however many parameters it names), or a
// static return with no borrow-typed input at all (empty
// list). Nullopt when the summary is conservative (a
// contract bound, an unproven export) or absent (closure,
// foreign): the caller then keeps every candidate input
// borrowed. A method's may-set counts `self` as source 0.
struct CallSourceInput {
    Expr* expr = nullptr;
    // Field/index paths of the callee parameter the result
    // is confined to, when the return equation proved them
    // (`self.values.span()`); nullopt borrows the whole
    // input root.
    std::optional<std::set<std::vector<std::string>>> paths;
};

std::optional<std::vector<CallSourceInput>> callSourceInputExprs(
    CallExpr* call, const FunctionSignature* signature,
    const std::optional<MethodSignature>& methodSignature) {
    auto* member = dynamic_cast<MemberExpr*>(call->callee.get());
    if (methodSignature.has_value() && methodSignature->isBuiltin) {
        if (methodSignature->viewReturnFromReceiver && member) {
            return std::vector<CallSourceInput>{
                {member->object.get(), std::nullopt}};
        }
        if (methodSignature->viewReturnSourceArg.has_value() &&
            *methodSignature->viewReturnSourceArg < call->args.size()) {
            return std::vector<CallSourceInput>{{call->args[
                *methodSignature->viewReturnSourceArg].get(),
                std::nullopt}};
        }
        return std::nullopt;
    }
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    if (!sig || sig->externalInfo.has_value()) {
        return std::nullopt;
    }
    if (!sig->viewReturnSourceProven && !sig->viewReturnIsStatic()) {
        if (sig->scopeReturnSourceParam.has_value() &&
            *sig->scopeReturnSourceParam !=
                std::numeric_limits<size_t>::max() &&
            *sig->scopeReturnSourceParam < call->args.size()) {
            return std::vector<CallSourceInput>{{call->args[
                *sig->scopeReturnSourceParam].get(), std::nullopt}};
        }
        return std::nullopt;
    }
    std::vector<CallSourceInput> inputs;
    const bool methodReceiver =
        methodSignature.has_value() && sig->receiverType.has_value();
    for (const size_t source : sig->viewReturnSources()) {
        CallSourceInput input;
        if (const auto paths =
                sig->viewReturnSourcePaths.find(source);
            paths != sig->viewReturnSourcePaths.end()) {
            input.paths = paths->second;
        }
        if (methodReceiver && source == 0 && member) {
            input.expr = member->object.get();
        } else {
            const size_t argIndex = methodReceiver ? source - 1 : source;
            if (argIndex >= call->args.size()) {
                return std::nullopt;
            }
            input.expr = call->args[argIndex].get();
        }
        inputs.push_back(std::move(input));
    }
    return inputs;
}

} // namespace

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
        if (const auto sourceInputs =
                callSourceInputExprs(call, signature, methodSignature)) {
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

BorrowProvenance OwnershipChecker::borrowProvenanceOf(
    Expr* expr) const {
    if (const auto cached = borrowProvenance.find(expr);
        cached != borrowProvenance.end()) {
        return cached->second;
    }
    BorrowProvenance provenance;
    provenance.isStaticBorrow = isStaticBorrowExpr(expr);
    if (const auto candidates = borrowCandidateSet(expr)) {
        provenance.candidatesKnown = true;
        provenance.candidates = *candidates;
        if (candidates->size() == 1) {
            provenance.token = candidates->front();
        } else if (candidates->empty()) {
            provenance.isStaticBorrow = true;
        }
    }
    if (!provenance.token.has_value() &&
        !provenance.isStaticBorrow) {
        // Wider or unknown may-set: keep the legacy resolved
        // token as the representative token; a receiving
        // binding acquires every proven candidate, and an
        // unknown set still cannot merge past the guard.
        provenance.token = resolveBorrowPath(expr);
    }
    return provenance;
}

bool OwnershipChecker::borrowProvenanceIsExact(Expr* expr) const {
    // Legacy exactness, kept for merges that were already
    // legal before candidate may-sets: a binding/place (even
    // a multi-candidate carrier ident, whose full set the
    // MIR gate tracks), a carrier wrapping an exact payload,
    // a builtin or body-proven call, or a branch merge of
    // exact tails. An unproven call is not exact here; it
    // merges only through the proven candidate union in the
    // merge checks.
    if (!expr) return false;
    if (isStaticBorrowExpr(expr)) return true;
    if (const auto variant = borrowCarrierVariant(expr)) {
        auto* call = dynamic_cast<CallExpr*>(expr);
        return (*variant == "Some" || *variant == "Ok") && call &&
            call->args.size() == 1 &&
            borrowProvenanceIsExact(call->args.front().get());
    }
    if (dynamic_cast<IdentExpr*>(expr)) return true;
    if (auto* member = dynamic_cast<MemberExpr*>(expr)) {
        return borrowProvenanceIsExact(member->object.get());
    }
    if (auto* index = dynamic_cast<IndexExpr*>(expr)) {
        return borrowProvenanceIsExact(index->object.get());
    }
    if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
        return borrowProvenanceIsExact(borrow->target.get());
    }
    const auto tailExact = [this](const BlockStmt* block) {
        if (!block || block->statements.empty()) return false;
        auto* stmt = dynamic_cast<ExprStmt*>(block->statements.back().get());
        return stmt && borrowProvenanceIsExact(stmt->expr.get());
    };
    if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        return tailExact(ifExpr->thenBlock.get()) &&
            tailExact(ifExpr->elseBlock.get());
    }
    if (auto* pick = dynamic_cast<PickExpr*>(expr)) {
        return !pick->branches.empty() &&
            std::all_of(pick->branches.begin(), pick->branches.end(),
                [&](const PickBranch& branch) {
                    return tailExact(branch.body.get());
                });
    }
    if (dynamic_cast<CallExpr*>(expr)) {
        return !callResultSourceUnproven(expr);
    }
    if (dynamic_cast<BinaryExpr*>(expr)) {
        return !operatorResultSourceUnproven(expr);
    }
    return false;
}

bool OwnershipChecker::branchLocalViewEscapes(
    Expr* expr,
    const ResolvedType& viewType,
    size_t branchScopeDepth) const {
    if (!isBorrowCarrierType(viewType) || scopeStack.empty() || branchScopeDepth >= scopeStack.size()) {
        return false;
    }
    if (isStaticBorrowExpr(expr)) {
        return false;
    }

    // A view whose owner was introduced in this branch (or a
    // nested block) is invalid once the branch result is used
    // by the enclosing expression. The candidate may-set
    // names every owner an unproven call may borrow, so a
    // branch-local candidate escapes even when the legacy
    // resolved token names an outer owner.
    if (const auto candidates = borrowCandidateSet(expr)) {
        return std::any_of(
            candidates->begin(), candidates->end(),
            [&](const BorrowToken& token) {
                const auto ownerPosition =
                    findBindingPosition(token.rootBindingIdentity);
                return ownerPosition.has_value() &&
                    ownerPosition->first >= branchScopeDepth;
            });
    }
    const auto token = resolveBorrowToken(expr, viewType);
    if (!token.has_value() || token->rootBindingIdentity.empty()) {
        return false;
    }
    const auto ownerPosition = findBindingPosition(token->rootBindingIdentity);
    return ownerPosition.has_value() && ownerPosition->first >= branchScopeDepth;
}

const FunctionSignature* OwnershipChecker::resolveOperatorSignature(
    const BinaryExpr* binary) const {
    if (!binary || !semantic) {
        return nullptr;
    }
    // The signature semantic analysis recorded for this
    // expression, specialized at its instantiation: a bound
    // operator on a type parameter has no `Type.method`
    // registry entry to find afterwards, and a generic
    // implementation's exact subset lives only there.
    if (const FunctionSignature* recorded =
            semantic->lookupOperatorSignature(binary)) {
        return recorded;
    }
    std::string opMethod;
    if (binary->op == "+") opMethod = "add";
    else if (binary->op == "-") opMethod = "sub";
    else if (binary->op == "*") opMethod = "mul";
    else if (binary->op == "/") opMethod = "div";
    else if (binary->op == "==" || binary->op == "!=") opMethod = "equal";
    else if (binary->op == "<" || binary->op == ">" ||
             binary->op == "<=" || binary->op == ">=") opMethod = "compare";
    if (opMethod.empty()) {
        return nullptr;
    }
    const ResolvedType leftType = typeOfExpr(binary->left.get());
    if (leftType.isUnknown()) {
        return nullptr;
    }
    const FunctionSignature* signature =
        semantic->lookupFunctionSignature(leftType.name + "." + opMethod);
    // A same-named shape from another module must not inherit
    // this module's operator (mirrors MIR lowering).
    if (signature && !leftType.nominalIdentity.empty() &&
        signature->receiverType.has_value() &&
        !signature->receiverType->nominalIdentity.empty() &&
        leftType.nominalIdentity !=
            signature->receiverType->nominalIdentity) {
        return nullptr;
    }
    return signature;
}

bool OwnershipChecker::operatorResultSourceUnproven(Expr* source) const {
    auto* binary = dynamic_cast<BinaryExpr*>(source);
    if (!binary || !isBorrowCarrierType(typeOfExpr(binary))) {
        return false;
    }
    const FunctionSignature* signature =
        resolveOperatorSignature(binary);
    if (!signature) {
        return true;
    }
    return !(signature->viewReturnSourceProven &&
             signature->hasViewReturnSourceSummary());
}

const FunctionSignature* OwnershipChecker::resolveCallSignature(const Expr* callee) const {
    return semantic->lookupCallableSignature(callee);
}

std::optional<MethodSignature> OwnershipChecker::resolveMethodSignature(const Expr* callee) const {
    return semantic->lookupMethodSignature(callee);
}

std::optional<BorrowToken> OwnershipChecker::resolveBorrowPath(Expr* expr) const {
    if (!expr) {
        return std::nullopt;
    }
    if (const auto cached = borrowProvenance.find(expr); cached != borrowProvenance.end()) {
        return cached->second.token;
    }

    if (auto* ident = dynamic_cast<IdentExpr*>(expr)) {
        const auto it = varStates.find(ident->name);
        if (it == varStates.end()) {
            return std::nullopt;
        }
        if (it->second.isStaticBorrow) {
            return std::nullopt;
        }
        if (it->second.lexicalBorrow.has_value()) {
            return *it->second.lexicalBorrow;
        }
        if (isBorrowRootType(it->second.type)) {
            // A static Pool root keys on its identity, so a
            // direct `take()` token and a forwarded claim
            // token share one active-borrow list.
            const std::string rootName =
                it->second.bindingIdentity.rfind("static:", 0) == 0
                    ? it->second.bindingIdentity.substr(7)
                    : ident->name;
            return BorrowToken{rootName, {}, {},
                               it->second.bindingIdentity};
        }
        return std::nullopt;
    }

    if (auto* member = dynamic_cast<MemberExpr*>(expr)) {
        auto path = resolveBorrowPath(member->object.get());
        if (!path.has_value()) {
            return std::nullopt;
        }
        path->accessPath.push_back(member->member);
        return path;
    }

    if (auto* index = dynamic_cast<IndexExpr*>(expr)) {
        auto path = resolveBorrowPath(index->object.get());
        if (!path.has_value()) {
            return std::nullopt;
        }
        path->accessPath.push_back("[]");
        return path;
    }

    if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
        return resolveBorrowPath(borrow->target.get());
    }

    if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        // A merge whose proven candidate may-set is a single
        // owner -- an exact view merged with `None`, or an
        // unproven call whose borrow-typed inputs all name
        // that owner merged with a payload-less branch --
        // binds exactly that candidate. A wider or unknown
        // set falls through to the legacy token logic below,
        // which keeps already-legal merges binding what they
        // bound before.
        if (const auto candidates = borrowCandidateSet(expr)) {
            if (candidates->size() == 1) {
                return candidates->front();
            }
            if (candidates->empty()) {
                return std::nullopt;
            }
        }
        auto tail = [](const BlockStmt* block) -> Expr* {
            if (!block || block->statements.empty()) return nullptr;
            auto* stmt = dynamic_cast<ExprStmt*>(block->statements.back().get());
            return stmt ? stmt->expr.get() : nullptr;
        };
        Expr* thenTail = tail(ifExpr->thenBlock.get());
        Expr* elseTail = tail(ifExpr->elseBlock.get());
        const auto thenToken = resolveBorrowPath(thenTail);
        const auto elseToken = resolveBorrowPath(elseTail);
        if (thenToken.has_value() && elseToken.has_value() && thenToken == elseToken) return thenToken;
        // One branch carries the view and the other provably
        // borrows no owner (`None`, `Fail(...)`, a static
        // payload): the merged carrier may borrow exactly the
        // view branch's owner, provided that branch's proven
        // candidate set collapses to that one owner (handled
        // above; this legacy path covers a resolved token
        // whose candidate set is wider or unknown).
        if (thenToken.has_value() && !elseToken.has_value() &&
            isStaticBorrowExpr(elseTail) &&
            borrowProvenanceIsExact(thenTail)) {
            return thenToken;
        }
        if (elseToken.has_value() && !thenToken.has_value() &&
            isStaticBorrowExpr(thenTail) &&
            borrowProvenanceIsExact(elseTail)) {
            return elseToken;
        }
        return std::nullopt;
    }
    if (auto* pickExpr = dynamic_cast<PickExpr*>(expr)) {
        if (const auto candidates = borrowCandidateSet(expr)) {
            if (candidates->size() == 1) {
                return candidates->front();
            }
            if (candidates->empty()) {
                return std::nullopt;
            }
        }
        std::optional<BorrowToken> common;
        bool sawPayloadLess = false;
        bool tokenBranchesExact = true;
        for (const auto& branch : pickExpr->branches) {
            if (!branch.body || branch.body->statements.empty()) return std::nullopt;
            auto* stmt = dynamic_cast<ExprStmt*>(branch.body->statements.back().get());
            if (!stmt) return std::nullopt;
            const auto token = resolveBorrowPath(stmt->expr.get());
            if (!token.has_value()) {
                // A payload-less branch (`None`, `Fail(...)`, a
                // static payload) adds no owner to the merge;
                // an unknown-provenance branch still does.
                if (!isStaticBorrowExpr(stmt->expr.get())) {
                    return std::nullopt;
                }
                sawPayloadLess = true;
                continue;
            }
            tokenBranchesExact = tokenBranchesExact &&
                borrowProvenanceIsExact(stmt->expr.get());
            if (!common.has_value()) common = token;
            else if (*common != *token) return std::nullopt;
        }
        if (sawPayloadLess && !tokenBranchesExact) return std::nullopt;
        return common;
    }
    if (dynamic_cast<BinaryExpr*>(expr)) {
        // Operator result: the proven candidate set collapses
        // to the single resolved token when it names one
        // owner; a wider set is guarded by the candidate
        // token path, and a proven static result has none.
        if (const auto candidates = borrowCandidateSet(expr)) {
            if (candidates->size() == 1) {
                return candidates->front();
            }
            return std::nullopt;
        }
        return std::nullopt;
    }
    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        if (semantic != nullptr) {
            const auto constructorIt = semantic->result().choiceConstructors.find(call);
            if (constructorIt != semantic->result().choiceConstructors.end() &&
                (isBorrowedStrMaybeType(constructorIt->second.resultType) ||
                 isBorrowedSpanMaybeType(constructorIt->second.resultType) ||
                 isBorrowedArenaResultType(constructorIt->second.resultType)) &&
                (constructorIt->second.variantName == "Some" ||
                 constructorIt->second.variantName == "Ok") &&
                call->args.size() == 1) {
                return resolveBorrowPath(call->args.front().get());
            }
        }
        const FunctionSignature* signature = resolveCallSignature(call->callee.get());
        const auto methodSignature = resolveMethodSignature(call->callee.get());
        // A representative token exists only when the exact
        // may-set names one input; a multi-source result has
        // no single root and its candidate set (above) is
        // the guard. A conservative summary likewise has no
        // representative: naming its first candidate would
        // let a binding guard only that owner.
        if (const auto sourceInputs =
                callSourceInputExprs(call, signature, methodSignature)) {
            if (sourceInputs->size() == 1) {
                auto token =
                    resolveBorrowPath(sourceInputs->front().expr);
                if (token.has_value() &&
                    sourceInputs->front().paths.has_value()) {
                    if (sourceInputs->front().paths->size() != 1) {
                        return std::nullopt;
                    }
                    const auto& path =
                        *sourceInputs->front().paths->begin();
                    token->accessPath.insert(
                        token->accessPath.end(), path.begin(),
                        path.end());
                }
                return token;
            }
            if (sourceInputs->empty()) {
                // A proven static return with one exclusive
                // claim (`claim() -> ref Pool`) has exactly
                // that claim as its representative token.
                if (const auto candidates =
                        borrowCandidateSet(call);
                    candidates.has_value() &&
                    candidates->size() == 1 &&
                    candidates->front()
                            .rootBindingIdentity.rfind(
                                "static:", 0) == 0) {
                    return candidates->front();
                }
            }
            return std::nullopt;
        }
        return std::nullopt;
    }

    return std::nullopt;
}

std::optional<std::string> OwnershipChecker::resolveBorrowRootName(Expr* expr) const {
    const auto path = resolveBorrowPath(expr);
    if (!path.has_value()) {
        return std::nullopt;
    }
    return path->rootName;
}

std::optional<OwnershipChecker::ReborrowSource> OwnershipChecker::resolveSpanReborrowSource(
    Expr* expr) const {
    if (!expr) {
        return std::nullopt;
    }
    if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
        return resolveSpanReborrowSource(borrow->target.get());
    }
    if (auto* member = dynamic_cast<MemberExpr*>(expr)) {
        return resolveSpanReborrowSource(member->object.get());
    }
    if (auto* index = dynamic_cast<IndexExpr*>(expr)) {
        return resolveSpanReborrowSource(index->object.get());
    }
    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        const auto methodSignature = resolveMethodSignature(call->callee.get());
        if (methodSignature.has_value() && methodSignature->isBuiltin &&
            (methodSignature->name == "span" ||
             methodSignature->name == "try_span")) {
            if (auto* member = dynamic_cast<MemberExpr*>(call->callee.get())) {
                return resolveSpanReborrowSource(member->object.get());
            }
        }
        if (callReturnsProvenWritableSpan(call)) {
            // The call's body proof makes the returned
            // plain Span the unique mutable view; there
            // is no lexical ancestor token to suspend,
            // the call argument borrow ended with the
            // call.
            ReborrowSource source;
            source.viewKind = "ref mut";
            source.hasLexicalChain = true;
            return source;
        }
        return std::nullopt;
    }
    if (auto* ident = dynamic_cast<IdentExpr*>(expr)) {
        const auto it = varStates.find(ident->name);
        if (it == varStates.end()) {
            return std::nullopt;
        }
        if (it->second.lexicalBorrow.has_value()) {
            const BorrowToken& lexical = *it->second.lexicalBorrow;
            ReborrowSource source;
            source.viewKind =
                it->second.provenWritableSpan
                    ? "ref mut"
                    : lexical.viewKind;
            source.ancestorIds.push_back(lexical.borrowId);
            source.ancestorIds.insert(
                source.ancestorIds.end(),
                lexical.reborrowAncestorIds.begin(), lexical.reborrowAncestorIds.end());
            source.hasLexicalChain = true;
            return source;
        }
        // Parameter carriers have no lexical token on the root; the kind
        // comes from the declared type and there is no ancestor to exempt.
        ReborrowSource source;
        source.viewKind = it->second.type->isView() ? it->second.type->viewKind : "ref";
        return source;
    }
    return std::nullopt;
}

std::optional<BorrowToken> OwnershipChecker::resolveBorrowToken(
    Expr* expr, const ResolvedType& viewType, bool spanReceiver,
    bool preserveSpanBorrowKind) const {
    if (!typeCarriesBorrow(viewType)) {
        return std::nullopt;
    }

    auto token = resolveBorrowPath(expr);
    if (!token.has_value()) {
        return std::nullopt;
    }

    // The source carrier's own kind/identity, before the new token
    // below resets them: a binding copy of a proven mutable Span
    // reborrows nested under the source token it replaces.
    const std::string sourceViewKind = token->viewKind;
    const size_t sourceBorrowId = token->borrowId;
    const std::vector<size_t> sourceAncestorIds = token->reborrowAncestorIds;
    const std::string sourceCarrierKey = token->carrierBindingKey;

    token->viewKind = viewType.isView() ? viewType.viewKind
        : (isBorrowedArenaResultType(viewType) ||
           isBorrowedStrMaybeType(viewType))
            // The carrier kind is its payload kind:
            // Result[ref mut T, ArenaError] (try_get_mut) and
            // Maybe[ref mut V] (Map.get_mut, 2026-12-26) hold
            // the exclusive borrow of the owner, Maybe[ref V]
            // (Map.get) and Maybe[Span[T]] the shared one.
            ? (viewType.params.front().viewKind == "ref mut"
                   ? "ref mut"
                   : "ref")
            : "ref";
    // A static Pool claim stays exclusive even when the
    // receiving view is the downgraded shared `ref`.
    if (token->rootBindingIdentity.rfind("static:", 0) == 0 &&
        sourceViewKind == "ref mut") {
        token->viewKind = "ref mut";
    }
    if (auto* borrowExpr = dynamic_cast<BorrowExpr*>(expr)) {
        token->viewKind = borrowExpr->isMutable ? "ref mut" : "ref";
    }
    // A resolved token is a new borrow, never the carrier's own token;
    // lexical bindings assign a fresh borrowId before acquiring.
    token->borrowId = 0;
    token->reborrowAncestorIds.clear();

    if (isBorrowedSpanMaybeType(viewType)) {
        // try_span reborrows like span: the Maybe carrier inherits
        // the receiver carrier's kind, so a writable Span can only
        // come out of an exclusive receiver borrow.
        if (auto* call = dynamic_cast<CallExpr*>(expr)) {
            const auto methodSignature = resolveMethodSignature(call->callee.get());
            if (methodSignature.has_value() && methodSignature->isBuiltin &&
                methodSignature->name == "try_span") {
                if (const auto source = resolveSpanReborrowSource(expr)) {
                    token->viewKind = source->viewKind == "ref mut" ? "ref mut" : "ref";
                    token->reborrowAncestorIds = source->ancestorIds;
                }
            } else if (callReturnsProvenWritableSpan(call)) {
                // A forwarding call whose every return
                // path derives the Span from a unique
                // mutable source carries that proof
                // across the call boundary.
                token->viewKind = "ref mut";
            }
        }
    } else if ((viewType.name == "Span" && !viewType.isView()) ||
        isBorrowedStrMaybeType(viewType)) {
        // A direct builtin `span()` call reborrows: the Span inherits
        // the receiver carrier's kind, so a Span from `ref mut` is the
        // unique mutable view and a Span from a shared `ref` stays shared.
        // A binding copy of an existing Span moves the source binding,
        // so it keeps the source kind the same way, nested under the
        // source token. A plain `Span[T]` parameter has no proven kind
        // (its token kind is empty/shared), so copying it into a `var`
        // stays read-only instead of laundering a shared borrow.
        if (auto* call = dynamic_cast<CallExpr*>(expr)) {
            const auto methodSignature = resolveMethodSignature(call->callee.get());
            if (methodSignature.has_value() && methodSignature->isBuiltin &&
                (methodSignature->name == "span" ||
                 methodSignature->name == "try_span")) {
                if (const auto source = resolveSpanReborrowSource(expr)) {
                    token->viewKind = source->viewKind == "ref mut" ? "ref mut" : "ref";
                    token->reborrowAncestorIds = source->ancestorIds;
                }
            }
            // A Span returned from a call preserves the
            // kind only with a body proof that every
            // return path derives it from a unique
            // mutable source; the plain Span return type
            // alone carries no mutable proof, exactly
            // like a plain Span parameter, and the
            // argument binding was not moved by the call.
            if (token->viewKind != "ref mut" &&
                callReturnsProvenWritableSpan(call)) {
                token->viewKind = "ref mut";
            }
        } else if (preserveSpanBorrowKind && viewType.name == "Span" &&
                   sourceViewKind == "ref mut") {
            token->viewKind = "ref mut";
            if (sourceBorrowId != 0) {
                token->reborrowAncestorIds.push_back(sourceBorrowId);
            }
            token->reborrowAncestorIds.insert(
                token->reborrowAncestorIds.end(),
                sourceAncestorIds.begin(), sourceAncestorIds.end());
        }
    } else if (viewType.name == "Span" && viewType.isView()) {
        // `ref mut Span` may only be created from a Span that is itself
        // the unique mutable view; upgrading a shared Span stays a plain
        // conflicting borrow and is rejected as before.
        if (const auto source = resolveSpanReborrowSource(expr);
            source.has_value() && source->hasLexicalChain &&
            !(token->viewKind == "ref mut" && source->viewKind != "ref mut")) {
            token->reborrowAncestorIds = source->ancestorIds;
        }
    } else if (spanReceiver) {
        if (const auto source = resolveSpanReborrowSource(expr)) {
            token->reborrowAncestorIds = source->ancestorIds;
        }
    } else if (sourceBorrowId != 0 &&
               !(token->viewKind == "ref mut" && sourceViewKind != "ref mut")) {
        // Reborrowing a local carrier (`write(ref mut m)`,
        // `read(ref m)`, `ref mut node.value` from an arena
        // `get_mut` carrier, the `Result[ref T]` of `try_get`
        // through a static `take()` handle) is nested under the
        // carrier's own borrow, the same pattern as a Span from
        // `ref mut`: the
        // carrier and its ancestors are suspended, not conflicting,
        // while every other active borrow (a sibling reborrow, a
        // direct borrow of the owner) still conflicts. A direct
        // owner borrow has no source borrow id and gets no
        // exemption, and a shared carrier can never be upgraded
        // to `ref mut` through this path. Parameter carriers have
        // no lexical token, so they never needed the exemption.
        token->reborrowAncestorIds.push_back(sourceBorrowId);
        token->reborrowAncestorIds.insert(
            token->reborrowAncestorIds.end(),
            sourceAncestorIds.begin(), sourceAncestorIds.end());
    }

    if (sourceBorrowId != 0 &&
        std::find(token->reborrowAncestorIds.begin(),
                  token->reborrowAncestorIds.end(),
                  sourceBorrowId) !=
            token->reborrowAncestorIds.end() &&
        !sourceCarrierKey.empty()) {
        // A reborrow of a carrier (`fs.push(...)` through
        // a `ref mut` alias to an fn-carrying field, a
        // Span derived from it) suspends the carrier's
        // whole borrow family: the capture guards tagged
        // with the carrier's key name the owner the
        // stored closures may borrow, and they protect
        // the carrier against other mutation, not
        // against the carrier's own reborrow. Every
        // other active borrow still conflicts, and a
        // shared carrier upgraded to `ref mut` earned
        // no ancestor above, so it earns none here.
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            for (const BorrowToken& active :
                 ownerState.activeBorrows) {
                if (active.carrierBindingKey ==
                        sourceCarrierKey &&
                    active.borrowId != 0 &&
                    std::find(token->reborrowAncestorIds.begin(),
                              token->reborrowAncestorIds.end(),
                              active.borrowId) ==
                        token->reborrowAncestorIds.end()) {
                    token->reborrowAncestorIds.push_back(
                        active.borrowId);
                }
            }
        }
    }
    return token;
}

bool OwnershipChecker::acquireBorrowToken(const BorrowToken& token, const AstNode* node) {
    if (token.rootBindingIdentity.empty()) {
        reportError(
            node,
            "Cannot safely track the owner of this borrowed view. Hint: bind the owner to a local variable before creating the view.");
        return false;
    }
    const auto it = varStates.find(borrowTokenRootEntryKey(token));
    if (it == varStates.end() || !isBorrowRootType(it->second.type) ||
        it->second.bindingIdentity != token.rootBindingIdentity) {
        return false;
    }

    auto& state = it->second;
    if (!isDefinitelyInitialized(state.storageState)) {
        return false;
    }

    for (const auto& active : state.activeBorrows) {
        // A reborrow is nested under its exact ancestor borrows (Span from
        // `ref mut`, `ref mut Span` from that Span); those ancestors are
        // suspended, not conflicting. Every other active borrow conflicts
        // exactly as before.
        if (active.borrowId != 0 &&
            std::find(token.reborrowAncestorIds.begin(), token.reborrowAncestorIds.end(),
                      active.borrowId) != token.reborrowAncestorIds.end()) {
            continue;
        }
        // A mutation inside a branch a literal condition
        // proves dead never runs, so it cannot invalidate
        // a reserved destination address held across the
        // value: only that reservation conflict is
        // suppressed, every other conflict still reports.
        if (deadBranchDepth > 0 && active.reservedPlace &&
            !token.reservedPlace) {
            continue;
        }
        // Container growth (`push`/`try_push`/`alloc`/
        // `try_alloc`) copies the stored element's
        // header and drops no stored element, so
        // it cannot stale the heap-stable element a
        // stored-element guard freezes; only that guard
        // is exempt, a real view/Span borrow of the
        // container still conflicts with the growth.
        if (growthStoreDepth > 0 &&
            active.storedElementGuard &&
            token.viewKind == "ref mut") {
            continue;
        }
        // The deferred receiver borrow of a bound-result
        // store (`Map.insert`/`replace`) is exempt from
        // the stored-element guard that store itself
        // retargeted to the container; every other
        // guard on the container still conflicts, so
        // replacing an element an earlier sibling store
        // froze stays rejected unless its old element
        // lands in this store's bound result under the
        // same guard.
        if (active.storedElementGuard &&
            token.viewKind == "ref mut" &&
            boundStoreGuardExemptIds.count(active.borrowId)) {
            continue;
        }
        // The `ref mut` container argument of a proven
        // helper store is exempt from exactly the guard
        // that store retargeted to the container (see
        // siblingStoreGuardExemptions).
        if (token.viewKind == "ref mut" &&
            siblingStoreGuardExemptions.count(
                {node, active.borrowId})) {
            continue;
        }
        if (borrowTokensConflict(active, token)) {
            // A plain-`fn` provenance alias recorded for
            // this call defers exactly this restated
            // conflict to the pair check after the call.
            if (provParamDeferConflict(token, active)) {
                continue;
            }
            reportError(node, borrowConflictMessage(token, active));
            return false;
        }
    }

    auto activeToken = token;
    if (!activeToken.originSpan.isValid() && node) {
        activeToken.originSpan = node->span;
    }
    state.activeBorrows.push_back(std::move(activeToken));
    return true;
}

void OwnershipChecker::releaseBorrowToken(const BorrowToken& token) {
    const auto it = varStates.find(borrowTokenRootEntryKey(token));
    if (token.rootBindingIdentity.empty() || it == varStates.end() || !isBorrowRootType(it->second.type) ||
        it->second.bindingIdentity != token.rootBindingIdentity) {
        return;
    }

    auto& borrows = it->second.activeBorrows;
    // A lexical token releases exactly itself, by id: token
    // equality ignores borrowId/carrierBindingKey (branch joins
    // recognize the same borrow across paths), so an equality
    // match can remove a different token at the same place --
    // the capture-guard clone a stored closure adopted, which
    // sits after the pick token in the list and was removed
    // by the pick binding's scope exit, leaving the stored
    // closure unguarded while its owner changed. A transient
    // token (id 0) has no identity of its own and still
    // releases by equality, newest first.
    if (token.borrowId != 0) {
        borrows.eraseLastIf([&](const BorrowToken& active) {
            return active.borrowId == token.borrowId;
        });
    } else {
        borrows.eraseLastEqual(token);
    }
}

void OwnershipChecker::releaseLexicalBorrow(TrackedVar& state) {
    if (state.lexicalBorrow.has_value()) {
        releaseBorrowToken(*state.lexicalBorrow);
        state.lexicalBorrow.reset();
    }
}

void OwnershipChecker::checkWriteThroughCarrier(const AstNode* node, const TrackedVar& state) {
    if (!state.lexicalBorrow.has_value()) {
        // A parameter carrier has no lexical token on a root; borrows
        // of the parameter itself are tracked on its own state and
        // already reported by the assignment check.
        return;
    }
    const BorrowToken& own = *state.lexicalBorrow;
    const auto rootIt = varStates.find(borrowTokenRootEntryKey(own));
    if (rootIt == varStates.end() ||
        rootIt->second.bindingIdentity != own.rootBindingIdentity) {
        return;
    }
    BorrowToken mutationTarget = own;
    mutationTarget.viewKind = "ref mut";
    for (const auto& active : rootIt->second.activeBorrows) {
        const bool authorized =
            (own.borrowId != 0 &&
             (active.borrowId == own.borrowId ||
              std::find(own.reborrowAncestorIds.begin(),
                        own.reborrowAncestorIds.end(),
                        active.borrowId) != own.reborrowAncestorIds.end())) ||
            (own.borrowId == 0 && active == own) ||
            // The capture guard tagged with this very
            // carrier (`slot = f` through a Map/Arena
            // `get_mut` payload holding a closure, an
            // index assign through an fn-field alias)
            // protects the carrier against other
            // mutation of the owner; writing through the
            // carrier is the use it guards, exactly as
            // the direct field/Span assign form does.
            (!state.backendBindingKey.empty() &&
             active.carrierBindingKey ==
                 state.backendBindingKey);
        if (authorized) {
            continue;
        }
        // The assign store itself is exempt from
        // exactly the guard it retargeted to the
        // ultimate container (`g = m` through a
        // `try_get_mut`/`get_mut` slot whose old
        // element is known harmless), and from a
        // stored-element guard a disjoint earlier
        // store froze there; a later change of the
        // container still conflicts.
        if (siblingStoreGuardExemptions.count(
                {node, active.borrowId})) {
            continue;
        }
        if (active.storedElementGuard) {
            const auto* assign =
                dynamic_cast<const AssignStmt*>(node);
            const auto harmless =
                assign
                    ? harmlessAssignPreexistingGuards.find(
                          assign)
                    : harmlessAssignPreexistingGuards.end();
            if (harmless !=
                    harmlessAssignPreexistingGuards.end() &&
                !harmless->second.count(active.borrowId)) {
                continue;
            }
        }
        if (borrowTokensConflict(active, mutationTarget)) {
            reportError(
                node,
                pathConflictMessage(formatBorrowTarget(mutationTarget), active));
            break;
        }
    }
}

// Borrow-capture closure carriers: a closure that captures by
// borrow holds one shared borrow token per capture on the
// captured owner. Tagging those tokens with the closure
// binding's key makes the binding a borrow carrier like a
// `ref`/`Span` binding, so the dataflow last-use release ends
// the capture borrow at the closure's last use instead of the
// lexical scope end. The walker guards the release with the
// escaping-use set, so a closure that is stored, returned, or
// captured keeps its capture borrow lexical.
void OwnershipChecker::tagPendingClosureCaptures(
    const std::string& carrierKey, size_t frameDepth) {
    if (carrierKey.empty()) {
        return;
    }
    std::unordered_set<size_t> borrowIds;
    for (size_t frame = frameDepth;
         frame < pendingClosureCaptureFrames.size(); ++frame) {
        for (const size_t borrowId : pendingClosureCaptureFrames[frame].borrowIds) {
            borrowIds.insert(borrowId);
        }
    }
    if (borrowIds.empty()) {
        return;
    }
    for (auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        ownerState.activeBorrows.updateIf(
            [&](const BorrowToken& active) {
                return borrowIds.count(active.borrowId) != 0;
            },
            [&](BorrowToken& active) {
                active.carrierBindingKey = carrierKey;
            });
    }
    for (auto& [orphan, ownerDepth] : orphanedCaptureTokens) {
        (void)ownerDepth;
        if (borrowIds.count(orphan.borrowId)) {
            orphan.carrierBindingKey = carrierKey;
        }
    }
}

void OwnershipChecker::markAggregateTransfers(
    const std::vector<Expr*>& elements) {
    // A parameter element's ident carries no backend key
    // in the main pass; its tracked state does.
    const auto elementKeyOf =
        [&](const IdentExpr* ident) -> std::string {
        if (!ident->backendBindingKey.empty()) {
            return ident->backendBindingKey;
        }
        const auto stateIt = varStates.find(ident->name);
        return stateIt == varStates.end()
            ? std::string{}
            : stateIt->second.backendBindingKey.str();
    };
    std::unordered_set<std::string> elementKeys;
    for (Expr* element : elements) {
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(element)) {
            const std::string key = elementKeyOf(ident);
            if (!key.empty()) {
                elementKeys.insert(key);
            }
        }
    }
    if (elements.size() < 2 || elementKeys.empty()) {
        return;
    }
    for (Expr* element : elements) {
        const auto* ident =
            dynamic_cast<const IdentExpr*>(element);
        if (!ident) {
            continue;
        }
        const std::string makerKey = elementKeyOf(ident);
        const auto stateIt = varStates.find(ident->name);
        if (stateIt == varStates.end() ||
            stateIt->second.activeBorrows.empty()) {
            continue;
        }
        // Every live borrow of the maker must be a derived
        // closure guard whose carrier is another element
        // of this same aggregate; any other borrow (a
        // view, a closure staying outside) still conflicts
        // with the move exactly as before.
        bool transferable = true;
        bool derivedTogether = false;
        for (const BorrowToken& token :
             stateIt->second.activeBorrows) {
            // The maker's own provenance seed token is
            // carried by the maker itself and travels with
            // it; every other live borrow must be a derived
            // guard whose carrier is another element.
            if (!makerKey.empty() &&
                token.carrierBindingKey == makerKey &&
                token.rootBindingIdentity ==
                    stateIt->second.bindingIdentity) {
                continue;
            }
            if (!elementKeys.count(token.carrierBindingKey) ||
                (!makerKey.empty() &&
                 token.carrierBindingKey == makerKey)) {
                transferable = false;
                break;
            }
            derivedTogether = true;
        }
        transferable = transferable && derivedTogether;
        if (!transferable) {
            continue;
        }
        aggregateTransferIdents.insert(element);
        for (const BorrowToken& token :
             stateIt->second.activeBorrows) {
            pendingAggregateTransferTokens.push_back(token);
        }
    }
}

void OwnershipChecker::markSelfGuardedTransfer(
    Expr* value, const std::string& adoptedCarrierKey) {
    const auto* ident = dynamic_cast<const IdentExpr*>(value);
    if (!ident || ident->backendBindingKey.empty()) {
        return;
    }
    const auto stateIt = varStates.find(ident->name);
    if (stateIt == varStates.end() ||
        stateIt->second.activeBorrows.empty()) {
        return;
    }
    // Moving a self-guarded maker/result aggregate whole
    // (`val q = p`, `return p`) transfers the pair
    // together; the guard root already names the
    // aggregate, so only the move conflict is exempted.
    for (const BorrowToken& token :
         stateIt->second.activeBorrows) {
        if (token.carrierBindingKey ==
            ident->backendBindingKey) {
            continue;
        }
        // A binding statement adopts the source's guards
        // onto the new binding before checking the move
        // (consuming the source clears them), so a clone
        // tagged with exactly that new binding's key is
        // the pre-adopted guard travelling with the
        // aggregate, not an outside borrow blocking it.
        // Any other carrier (a scan view, a live alias)
        // still blocks the move.
        if (adoptedCarrierKey.empty() ||
            token.carrierBindingKey != adoptedCarrierKey) {
            return;
        }
    }
    aggregateTransferIdents.insert(value);
}

bool OwnershipChecker::consumeAggregateTransfer(
    const Expr* ident) {
    return aggregateTransferIdents.erase(ident) != 0;
}

void OwnershipChecker::markPlainMakerTransfer(
    Expr* value, const std::string& targetName,
    size_t targetDepth, bool targetIsParameter) {
    pendingPlainMakerTransfers.clear();
    if (!value || targetIsParameter) {
        return;
    }
    // Collect the element idents a plain move or an
    // aggregate literal wrap moves into the target
    // binding: the value itself, tuple/Array/Vec
    // elements, shape fields, and the payload of a
    // `Some`/`Ok`/`Err`/choice-variant/`Anchor.new`
    // constructor, recursively. A set/map literal is a
    // proven wrap only when no entry can drop: a single
    // entry, or every key/element a distinct literal
    // (canonical decimal int, string, char, or bool),
    // so no duplicate replaces or drops an entry that
    // may own a sibling closure's environment. A user
    // call, a branch merge, a set/map literal with
    // possibly-duplicate keys, or any other shape is
    // not a proven wrap and keeps the ordinary move
    // conflict.
    std::vector<IdentExpr*> elements;
    bool provenWrap = true;
    const std::function<void(Expr*)> collect =
        [&](Expr* node) {
            if (!node || !provenWrap) {
                return;
            }
            if (auto* ident =
                    dynamic_cast<IdentExpr*>(node)) {
                elements.push_back(ident);
                return;
            }
            if (auto* tuple =
                    dynamic_cast<TupleExpr*>(node)) {
                for (auto& element : tuple->elements) {
                    collect(element.get());
                }
                return;
            }
            if (auto* array =
                    dynamic_cast<ArrayExpr*>(node)) {
                if (array->isSet || array->isMap) {
                    // The literal key/element identity, or
                    // empty when the node is not a literal
                    // whose equality is textual: canonical
                    // decimal ints (optionally negated),
                    // strings, chars, and bools. Other
                    // spellings (hex, underscores, suffixes,
                    // floats) stay unproven rather than
                    // guessed equal or distinct.
                    const auto literalKey =
                        [](const Expr* key) -> std::string {
                        if (const auto* boolean =
                                dynamic_cast<const BoolExpr*>(
                                    key)) {
                            return boolean->value ? "b:1"
                                                  : "b:0";
                        }
                        if (const auto* text =
                                dynamic_cast<const StringExpr*>(
                                    key)) {
                            return "s:" + text->value;
                        }
                        if (const auto* ch =
                                dynamic_cast<const CharExpr*>(
                                    key)) {
                            return "c:" +
                                std::to_string(ch->value);
                        }
                        const IntExpr* integer =
                            dynamic_cast<const IntExpr*>(key);
                        std::string sign;
                        if (const auto* unary =
                                dynamic_cast<const UnaryExpr*>(
                                    key);
                            unary && unary->op == "-") {
                            integer = dynamic_cast<
                                const IntExpr*>(
                                unary->operand.get());
                            sign = "-";
                        }
                        if (!integer || integer->value.empty() ||
                            !std::all_of(
                                integer->value.begin(),
                                integer->value.end(),
                                [](char c) {
                                    return c >= '0' &&
                                           c <= '9';
                                }) ||
                            (integer->value.size() > 1 &&
                             integer->value.front() == '0')) {
                            return {};
                        }
                        return "i:" + sign + integer->value;
                    };
                    const size_t stride =
                        array->isMap ? 2 : 1;
                    if (array->elements.size() % stride != 0) {
                        provenWrap = false;
                        return;
                    }
                    if (array->elements.size() > stride) {
                        std::set<std::string> seen;
                        for (size_t i = 0;
                             i < array->elements.size();
                             i += stride) {
                            const std::string key =
                                literalKey(
                                    array->elements[i].get());
                            if (key.empty() ||
                                !seen.insert(key).second) {
                                provenWrap = false;
                                return;
                            }
                        }
                    }
                }
                for (auto& element : array->elements) {
                    collect(element.get());
                }
                return;
            }
            if (auto* shapeInit =
                    dynamic_cast<ShapeInitExpr*>(node)) {
                for (auto& field : shapeInit->fields) {
                    collect(field.value.get());
                }
                return;
            }
            if (auto* call =
                    dynamic_cast<CallExpr*>(node)) {
                const ResolvedType callType =
                    typeOfExpr(node);
                bool constructor = false;
                if (const auto* callee =
                        dynamic_cast<const IdentExpr*>(
                            call->callee.get())) {
                    constructor =
                        (callType.name == "Maybe" &&
                         callee->name == "Some") ||
                        (callType.name == "Result" &&
                         (callee->name == "Ok" ||
                          callee->name == "Err"));
                } else if (const auto* member =
                               dynamic_cast<
                                   const MemberExpr*>(
                                   call->callee.get())) {
                    if (callType.name == "Anchor" &&
                        member->member == "new") {
                        constructor = true;
                    } else if (semantic) {
                        ResolvedType base = callType;
                        base.viewKind.clear();
                        base.viewScope.clear();
                        if (const ChoiceInfo* choice =
                                semantic
                                    ->lookupChoiceForType(
                                        base)) {
                            constructor =
                                choice->variants.count(
                                    member->member) != 0;
                        }
                    }
                }
                if (!constructor) {
                    provenWrap = false;
                    return;
                }
                for (auto& arg : call->args) {
                    collect(arg.get());
                }
                return;
            }
            // A non-capturing closure literal beside the
            // guarded element (`map { 1: m, 2: || true }`)
            // owns no environment the guard tracks; a
            // capturing one may hold the sibling itself.
            if (const auto* closure =
                    dynamic_cast<ClosureExpr*>(node)) {
                if (!closure->captures.empty()) {
                    provenWrap = false;
                }
                return;
            }
            // A scalar literal or other unguarded leaf
            // beside the guarded element (`(m, 1)`) moves
            // nothing the guard tracks.
            if (typeContainsFnDeep(typeOfExpr(node)) ||
                isBorrowCarrierType(typeOfExpr(node))) {
                provenWrap = false;
            }
        };
    collect(value);
    if (!provenWrap || elements.empty()) {
        return;
    }
    const bool plainMove =
        dynamic_cast<IdentExpr*>(value) != nullptr;
    if (plainMove &&
        typeOfExpr(value).name != "Fn") {
        // A plain move of a non-closure guarded element
        // (`val text2 = text` while `f` views it) keeps
        // the ordinary conflict; only the wrap forms
        // above retarget those guards.
        return;
    }
    std::unordered_set<std::string> elementKeys;
    for (const IdentExpr* element : elements) {
        const auto stateIt = varStates.find(element->name);
        const std::string key =
            !element->backendBindingKey.empty()
                ? element->backendBindingKey
                : (stateIt == varStates.end()
                       ? std::string{}
                       : stateIt->second.backendBindingKey
                             .str());
        if (!key.empty()) {
            elementKeys.insert(key);
        }
    }
    static const std::unordered_set<std::string>
        heapStable = {"Fn",    "Anchor", "String", "Vec",
                      "Queue", "Map",    "Set",    "Arena"};
    // Every live borrow of a guarded element must be a
    // derived guard (carrier is another binding, root
    // is the element) or the element's own provenance
    // seed. A capture whose source is a view binding of
    // the element itself (`val s = text.as_str()`, `f`
    // captures `s`, wrap `text`) qualifies: the view
    // bits point into the heap-stable buffer the wrap
    // moves without changing its address, and the
    // retargeted guard freezes the target binding. Any
    // other borrow (a `ref mut` view, an envguard stamp
    // naming an aggregate that owns the environment, a
    // carrier that is itself an element of this same
    // aggregate -- that pair travels through
    // markAggregateTransfers instead) keeps the
    // ordinary move conflict.
    const auto captureSourceOk =
        [&](const BorrowToken& token,
            const TrackedVar& element) {
            if (token.captureSourceBindingIdentity.empty() ||
                token.captureSourceBindingIdentity ==
                    element.bindingIdentity) {
                return true;
            }
            for (const auto& [name, state] : varStates) {
                (void)name;
                if (state.bindingIdentity !=
                    token.captureSourceBindingIdentity) {
                    continue;
                }
                // The source's lexical borrow may already
                // be released at its last use (`val s =
                // text.as_str()` captured by the sibling,
                // then the element moves): the token
                // root is the heap-stable element itself
                // and the guard retargets to the adopter,
                // so dropping the source view/copy handle
                // cannot free storage the element still
                // holds in the adopter.
                return (state.lexicalBorrow.has_value() &&
                        state.lexicalBorrow
                                ->rootBindingIdentity ==
                            element.bindingIdentity) ||
                    state.type->isView() ||
                    isBorrowCarrierType(state.type) ||
                    typeContainsFnDeep(state.type);
            }
            // Source binding already gone (scope exited
            // after its last use): same argument.
            return true;
        };
    std::vector<BorrowToken> derived;
    std::vector<IdentExpr*> guarded;
    for (IdentExpr* element : elements) {
        const auto elementIt =
            varStates.find(element->name);
        if (elementIt == varStates.end() ||
            elementIt->second.activeBorrows.empty()) {
            continue;
        }
        const TrackedVar& state = elementIt->second;
        if (state.type->isView() ||
            state.type->isGeneric ||
            !heapStable.count(state.type->name)) {
            return;
        }
        const std::string elementKey =
            element->backendBindingKey.empty()
                ? state.backendBindingKey.str()
                : element->backendBindingKey;
        bool elementGuarded = false;
        for (const BorrowToken& token :
             state.activeBorrows) {
            if (token.carrierBindingKey == elementKey &&
                token.rootBindingIdentity ==
                    state.bindingIdentity) {
                continue;
            }
            if (token.viewKind != "ref" ||
                token.rootBindingIdentity !=
                    state.bindingIdentity ||
                token.carrierBindingKey.empty() ||
                token.carrierBindingKey == elementKey ||
                elementKeys.count(
                    token.carrierBindingKey) ||
                token.reservedPlace ||
                token.heldClaimGuard ||
                !captureSourceOk(token, state)) {
                return;
            }
            derived.push_back(token);
            elementGuarded = true;
        }
        if (elementGuarded) {
            guarded.push_back(element);
        }
    }
    if (derived.empty()) {
        return;
    }
    // The capture source view itself (`s` in
    // `val s = text.as_str()`) may still be used after
    // the element moves: it needs the same retargeted
    // guard, or dropping the adopter while `s` is live
    // would free the buffer `s` points into.
    {
        std::vector<BorrowToken> sourceGuards;
        for (const BorrowToken& token : derived) {
            if (token.captureSourceBindingIdentity
                    .empty()) {
                continue;
            }
            for (const auto& [name, state] : varStates) {
                (void)name;
                if (state.bindingIdentity !=
                        token
                            .captureSourceBindingIdentity ||
                    state.backendBindingKey.empty() ||
                    state.backendBindingKey ==
                        token.carrierBindingKey) {
                    continue;
                }
                bool present = false;
                for (const BorrowToken& existing :
                     derived) {
                    present = present ||
                        existing.carrierBindingKey ==
                            state.backendBindingKey;
                }
                for (const BorrowToken& existing :
                     sourceGuards) {
                    present = present ||
                        existing.carrierBindingKey ==
                            state.backendBindingKey;
                }
                if (!present) {
                    BorrowToken clone = token;
                    clone.borrowId = nextBorrowId++;
                    clone.carrierBindingKey =
                        state.backendBindingKey;
                    sourceGuards.push_back(
                        std::move(clone));
                }
            }
        }
        derived.insert(derived.end(),
                       sourceGuards.begin(),
                       sourceGuards.end());
    }
    // A target that shadows the carrier binding
    // (`val f = Some(m)`) would hide the carrier the
    // retargeted guard names; keep the conflict there.
    for (const BorrowToken& token : derived) {
        for (const auto& [name, state] : varStates) {
            if (state.backendBindingKey ==
                    token.carrierBindingKey &&
                name == targetName) {
                return;
            }
        }
    }
    // The receiving binding must outlive every derived
    // result and every successor the result already
    // escaped into (a container holding a guard clone),
    // or sit in a narrower scope only outside a loop:
    // exitScope then rejects a carrier still used after
    // the target drops, which is exactly the dangerous
    // narrower-scope form, while a carrier whose last
    // use is inside the scope stays exact.
    const auto depthOfKey =
        [&](const std::string& key) -> std::optional<size_t> {
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey == key) {
                if (state.isParameter) {
                    return std::nullopt;
                }
                const auto position =
                    findBindingPosition(state.bindingIdentity);
                if (position.has_value()) {
                    return position->first;
                }
                return std::nullopt;
            }
        }
        return std::nullopt;
    };
    for (const BorrowToken& token : derived) {
        const auto carrierDepth =
            depthOfKey(token.carrierBindingKey);
        if (!carrierDepth.has_value() ||
            (targetDepth > *carrierDepth &&
             loopDepth > 0)) {
            return;
        }
        // Guard clones of the derived result (its capture
        // tokens cloned onto a successor container) name
        // the result's capture tokens as ancestors; the
        // successor must not outlive the target either,
        // under the same narrower-scope rule.
        std::unordered_set<size_t> captureIds;
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            for (const BorrowToken& active :
                 ownerState.activeBorrows) {
                if (active.carrierBindingKey ==
                    token.carrierBindingKey) {
                    captureIds.insert(active.borrowId);
                }
            }
        }
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            for (const BorrowToken& active :
                 ownerState.activeBorrows) {
                if (active.carrierBindingKey.empty() ||
                    active.carrierBindingKey ==
                        token.carrierBindingKey) {
                    continue;
                }
                bool cloneOfResult = false;
                for (const size_t ancestor :
                     active.reborrowAncestorIds) {
                    cloneOfResult = cloneOfResult ||
                        captureIds.count(ancestor) != 0;
                }
                if (!cloneOfResult) {
                    continue;
                }
                const auto successorDepth =
                    depthOfKey(active.carrierBindingKey);
                if (successorDepth.has_value() &&
                    targetDepth > *successorDepth &&
                    loopDepth > 0) {
                    return;
                }
            }
        }
    }
    for (IdentExpr* element : guarded) {
        aggregateTransferIdents.insert(element);
    }
    for (const BorrowToken& token : derived) {
        pendingPlainMakerTransfers.push_back(
            {token, targetName});
    }
}

void OwnershipChecker::markStoredSiblingTransfer(
    CallExpr* call, Expr* arg) {
    const auto* ident = dynamic_cast<const IdentExpr*>(arg);
    if (!call || !ident) {
        return;
    }
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    if (!methodSignature.has_value() ||
        !methodSignature->isBuiltin ||
        (methodSignature->name != "push" &&
         methodSignature->name != "try_push" &&
         methodSignature->name != "alloc" &&
         methodSignature->name != "insert" &&
         methodSignature->name != "replace")) {
        return;
    }
    // Stores that keep the element until the container
    // itself is mutated or dropped: growth `push`
    // (Vec/Queue) and `alloc` (Arena/Pool) outright.
    // `try_push` keeps it in the container or hands it
    // back in the result, and `Map.insert` /
    // `Vec.replace` / `Array.replace` keep it in the
    // container and hand the replaced old element out
    // in the result, so those qualify only when that
    // result is directly bound (expectedBoundStoreCall)
    // and the guard can retarget to both places: the
    // carrier may borrow the stored element's
    // environment or the old element's, so consuming
    // either place before its last use conflicts.
    // `try_alloc` can drop the element on failure and
    // `Set.insert` drops the incoming element on a
    // duplicate, so those keep the move conflict, as
    // does the key argument of `Map.insert` (a
    // duplicate key drops the incoming key): only the
    // value argument (index 1) of insert/replace is a
    // stored sibling.
    const bool boundResult =
        methodSignature->name == "try_push" ||
        methodSignature->name == "insert" ||
        methodSignature->name == "replace";
    if (boundResult && expectedBoundStoreCall != call) {
        return;
    }
    if ((methodSignature->name == "insert" ||
         methodSignature->name == "replace") &&
        (call->args.size() != 2 ||
         call->args[1].get() != arg)) {
        return;
    }
    const std::string receiverName =
        methodSignature->receiverType.name;
    const bool storingReceiver =
        ((methodSignature->name == "push" ||
          methodSignature->name == "try_push") &&
         (receiverName == "Vec" ||
          receiverName == "Queue")) ||
        (methodSignature->name == "alloc" &&
         (receiverName == "Arena" ||
          receiverName == "Pool")) ||
        (methodSignature->name == "insert" &&
         receiverName == "Map") ||
        (methodSignature->name == "replace" &&
         (receiverName == "Vec" ||
          receiverName == "Array"));
    if (!storingReceiver) {
        return;
    }
    const auto* member =
        dynamic_cast<const MemberExpr*>(call->callee.get());
    if (!member) {
        return;
    }
    const Expr* root = member->object.get();
    while (root) {
        if (const auto* innerMember =
                dynamic_cast<const MemberExpr*>(root)) {
            root = innerMember->object.get();
        } else if (const auto* innerIndex =
                       dynamic_cast<const IndexExpr*>(
                           root)) {
            root = innerIndex->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(
                           root)) {
            root = borrow->target.get();
        } else {
            break;
        }
    }
    const auto* rootIdent =
        dynamic_cast<const IdentExpr*>(root);
    if (!rootIdent) {
        return;
    }
    retargetSiblingGuards(arg, rootIdent, boundResult,
                          call);
}

bool OwnershipChecker::retargetSiblingGuards(
    Expr* arg, const IdentExpr* rootIdent,
    bool boundResult, const Expr* storeCall,
    const void* exemptNode) {
    const auto* ident = dynamic_cast<const IdentExpr*>(arg);
    if (!ident || !rootIdent ||
        rootIdent->name == ident->name) {
        return false;
    }
    const auto argIt = varStates.find(ident->name);
    if (argIt == varStates.end() ||
        argIt->second.activeBorrows.empty()) {
        return false;
    }
    const TrackedVar& element = argIt->second;
    // The move itself must not stale a captured view:
    // only a heap-stable element (closure environment,
    // Anchor cell, String/Vec/Queue/Map/Set/Arena
    // buffer) keeps every address a carrier may hold
    // when its header copies into the container. An
    // inline shape/tuple/Pool element moves its fields
    // with it, so it keeps the ordinary conflict.
    static const std::unordered_set<std::string>
        heapStable = {"Fn",    "Anchor", "String", "Vec",
                      "Queue", "Map",    "Set",    "Arena"};
    if (element.type->isView() ||
        element.type->isGeneric ||
        !heapStable.count(element.type->name)) {
        return false;
    }
    const std::string elementKey =
        ident->backendBindingKey.empty()
            ? element.backendBindingKey.str()
            : ident->backendBindingKey;
    // Every live borrow of the element must be a shared
    // guard a named carrier holds on the element itself:
    // a `ref mut` view, a reserved place, or an
    // extracted aggregate copy keeps the conflict. A
    // capture whose source is a view binding of the
    // element itself (`val s = text.as_str()`, `f`
    // captures `s`, then `texts.push(text)`) qualifies:
    // the view bits point into the heap-stable buffer
    // the store moves without changing its address, and
    // the retargeted guard freezes the container.
    const auto captureSourceOk =
        [&](const BorrowToken& token) {
            if (token.captureSourceBindingIdentity
                    .empty() ||
                token.captureSourceBindingIdentity ==
                    element.bindingIdentity) {
                return true;
            }
            for (const auto& [name, state] : varStates) {
                (void)name;
                if (state.bindingIdentity !=
                    token.captureSourceBindingIdentity) {
                    continue;
                }
                // The source's lexical borrow may already
                // be released at its last use (`val s =
                // text.as_str()` captured by the sibling,
                // then the element moves): the token
                // root is the heap-stable element itself
                // and the guard retargets to the adopter,
                // so dropping the source view/copy handle
                // cannot free storage the element still
                // holds in the adopter.
                return (state.lexicalBorrow.has_value() &&
                        state.lexicalBorrow
                                ->rootBindingIdentity ==
                            element.bindingIdentity) ||
                    state.type->isView() ||
                    isBorrowCarrierType(state.type) ||
                    typeContainsFnDeep(state.type);
            }
            // Source binding already gone (scope exited
            // after its last use): same argument.
            return true;
        };
    std::vector<BorrowToken> guards;
    for (const BorrowToken& token : element.activeBorrows) {
        if (token.viewKind != "ref" ||
            token.carrierBindingKey.empty() ||
            token.carrierBindingKey == elementKey ||
            token.rootBindingIdentity !=
                element.bindingIdentity ||
            token.reservedPlace || token.heldClaimGuard ||
            !captureSourceOk(token)) {
            return false;
        }
        guards.push_back(token);
    }
    if (guards.empty()) {
        return false;
    }
    // Same capture-source guard as the wrap form: the
    // source view may outlive the store, so it guards
    // the container too.
    {
        std::vector<BorrowToken> sourceGuards;
        for (const BorrowToken& token : guards) {
            if (token.captureSourceBindingIdentity
                    .empty()) {
                continue;
            }
            for (const auto& [name, state] : varStates) {
                (void)name;
                if (state.bindingIdentity !=
                        token
                            .captureSourceBindingIdentity ||
                    state.backendBindingKey.empty() ||
                    state.backendBindingKey ==
                        token.carrierBindingKey) {
                    continue;
                }
                bool present = false;
                for (const BorrowToken& existing :
                     guards) {
                    present = present ||
                        existing.carrierBindingKey ==
                            state.backendBindingKey;
                }
                for (const BorrowToken& existing :
                     sourceGuards) {
                    present = present ||
                        existing.carrierBindingKey ==
                            state.backendBindingKey;
                }
                if (!present) {
                    BorrowToken clone = token;
                    clone.borrowId = nextBorrowId++;
                    clone.carrierBindingKey =
                        state.backendBindingKey;
                    sourceGuards.push_back(
                        std::move(clone));
                }
            }
        }
        guards.insert(guards.end(),
                      sourceGuards.begin(),
                      sourceGuards.end());
    }
    // The container must be a proven local place (an
    // owned binding, or a `ref mut` alias resolving to
    // local roots) or a direct parameter place
    // (`makers.push(m)` with `makers: ref mut Vec[...]`
    // a parameter, or a field of one): the element then
    // lives in the caller's container, which this frame
    // can only reach through the parameter, so the
    // retargeted guard freezes every mutation of it
    // here except growth. That is exact only while the
    // carrier itself provably does not escape this
    // frame -- a returned or stored-out carrier could
    // be called after the caller drops the element --
    // so an escaping or closure-mentioned carrier keeps
    // the conflict for a parameter container. A static
    // or unknown container may drop the element where
    // the carrier cannot be guarded at all.
    auto targets = successorUltimateRoots(rootIdent);
    bool parameterContainer = false;
    if (targets.empty()) {
        const auto rootIt = varStates.find(rootIdent->name);
        // A parameter state carries no backend binding
        // key; the name plus bindingIdentity below are
        // the identity the guard retargets to.
        if (rootIt == varStates.end() ||
            !rootIt->second.isParameter) {
            return false;
        }
        parameterContainer = true;
        targets.push_back(
            {rootIt->second.backendBindingKey.str(),
             rootIdent->name});
        for (const BorrowToken& guard : guards) {
            for (const auto& [name, state] : varStates) {
                if (state.backendBindingKey !=
                    guard.carrierBindingKey) {
                    continue;
                }
                const auto infoIt =
                    carrierNameInfo.find(name);
                if (infoIt != carrierNameInfo.end() &&
                    (infoIt->second.escaping ||
                     infoIt->second.closureMentioned)) {
                    return false;
                }
            }
        }
    }
    // The container must drop no earlier than the
    // carrier's scope, or sit in an inner scope only
    // outside a loop: exitScope then rejects a carrier
    // still used after the inner container drops, which
    // is exactly the dangerous inner-scope form, while
    // a carrier whose last use is inside the scope
    // stays exact. A carrier already stored in this
    // same container fits by construction, and a
    // parameter container drops in the caller's frame
    // under the non-escaping carrier rule above.
    for (const BorrowToken& guard : guards) {
        std::optional<size_t> carrierDepth;
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey ==
                guard.carrierBindingKey) {
                if (const auto position =
                        findBindingPosition(
                            state.bindingIdentity)) {
                    carrierDepth = position->first;
                }
                break;
            }
        }
        for (const auto& [targetKey, targetName] : targets) {
            if (guard.carrierBindingKey == targetKey ||
                parameterContainer) {
                continue;
            }
            const auto targetIt = varStates.find(targetName);
            if (targetIt == varStates.end() ||
                targetIt->second.isParameter) {
                return false;
            }
            const auto targetPosition = findBindingPosition(
                targetIt->second.bindingIdentity);
            if (!targetPosition.has_value() ||
                (carrierDepth.has_value() &&
                 targetPosition->first > *carrierDepth &&
                 loopDepth > 0) ||
                (!carrierDepth.has_value() &&
                 loopDepth > 0)) {
                return false;
            }
        }
    }
    // Retarget every guard root to the container
    // binding(s): from here the container is the owner
    // the carrier freezes. The element binding's own
    // token list clears with its move below.
    for (const auto& [targetKey, targetName] : targets) {
        (void)targetKey;
        const auto targetIt = varStates.find(targetName);
        if (targetIt == varStates.end()) {
            continue;
        }
        for (const BorrowToken& guard : guards) {
            BorrowToken retargeted = guard;
            retargeted.rootName = targetName;
            retargeted.rootBindingIdentity =
                targetIt->second.bindingIdentity;
            retargeted.accessPath.clear();
            retargeted.storedElementGuard = true;
            retargeted.borrowId = nextBorrowId++;
            retargeted.reborrowAncestorIds.push_back(
                guard.borrowId);
            const BorrowToken* presentToken = nullptr;
            for (const BorrowToken& active :
                 targetIt->second.activeBorrows) {
                if (active.storedElementGuard &&
                    active.carrierBindingKey ==
                        retargeted.carrierBindingKey &&
                    active.rootBindingIdentity ==
                        retargeted.rootBindingIdentity) {
                    presentToken = &active;
                }
            }
            if (boundResult) {
                // The deferred receiver borrow of this
                // very store must not conflict with the
                // guard it just retargeted to the
                // container (see boundStoreGuardExemptIds).
                boundStoreGuardExemptIds.insert(
                    presentToken ? presentToken->borrowId
                                 : retargeted.borrowId);
            }
            if (exemptNode) {
                // The assign/helper store itself must
                // not conflict with the guard it just
                // retargeted (see
                // siblingStoreGuardExemptions).
                siblingStoreGuardExemptions.insert(
                    {exemptNode,
                     presentToken
                         ? presentToken->borrowId
                         : retargeted.borrowId});
            }
            if (!presentToken) {
                targetIt->second.activeBorrows.push_back(
                    std::move(retargeted));
            }
        }
    }
    aggregateTransferIdents.insert(arg);
    if (storeCall) {
        for (const auto& [targetKey, targetName] :
             targets) {
            (void)targetKey;
            const auto targetIt =
                varStates.find(targetName);
            if (targetIt != varStates.end()) {
                storedSiblingExemptions.insert(
                    {storeCall, element.bindingIdentity,
                     targetIt->second.bindingIdentity});
            }
        }
    }
    if (boundResult) {
        // The element may instead land in the bound
        // result (`try_push` failure), or the replaced
        // old element lands there (`insert`/`replace`):
        // the same guard retargets there too once that
        // binding exists, so consuming the handed-back
        // element before the carrier's last use
        // conflicts exactly as dropping the container
        // would.
        pendingBoundStoreTransfers.push_back({storeCall, guards});
    }
    return true;
}

std::optional<std::set<std::vector<std::string>>>
OwnershipChecker::knownHarmlessPlacesOf(
    const Expr* value) const {
    if (!value) {
        return std::nullopt;
    }
    std::set<std::vector<std::string>> places;
    // Collect into an explicit set: an array literal
    // judges each element by the places that element
    // itself contributes, and two harmless elements
    // contribute the same `[]` place -- reading the
    // shared set's growth mistook the second element
    // for unknown and poisoned the place, so a
    // sibling assign into a two-element literal
    // rejected where the one-element form was exact.
    const std::function<void(
        const Expr*, std::vector<std::string>,
        std::set<std::vector<std::string>>&)> collect =
        [&](const Expr* node,
            std::vector<std::string> prefix,
            std::set<std::vector<std::string>>& into) {
            if (!node) {
                return;
            }
            if (const auto* closure =
                    dynamic_cast<const ClosureExpr*>(node)) {
                // A non-capturing closure owns no
                // environment a sibling could borrow;
                // dropping it frees nothing tracked.
                if (closure->captures.empty()) {
                    into.insert(std::move(prefix));
                }
                return;
            }
            if (dynamic_cast<const BoolExpr*>(node) ||
                dynamic_cast<const IntExpr*>(node) ||
                dynamic_cast<const FloatExpr*>(node) ||
                dynamic_cast<const CharExpr*>(node) ||
                dynamic_cast<const StringExpr*>(node)) {
                into.insert(std::move(prefix));
                return;
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(node)) {
                // A binding whose recorded places are
                // known carries them into the literal
                // (`vec[slot]` with `slot` a harmless
                // literal, a whole container moved into
                // a fresh binding): the places describe
                // the value being moved, wherever it
                // lands. An unknown binding contributes
                // nothing.
                const auto bindingIt =
                    varStates.find(ident->name);
                if (bindingIt != varStates.end() &&
                    bindingIt->second.knownHarmlessPlaces
                        .has_value()) {
                    for (const auto& place :
                         *bindingIt->second
                              .knownHarmlessPlaces) {
                        std::vector<std::string> landed =
                            prefix;
                        landed.insert(landed.end(),
                                      place.begin(),
                                      place.end());
                        into.insert(std::move(landed));
                    }
                }
                return;
            }
            if (const auto* shape =
                    dynamic_cast<const ShapeInitExpr*>(node)) {
                for (const ShapeInitField& field :
                     shape->fields) {
                    std::vector<std::string> next = prefix;
                    next.push_back(field.name);
                    collect(field.value.get(),
                            std::move(next), into);
                }
                return;
            }
            if (const auto* tuple =
                    dynamic_cast<const TupleExpr*>(node)) {
                for (size_t i = 0;
                     i < tuple->elements.size(); ++i) {
                    std::vector<std::string> next = prefix;
                    next.push_back(std::to_string(i));
                    collect(tuple->elements[i].get(),
                            std::move(next), into);
                }
                return;
            }
            if (const auto* array =
                    dynamic_cast<const ArrayExpr*>(node)) {
                // Every element must be harmless for the
                // element place to be: an assign may
                // replace any index, and a Map/Set
                // literal drops duplicates at
                // construction, so one unknown element
                // poisons the place. Map keys sit at
                // even indices and are not the stored
                // value an assign replaces.
                std::vector<std::string> next = prefix;
                next.push_back("[]");
                bool allHarmless = true;
                size_t judged = 0;
                for (size_t i = 0;
                     i < array->elements.size(); ++i) {
                    if (array->isMap && i % 2 == 0) {
                        continue;
                    }
                    ++judged;
                    std::set<std::vector<std::string>>
                        elementPlaces;
                    collect(array->elements[i].get(), next,
                            elementPlaces);
                    // The element is harmless only when
                    // it is wholly known for its shape:
                    // a nested container holding an
                    // unknown element still contributes
                    // places (its `#len`, a harmless
                    // sibling field), and reading mere
                    // non-emptiness as harmless would
                    // keep the every-element proof over
                    // an unknown element.
                    const std::function<bool(
                        const Expr*,
                        const std::vector<std::string>&)>
                        wholly =
                            [&](const Expr* node,
                                const std::vector<
                                    std::string>& path)
                            -> bool {
                        if (elementPlaces.count(path)) {
                            return true;
                        }
                        if (dynamic_cast<
                                const ArrayExpr*>(node)) {
                            std::vector<std::string>
                                element = path;
                            element.push_back("[]");
                            return elementPlaces.count(
                                       element) != 0;
                        }
                        if (const auto* shape =
                                dynamic_cast<
                                    const ShapeInitExpr*>(
                                    node)) {
                            for (const auto& field :
                                 shape->fields) {
                                std::vector<std::string>
                                    fieldPath = path;
                                fieldPath.push_back(
                                    field.name);
                                if (!wholly(
                                        field.value.get(),
                                        fieldPath)) {
                                    return false;
                                }
                            }
                            return !shape->fields.empty();
                        }
                        if (const auto* tuple =
                                dynamic_cast<
                                    const TupleExpr*>(node)) {
                            for (size_t j = 0;
                                 j <
                                 tuple->elements.size();
                                 ++j) {
                                std::vector<std::string>
                                    element = path;
                                element.push_back(
                                    std::to_string(j));
                                if (!wholly(
                                        tuple->elements[j]
                                            .get(),
                                        element)) {
                                    return false;
                                }
                            }
                            return !tuple->elements.empty();
                        }
                        if (const auto* call =
                                dynamic_cast<
                                    const CallExpr*>(node)) {
                            if (call->args.size() != 1) {
                                return false;
                            }
                            std::vector<std::string>
                                payload = path;
                            payload.push_back("[]");
                            return wholly(
                                call->args.front().get(),
                                payload);
                        }
                        return false;
                    };
                    if (!wholly(array->elements[i].get(),
                                next)) {
                        allHarmless = false;
                    }
                    into.insert(elementPlaces.begin(),
                                elementPlaces.end());
                    if (!array->isMap) {
                        // The literal-index place too:
                        // replacing element 0 ends the
                        // every-element `[]` proof, but
                        // element 1 still holds its known
                        // literal, and a second sibling
                        // assign there is exact. A poisoned
                        // sibling element likewise leaves
                        // this index's proof standing.
                        for (const auto& place :
                             elementPlaces) {
                            std::vector<std::string>
                                indexed = place;
                            indexed[prefix.size()] =
                                "[" + std::to_string(i) +
                                "]";
                            into.insert(std::move(indexed));
                        }
                    }
                }
                if (judged == 0) {
                    // An empty literal (`vec[]`, `map {}`):
                    // every element it holds (none) is
                    // harmless, so the element place is
                    // known until a growth store of an
                    // unknown element ends it (see
                    // recordGrowthStoreHarmless). An
                    // assign into it before any growth
                    // bounds-panics and drops nothing.
                    into.insert(next);
                } else if (!allHarmless) {
                    // Only the every-element place is
                    // poisoned; literal-index places of
                    // harmless elements survive.
                    for (auto it = into.begin();
                         it != into.end();) {
                        if (it->size() >= next.size() &&
                            std::equal(next.begin(),
                                       next.end(),
                                       it->begin())) {
                            it = into.erase(it);
                        } else {
                            ++it;
                        }
                    }
                }
                // The known length of a Vec/Array literal,
                // recorded as a `#len=N` place beside the
                // element places: a later harmless `push`
                // onto a container whose existing elements
                // are only partly known harmless lands at
                // exactly index N, so that index gains the
                // harmless proof even though the
                // every-element `[]` proof does not hold
                // (see recordGrowthStoreHarmless). Map/Set
                // literals record no length: duplicate
                // keys/elements shrink them at
                // construction. The `#len` segment never
                // matches an assign place; branch joins
                // intersect it like any other place, so a
                // length that differs per branch is lost.
                const std::string literalType =
                    typeOfExpr(node).name;
                if (literalType == "Vec" ||
                    literalType == "Array") {
                    std::vector<std::string> lengthPlace =
                        prefix;
                    lengthPlace.push_back(
                        "#len=" + std::to_string(judged));
                    into.insert(std::move(lengthPlace));
                }
                return;
            }
            if (const auto* call =
                    dynamic_cast<const CallExpr*>(node)) {
                // An empty Arena/Pool (`Arena[T].new()`):
                // the element place is known harmless
                // exactly as an empty literal's, until an
                // `alloc` of an unknown element ends it.
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                const ResolvedType resultType =
                    typeOfExpr(node);
                if (member && member->member == "new" &&
                    call->args.empty() &&
                    (resultType.name == "Arena" ||
                     resultType.name == "Pool")) {
                    std::vector<std::string> next = prefix;
                    next.push_back("[]");
                    into.insert(std::move(next));
                }
                // A one-payload wrapper literal
                // (`Some(x)` / `Ok(x)` / `Err(x)` /
                // `Anchor.new(x)`): the payload sits at
                // the element place, so a sibling assign
                // replacing the whole wrapper can prove
                // the old payload harmless exactly as a
                // container element. Any other call
                // result stays unknown.
                const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get());
                const bool wrapperCall =
                    call->args.size() == 1 &&
                    ((calleeIdent &&
                      (calleeIdent->name == "Some" ||
                       calleeIdent->name == "Ok" ||
                       calleeIdent->name == "Err")) ||
                     (member && member->member == "new" &&
                      resultType.name == "Anchor"));
                if (wrapperCall) {
                    std::vector<std::string> next = prefix;
                    next.push_back("[]");
                    collect(call->args.front().get(),
                            std::move(next), into);
                }
                return;
            }
            // Any other value (a call result, a binding,
            // a projection) contributes no known place:
            // its elements are unknown, never guessed.
        };
    collect(value, {}, places);
    return places;
}


bool OwnershipChecker::valueKnownHarmless(
    const Expr* value) const {
    if (!value) {
        return false;
    }
    if (const auto places = knownHarmlessPlacesOf(value);
        places.has_value() &&
        places->count(std::vector<std::string>{})) {
        return true;
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(value)) {
        const auto it = varStates.find(ident->name);
        return it != varStates.end() &&
            it->second.knownHarmlessPlaces.has_value() &&
            it->second.knownHarmlessPlaces->count(
                std::vector<std::string>{});
    }
    return false;
}

namespace {

// Place descent to a root ident: root name and the
// path inside it (member names, "[]" index steps), or
// nullopt for a non-place / a place whose evaluation
// may call user code (an index call could mutate the
// very container whose proof is being kept).
std::optional<std::pair<std::string,
                        std::vector<std::string>>>
harmlessPlaceRootAndPath(const Expr* place) {
    std::vector<std::string> path;
    while (place) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(place)) {
            path.insert(path.begin(), member->member);
            place = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(
                           place)) {
            if (dynamic_cast<const CallExpr*>(
                    index->index.get())) {
                return std::nullopt;
            }
            path.insert(path.begin(), "[]");
            place = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(
                           place)) {
            place = borrow->target.get();
        } else {
            break;
        }
    }
    const auto* ident =
        dynamic_cast<const IdentExpr*>(place);
    if (!ident) {
        return std::nullopt;
    }
    return std::pair{ident->name, std::move(path)};
}

// Parse a successor place spelling (".fs[]") back into
// path segments; nullopt on an unparseable spelling.
std::optional<std::vector<std::string>>
parseHarmlessPlacePath(const std::string& placePath) {
    std::vector<std::string> full;
    for (size_t i = 0; i < placePath.size();) {
        if (placePath.compare(i, 2, "[]") == 0) {
            full.push_back("[]");
            i += 2;
        } else if (placePath[i] == '.') {
            size_t j = i + 1;
            while (j < placePath.size() &&
                   placePath[j] != '.' &&
                   placePath[j] != '[') {
                ++j;
            }
            if (j == i + 1) {
                // A '.' with no field name after it
                // (".[]"): not a spelling
                // successorUltimatePlaces produces, and
                // an empty segment would silently never
                // match a recorded place.
                return std::nullopt;
            }
            full.push_back(
                placePath.substr(i + 1, j - i - 1));
            i = j;
        } else {
            return std::nullopt;
        }
    }
    return full;
}

bool harmlessSegmentMatches(const std::string& place,
                            const std::string& step) {
    return place == step ||
        (place == "[]" && step.size() > 2 &&
         step.front() == '[');
}

// Does `place` sit at or under `prefix` (with the
// every-element "[]" segment matching a literal
// index step)?
bool harmlessPlaceUnder(
    const std::vector<std::string>& place,
    const std::vector<std::string>& prefix) {
    if (place.size() < prefix.size()) {
        return false;
    }
    for (size_t i = 0; i < prefix.size(); ++i) {
        if (!harmlessSegmentMatches(prefix[i], place[i]) &&
            !harmlessSegmentMatches(place[i], prefix[i])) {
            return false;
        }
    }
    return true;
}

// Evaluation of this expression may call user code
// (a closure literal's body does not run).
bool harmlessExprMayCall(const Expr* expr) {
    if (!expr ||
        dynamic_cast<const ClosureExpr*>(expr)) {
        return false;
    }
    if (dynamic_cast<const CallExpr*>(expr)) {
        return true;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        return harmlessExprMayCall(member->object.get());
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(expr)) {
        return harmlessExprMayCall(index->object.get()) ||
            harmlessExprMayCall(index->index.get());
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(expr)) {
        return harmlessExprMayCall(borrow->target.get());
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            if (harmlessExprMayCall(element.get())) {
                return true;
            }
        }
        return false;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            if (harmlessExprMayCall(element.get())) {
                return true;
            }
        }
        return false;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            if (harmlessExprMayCall(field.value.get())) {
                return true;
            }
        }
        return false;
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        return harmlessExprMayCall(binary->left.get()) ||
            harmlessExprMayCall(binary->right.get());
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr)) {
        return harmlessExprMayCall(unary->operand.get());
    }
    return false;
}

} // namespace

void OwnershipChecker::recordGrowthStoreHarmless(
    CallExpr* call) {
    if (!call) {
        return;
    }
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    if (!methodSignature.has_value() ||
        !methodSignature->isBuiltin) {
        return;
    }
    const std::string& name = methodSignature->name;
    const bool growth = name == "push" ||
        name == "try_push" || name == "alloc" ||
        name == "try_alloc";
    const bool insert = name == "insert";
    const bool replace = name == "replace";
    if (!growth && !insert && !replace) {
        return;
    }
    const auto* member =
        dynamic_cast<const MemberExpr*>(call->callee.get());
    if (!member) {
        return;
    }
    // The stored element: `insert`/`replace` take it
    // second (Map value; a Set insert takes it first
    // and may drop it on a duplicate, which is exactly
    // the unknown-element case below when it is not
    // known harmless).
    const Expr* stored = nullptr;
    if (growth || (insert &&
                   methodSignature->receiverType.name ==
                       "Set")) {
        if (!call->args.empty()) {
            stored = call->args.front().get();
        }
    } else if (call->args.size() >= 2) {
        stored = call->args[1].get();
    }
    if (!stored) {
        return;
    }
    const auto place =
        harmlessPlaceRootAndPath(member->object.get());
    if (!place.has_value()) {
        return;
    }
    const auto rootIt = varStates.find(place->first);
    if (rootIt == varStates.end()) {
        return;
    }
    // Ultimate owned roots the receiver place writes:
    // a direct owned root, or every root a `ref mut`
    // alias / carrier may point at (the alias form
    // kept the proof while the container changed
    // through the alias, so the proof now follows the
    // same ultimates the guard retargets to).
    std::vector<std::pair<std::string,
                          std::vector<std::string>>>
        targets;
    if (!rootIt->second.type->isView() &&
        !isBorrowCarrierType(rootIt->second.type)) {
        targets.emplace_back(place->first, place->second);
    } else {
        IdentExpr rootIdent;
        rootIdent.name = place->first;
        for (const auto& [key, targetName, placePath] :
             successorUltimatePlaces(&rootIdent)) {
            (void)key;
            const auto parsed =
                parseHarmlessPlacePath(placePath);
            if (!parsed.has_value()) {
                return;
            }
            std::vector<std::string> full = *parsed;
            full.insert(full.end(), place->second.begin(),
                        place->second.end());
            targets.emplace_back(targetName,
                                 std::move(full));
        }
        if (targets.empty()) {
            return;
        }
    }
    // An evaluation that may call user code (the
    // stored value, an insert key, a replace index)
    // could mutate the container's existing elements
    // before the store lands: the whole proof ends,
    // exactly as for any other mutating call. A known
    // harmless stored value is a literal/binding and
    // evaluates without user code by construction.
    bool mayCall = false;
    for (const auto& arg : call->args) {
        if (arg.get() != stored) {
            mayCall = mayCall ||
                harmlessExprMayCall(arg.get());
        }
    }
    mayCall = mayCall || harmlessExprMayCall(stored);
    const bool harmless = valueKnownHarmless(stored);
    // The stored value's own known places (a literal's,
    // or a binding's recorded places): a harmless
    // element landing at a known index records them
    // under that index, so a later sibling assign into
    // exactly that element -- or replacing the whole
    // stored container/wrapper -- proves its old value
    // harmless even when sibling elements of the outer
    // container are unknown.
    std::set<std::vector<std::string>> storedPlaces;
    if (const auto* storedIdent =
            dynamic_cast<const IdentExpr*>(stored)) {
        const auto storedIt =
            varStates.find(storedIdent->name);
        if (storedIt != varStates.end() &&
            storedIt->second.knownHarmlessPlaces
                .has_value()) {
            storedPlaces =
                *storedIt->second.knownHarmlessPlaces;
        }
    } else if (const auto places =
                   knownHarmlessPlacesOf(stored);
               places.has_value()) {
        storedPlaces = *places;
    }
    const bool storedPlacesKnown =
        harmless || !storedPlaces.empty();
    // The stored value is wholly known harmless for
    // its shape (a container whose every element is
    // known, a shape whose every field is, a wrapper
    // whose payload is): storing it into a container
    // whose every slot already carries that proof
    // keeps the every-slot proof, recorded under the
    // element place (`alloc(vec[move || false])` into
    // an empty Arena, then `g = vec[m]` through
    // `try_get_mut`).
    const std::function<bool(
        const Expr*, const std::vector<std::string>&)>
        storedWholly =
            [&](const Expr* node,
                const std::vector<std::string>& path)
            -> bool {
        if (storedPlaces.count(path)) {
            return true;
        }
        if (dynamic_cast<const ArrayExpr*>(node)) {
            std::vector<std::string> element = path;
            element.push_back("[]");
            return storedPlaces.count(element) != 0;
        }
        if (const auto* shape =
                dynamic_cast<const ShapeInitExpr*>(node)) {
            for (const auto& field : shape->fields) {
                std::vector<std::string> fieldPath = path;
                fieldPath.push_back(field.name);
                if (!storedWholly(field.value.get(),
                                  fieldPath)) {
                    return false;
                }
            }
            return !shape->fields.empty();
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(node)) {
            for (size_t i = 0; i < tuple->elements.size();
                 ++i) {
                std::vector<std::string> element = path;
                element.push_back(std::to_string(i));
                if (!storedWholly(
                        tuple->elements[i].get(),
                        element)) {
                    return false;
                }
            }
            return !tuple->elements.empty();
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            if (call->args.size() != 1) {
                return false;
            }
            std::vector<std::string> payload = path;
            payload.push_back("[]");
            return storedWholly(
                call->args.front().get(), payload);
        }
        return false;
    };
    const bool storedWhollyHarmless =
        storedWholly(stored, {});
    const bool pushLike =
        name == "push" || name == "try_push";
    for (const auto& [targetName, targetPath] : targets) {
        const auto it = varStates.find(targetName);
        if (it == varStates.end() ||
            !it->second.knownHarmlessPlaces.has_value()) {
            continue;
        }
        if (mayCall) {
            it->second.knownHarmlessPlaces = std::nullopt;
            continue;
        }
        // A place spelled with an every-element step
        // (`makers[0].push(...)` through an index) does
        // not name one container: its recorded length
        // places mix every inner container's length, so
        // no index proof is derived there.
        const bool exactPlace =
            std::find(targetPath.begin(), targetPath.end(),
                      "[]") == targetPath.end();
        std::optional<size_t> knownLength;
        if (pushLike && exactPlace) {
            for (const auto& place :
                 *it->second.knownHarmlessPlaces) {
                if (place.size() == targetPath.size() + 1 &&
                    std::equal(targetPath.begin(),
                               targetPath.end(),
                               place.begin()) &&
                    place.back().rfind("#len=", 0) == 0) {
                    knownLength = static_cast<size_t>(
                        std::stoul(place.back().substr(5)));
                }
            }
        }
        // The exact index a `replace` lands at, when it
        // is a literal.
        std::optional<std::string> replaceIndex;
        if (replace && exactPlace && !call->args.empty()) {
            if (const auto* literal =
                    dynamic_cast<const IntExpr*>(
                        call->args.front().get())) {
                replaceIndex = "[" + literal->value + "]";
            }
        }
        std::vector<std::string> elementPlace = targetPath;
        elementPlace.push_back("[]");
        // Every existing slot already carries the
        // aggregate proof (the element place itself for
        // a plain element, or its element place for a
        // container-valued slot) and the stored value
        // is wholly harmless: the every-slot proof
        // survives this store and gains the stored
        // value's places under the element place. A
        // container with an unknown slot has no such
        // proof to preserve, and a slot-specific proof
        // for the new slot alone is not recorded (the
        // carrier place does not name the slot).
        std::vector<std::string> slotElementPlace =
            elementPlace;
        slotElementPlace.push_back("[]");
        const bool preserveEverySlot =
            !replace && storedWhollyHarmless &&
            (it->second.knownHarmlessPlaces->count(
                 elementPlace) ||
             it->second.knownHarmlessPlaces->count(
                 slotElementPlace));
        if (harmless && !knownLength.has_value() &&
            !replaceIndex.has_value() &&
            !preserveEverySlot) {
            // Growth/insert/replace of a known harmless
            // element into a container whose every
            // element is known harmless keeps that
            // proof; existing literal-index places are
            // untouched either way. A container with
            // only some known elements gains no
            // every-element proof from one more -- the
            // known-length index proof below is the
            // exact form of that gain.
            continue;
        }
        auto& places =
            it->second.knownHarmlessPlaces.mut();
        if (preserveEverySlot) {
            for (const auto& storedPlace : storedPlaces) {
                std::vector<std::string> landed =
                    elementPlace;
                landed.insert(landed.end(),
                              storedPlace.begin(),
                              storedPlace.end());
                places.insert(std::move(landed));
            }
        }
        if (!harmless && !preserveEverySlot) {
            // Storing an unknown element ends the
            // every-element `[]` proof at this level:
            // an assign at an unnamed index may now
            // replace that unknown element. Literal-
            // index places of existing elements survive
            // growth (`push`/`alloc`/`insert` drop
            // nothing already stored), and a `replace`
            // ends only the replaced literal index (or
            // every literal index when its index is not
            // a literal). The `#len` place is updated
            // separately below.
            for (auto pit = places.begin();
                 pit != places.end();) {
                bool erase = false;
                if (pit->size() > targetPath.size() &&
                    harmlessPlaceUnder(
                        std::vector<std::string>(
                            pit->begin(),
                            pit->begin() +
                                static_cast<long>(
                                    targetPath.size())),
                        targetPath)) {
                    const std::string& step =
                        (*pit)[targetPath.size()];
                    if (step == "[]") {
                        erase = true;
                    } else if (replace && step.size() > 2 &&
                               step.front() == '[') {
                        erase =
                            !replaceIndex.has_value() ||
                            step == *replaceIndex;
                    }
                }
                if (erase) {
                    pit = places.erase(pit);
                } else {
                    ++pit;
                }
            }
        }
        if (knownLength.has_value()) {
            // The pushed element lands at exactly the
            // known length. `try_push` may instead hand
            // it back: the recorded index then names no
            // element and an assign there bounds-panics
            // dropping nothing, exactly the empty-
            // literal argument; the length still
            // advances in the proof so a second push's
            // index stays the later one.
            std::vector<std::string> oldLength = targetPath;
            oldLength.push_back(
                "#len=" + std::to_string(*knownLength));
            places.erase(oldLength);
            std::vector<std::string> newLength = targetPath;
            newLength.push_back("#len=" +
                                std::to_string(
                                    *knownLength + 1));
            places.insert(std::move(newLength));
            if (storedPlacesKnown) {
                const std::string index =
                    "[" + std::to_string(*knownLength) +
                    "]";
                for (const auto& storedPlace :
                     storedPlaces) {
                    std::vector<std::string> landed =
                        targetPath;
                    landed.push_back(index);
                    landed.insert(landed.end(),
                                  storedPlace.begin(),
                                  storedPlace.end());
                    places.insert(std::move(landed));
                }
            }
        }
        if (replaceIndex.has_value() &&
            storedPlacesKnown) {
            for (const auto& storedPlace : storedPlaces) {
                std::vector<std::string> landed =
                    targetPath;
                landed.push_back(*replaceIndex);
                landed.insert(landed.end(),
                              storedPlace.begin(),
                              storedPlace.end());
                places.insert(std::move(landed));
            }
        }
    }
}

void OwnershipChecker::eraseHarmlessCarrierAssignPlace(
    AssignStmt* assign) {
    if (!assign || assign->op != "=" || !assign->value ||
        valueKnownHarmless(assign->value.get())) {
        return;
    }
    const auto* ident =
        dynamic_cast<const IdentExpr*>(assign->target.get());
    if (!ident) {
        return;
    }
    for (const auto& [key, targetName, placePath] :
         successorUltimatePlaces(ident)) {
        (void)key;
        const auto parsed =
            parseHarmlessPlacePath(placePath);
        if (!parsed.has_value()) {
            continue;
        }
        const auto it = varStates.find(targetName);
        if (it == varStates.end() ||
            !it->second.knownHarmlessPlaces.has_value()) {
            continue;
        }
        // The carrier names the element slot itself:
        // the replaced place is the ultimate place, or
        // its element place when the carrier derivation
        // (`get_mut`/`try_get_mut` payload) does not
        // spell the element step.
        std::vector<std::string> elementPlace = *parsed;
        elementPlace.push_back("[]");
        auto& places =
            it->second.knownHarmlessPlaces.mut();
        for (auto pit = places.begin();
             pit != places.end();) {
            if (harmlessPlaceUnder(*pit, *parsed) ||
                harmlessPlaceUnder(*pit, elementPlace)) {
                pit = places.erase(pit);
            } else {
                ++pit;
            }
        }
    }
}

bool OwnershipChecker::markAssignSiblingTransfer(
    AssignStmt* assign) {
    if (assign) {
        // A re-marked assign (loop second pass) must
        // re-prove the harmless place; drop any proof
        // an earlier pass recorded for this node.
        harmlessAssignPreexistingGuards.erase(assign);
    }
    if (!assign || assign->op != "=" || !assign->value ||
        !assign->target) {
        return false;
    }
    // The stored value is the guarded sibling itself
    // (`makers[0] = m`) or an aggregate literal wrapping
    // it (`makers[0] = vec[m]`, `g = vec[m]` through a
    // slot carrier, `outer.bag = Bag { f: m }`,
    // `makers[0] = Some(m)`): the old value at the
    // place must be wholly known harmless, and every
    // guarded element the literal moves retargets its
    // guard to the container exactly as the plain form
    // does. A value shape outside that grammar (a call
    // result, a projection, a capturing closure leaf)
    // keeps the ordinary move conflict.
    std::vector<Expr*> guardedElements;
    bool valueShapeOk = true;
    const std::function<void(Expr*)> collectValue =
        [&](Expr* node) {
            if (!node || !valueShapeOk) {
                return;
            }
            if (auto* ident =
                    dynamic_cast<IdentExpr*>(node)) {
                const auto elementIt =
                    varStates.find(ident->name);
                if (elementIt != varStates.end() &&
                    !elementIt->second.activeBorrows
                         .empty()) {
                    guardedElements.push_back(node);
                }
                return;
            }
            if (auto* array =
                    dynamic_cast<ArrayExpr*>(node)) {
                const size_t guardedBefore =
                    guardedElements.size();
                for (size_t i = 0;
                     i < array->elements.size(); ++i) {
                    if (array->isMap && i % 2 == 0) {
                        // A map key is not a stored
                        // sibling; it only must not call
                        // user code while the guard
                        // retargets.
                        if (harmlessExprMayCall(
                                array->elements[i]
                                    .get())) {
                            valueShapeOk = false;
                        }
                        continue;
                    }
                    collectValue(
                        array->elements[i].get());
                }
                // A Map/Set literal drops a duplicate
                // entry at construction: wrapping the
                // guarded sibling in one whose keys are
                // not proven distinct literals could
                // drop the sibling itself before the
                // store lands (the wrap-literal rule
                // markPlainMakerTransfer already
                // applies to binding targets).
                if ((array->isMap || array->isSet) &&
                    guardedElements.size() >
                        guardedBefore) {
                    const size_t stride =
                        array->isMap ? 2 : 1;
                    if (array->elements.size() > stride) {
                        std::set<std::string> seen;
                        for (size_t i = 0;
                             i < array->elements.size();
                             i += stride) {
                            const Expr* key =
                                array->elements[i].get();
                            std::string spelling;
                            if (const auto* boolean =
                                    dynamic_cast<
                                        const BoolExpr*>(
                                        key)) {
                                spelling =
                                    boolean->value
                                        ? "b:1"
                                        : "b:0";
                            } else if (
                                const auto* text =
                                    dynamic_cast<
                                        const StringExpr*>(
                                        key)) {
                                spelling =
                                    "s:" + text->value;
                            } else if (
                                const auto* ch =
                                    dynamic_cast<
                                        const CharExpr*>(
                                        key)) {
                                spelling =
                                    "c:" +
                                    std::to_string(
                                        ch->value);
                            } else {
                                const IntExpr* integer =
                                    dynamic_cast<
                                        const IntExpr*>(
                                        key);
                                std::string sign;
                                if (const auto* unary =
                                        dynamic_cast<
                                            const UnaryExpr*>(
                                            key);
                                    unary &&
                                    unary->op == "-") {
                                    integer = dynamic_cast<
                                        const IntExpr*>(
                                        unary->operand
                                            .get());
                                    sign = "-";
                                }
                                if (integer &&
                                    !integer->value
                                         .empty() &&
                                    std::all_of(
                                        integer->value
                                            .begin(),
                                        integer->value
                                            .end(),
                                        [](char c) {
                                            return c >=
                                                       '0' &&
                                                c <= '9';
                                        }) &&
                                    !(integer->value
                                              .size() >
                                          1 &&
                                      integer->value
                                              .front() ==
                                          '0')) {
                                    spelling = "i:" + sign +
                                               integer
                                                   ->value;
                                }
                            }
                            if (spelling.empty() ||
                                !seen.insert(spelling)
                                     .second) {
                                valueShapeOk = false;
                                break;
                            }
                        }
                    }
                }
                return;
            }
            if (auto* shape =
                    dynamic_cast<ShapeInitExpr*>(node)) {
                for (auto& field : shape->fields) {
                    collectValue(field.value.get());
                }
                return;
            }
            if (auto* tuple =
                    dynamic_cast<TupleExpr*>(node)) {
                for (auto& element : tuple->elements) {
                    collectValue(element.get());
                }
                return;
            }
            if (auto* call =
                    dynamic_cast<CallExpr*>(node)) {
                const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get());
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                const bool wrapperCall =
                    call->args.size() == 1 &&
                    ((calleeIdent &&
                      (calleeIdent->name == "Some" ||
                       calleeIdent->name == "Ok" ||
                       calleeIdent->name == "Err")) ||
                     (member && member->member == "new" &&
                      typeOfExpr(node).name ==
                          "Anchor"));
                if (wrapperCall) {
                    collectValue(call->args.front().get());
                    return;
                }
                valueShapeOk = false;
                return;
            }
            if (const auto* closure =
                    dynamic_cast<const ClosureExpr*>(
                        node)) {
                if (!closure->captures.empty()) {
                    valueShapeOk = false;
                }
                return;
            }
            if (dynamic_cast<const BoolExpr*>(node) ||
                dynamic_cast<const IntExpr*>(node) ||
                dynamic_cast<const FloatExpr*>(node) ||
                dynamic_cast<const CharExpr*>(node) ||
                dynamic_cast<const StringExpr*>(node)) {
                return;
            }
            valueShapeOk = false;
        };
    collectValue(assign->value.get());
    if (!valueShapeOk) {
        return false;
    }
    // A write-through carrier binding target (`g = m`
    // where `g` is the `try_get_mut`/`get_mut` payload)
    // names the element slot itself; its ultimate
    // place decides below exactly as a Span element
    // place does. The guard retargets to the ultimate
    // container, not to the payload binding that dies
    // at the end of the `pick` (integrasi47 residual).
    const bool identCarrierTarget =
        dynamic_cast<const IdentExpr*>(
            assign->target.get()) != nullptr;
    if (!identCarrierTarget &&
        !dynamic_cast<const MemberExpr*>(
            assign->target.get()) &&
        !dynamic_cast<const IndexExpr*>(
            assign->target.get())) {
        return false;
    }
    // Target place path and root binding.
    std::vector<std::string> path;
    const Expr* place = assign->target.get();
    while (place) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(place)) {
            path.insert(path.begin(), member->member);
            place = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(
                           place)) {
            // A literal index names its exact element
            // place (`[1]`), so a second assign there
            // keeps the first element's guard; any
            // other index is the every-element place.
            if (const auto* literal =
                    dynamic_cast<const IntExpr*>(
                        index->index.get())) {
                path.insert(path.begin(),
                            "[" +
                                literal->value +
                                "]");
            } else {
                path.insert(path.begin(), "[]");
            }
            place = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(
                           place)) {
            place = borrow->target.get();
        } else {
            break;
        }
    }
    const auto* rootIdent =
        dynamic_cast<const IdentExpr*>(place);
    if (!rootIdent) {
        return false;
    }
    const auto rootIt = varStates.find(rootIdent->name);
    if (rootIt == varStates.end()) {
        return false;
    }
    const auto harmlessAt =
        [&](const std::string& name,
            const std::vector<std::string>& fullPath) {
            const auto it = varStates.find(name);
            if (it == varStates.end() ||
                !it->second.knownHarmlessPlaces
                     .has_value()) {
                return false;
            }
            // A literal-index place matches its exact
            // proof or the every-element `[]` proof.
            for (const auto& place :
                 *it->second.knownHarmlessPlaces) {
                if (place.size() != fullPath.size()) {
                    continue;
                }
                bool matches = true;
                for (size_t i = 0; i < place.size();
                     ++i) {
                    if (place[i] != fullPath[i] &&
                        !(place[i] == "[]" &&
                          fullPath[i].size() > 2 &&
                          fullPath[i].front() == '[')) {
                        matches = false;
                        break;
                    }
                }
                if (matches) {
                    return true;
                }
            }
            return false;
        };
    // The old value at `fullPath` is wholly known
    // harmless for the shape of the new value: the
    // place itself is a known harmless element, or
    // every element/field/payload the new value's
    // shape names is. A container value needs the
    // every-element proof (dropping the old container
    // drops all of it, not only the index a literal
    // names); a shape value needs each field; a
    // wrapper value needs its payload place.
    const std::function<bool(
        const Expr*, const std::string&,
        const std::vector<std::string>&)>
        oldHarmless =
            [&](const Expr* node, const std::string& name,
                const std::vector<std::string>& fullPath)
            -> bool {
        if (harmlessAt(name, fullPath)) {
            return true;
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(node)) {
            (void)array;
            std::vector<std::string> elementPlace =
                fullPath;
            elementPlace.push_back("[]");
            return harmlessAt(name, elementPlace);
        }
        if (const auto* shape =
                dynamic_cast<const ShapeInitExpr*>(node)) {
            for (const auto& field : shape->fields) {
                std::vector<std::string> fieldPlace =
                    fullPath;
                fieldPlace.push_back(field.name);
                if (!oldHarmless(field.value.get(), name,
                                 fieldPlace)) {
                    return false;
                }
            }
            return !shape->fields.empty();
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(node)) {
            for (size_t i = 0; i < tuple->elements.size();
                 ++i) {
                std::vector<std::string> elementPlace =
                    fullPath;
                elementPlace.push_back(std::to_string(i));
                if (!oldHarmless(
                        tuple->elements[i].get(), name,
                        elementPlace)) {
                    return false;
                }
            }
            return !tuple->elements.empty();
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            // Only the wrapper shapes collectValue
            // admitted reach here.
            if (call->args.size() != 1) {
                return false;
            }
            std::vector<std::string> payloadPlace =
                fullPath;
            payloadPlace.push_back("[]");
            return oldHarmless(call->args.front().get(),
                               name, payloadPlace);
        }
        return false;
    };
    // Retarget every guarded element the value moves.
    // No guarded element (a harmless literal assign
    // into a known place) is exact by the exemption
    // alone; a guarded element whose guard shape does
    // not qualify keeps the move conflict.
    const auto retargetAll = [&]() {
        bool allRetargeted = true;
        for (Expr* element : guardedElements) {
            allRetargeted =
                retargetSiblingGuards(element, rootIdent,
                                      false, nullptr,
                                      assign) &&
                allRetargeted;
        }
        return allRetargeted;
    };
    if (identCarrierTarget &&
        rootIt->second.type->viewKind != "ref mut") {
        // A plain rebind of an owned/view binding is
        // not a slot store.
        return false;
    }
    if (!rootIt->second.type->isView() &&
        !isBorrowCarrierType(rootIt->second.type)) {
        // Direct place of an owned local (`makers[0]`,
        // `bag.f`): the old element must be known
        // harmless. A parameter root carries no known
        // places, so it keeps the conflict.
        if (oldHarmless(assign->value.get(),
                        rootIdent->name, path)) {
            // An earlier sibling store into a disjoint
            // known-harmless place froze this container
            // with its guard; replacing this place's
            // known literal drops nothing that guard
            // protects, so this assign is exempt from
            // that guard (a later change still
            // conflicts), whether or not the new value
            // itself carries a guard to retarget.
            auto& preexisting =
                harmlessAssignPreexistingGuards[assign];
            for (const BorrowToken& active :
                 rootIt->second.activeBorrows) {
                if (active.storedElementGuard) {
                    preexisting.insert(active.borrowId);
                }
                // The stored-element guard, and the
                // capture-guard clone tagged with the
                // container itself for a closure an
                // earlier store placed in a disjoint
                // element: neither protects the known
                // literal this assign replaces.
                if (active.storedElementGuard ||
                    (active.viewKind == "ref" &&
                     !active.reservedPlace &&
                     !active.heldClaimGuard &&
                     active.carrierBindingKey ==
                         rootIt->second
                             .backendBindingKey.str())) {
                    siblingStoreGuardExemptions.insert(
                        {assign, active.borrowId});
                    siblingStoreGuardExemptions.insert(
                        {assign->target.get(),
                         active.borrowId});
                    siblingStoreGuardExemptions.insert(
                        {rootIdent, active.borrowId});
                }
            }
            return retargetAll();
        }
        return false;
    }
    // Carrier place (`v[0]` through a writable Span):
    // every ultimate root the carrier may write must
    // hold a known harmless element at the composed
    // place, or the old element it drops is unknown.
    const auto ultimates =
        successorUltimatePlaces(rootIdent);
    if (ultimates.empty()) {
        return false;
    }
    for (const auto& [key, name, placePath] : ultimates) {
        (void)key;
        const auto parsed =
            parseHarmlessPlacePath(placePath);
        if (!parsed.has_value()) {
            return false;
        }
        std::vector<std::string> full = *parsed;
        full.insert(full.end(), path.begin(), path.end());
        // A slot carrier derivation (`get_mut` payload)
        // may name the container without the element
        // step, so an inner assign (`g[0] = m` over a
        // Map slot holding a Vec) composes with the
        // step inserted between the ultimate place and
        // the assign path. Either composition proving
        // the old value wholly harmless is exact: the
        // inserted-step place is the every-slot proof
        // for exactly that inner element.
        std::vector<std::string> slotFull = *parsed;
        slotFull.push_back("[]");
        slotFull.insert(slotFull.end(), path.begin(),
                        path.end());
        if (!oldHarmless(assign->value.get(), name,
                         full) &&
            !oldHarmless(assign->value.get(), name,
                         slotFull)) {
            // The carrier derivation (`try_get_mut` /
            // `get_mut` payload) names the container
            // place, not the element step: the slot's
            // old element is the every-element place
            // inside it. A whole-container alias
            // (`val g = ref mut makers; g = other`)
            // replacing the container with a plain
            // binding takes no element step -- only a
            // non-container pointee does -- while an
            // aggregate literal value proves the old
            // container wholly harmless element by
            // element at the element place, which is
            // exactly what dropping it needs.
            static const std::unordered_set<std::string>
                containerPointees = {"Vec", "Array", "Map",
                                     "Set", "Queue",
                                     "Arena", "Pool",
                                     "Span"};
            std::vector<std::string> elementPlace = full;
            elementPlace.push_back("[]");
            const bool aggregateValue =
                !dynamic_cast<const IdentExpr*>(
                    assign->value.get());
            if (!identCarrierTarget ||
                (!aggregateValue &&
                 containerPointees.count(
                     rootIt->second.type->name)) ||
                !oldHarmless(assign->value.get(), name,
                             elementPlace)) {
                return false;
            }
        }
    }
    auto& preexisting =
        harmlessAssignPreexistingGuards[assign];
    for (const auto& [key, name, placePath] : ultimates) {
        (void)placePath;
        const auto it = varStates.find(name);
        if (it == varStates.end()) {
            continue;
        }
        for (const BorrowToken& active :
             it->second.activeBorrows) {
            if (active.storedElementGuard) {
                preexisting.insert(active.borrowId);
            }
            if (active.storedElementGuard ||
                (active.viewKind == "ref" &&
                 !active.reservedPlace &&
                 !active.heldClaimGuard &&
                 active.carrierBindingKey == key)) {
                siblingStoreGuardExemptions.insert(
                    {assign, active.borrowId});
                siblingStoreGuardExemptions.insert(
                    {assign->target.get(),
                     active.borrowId});
                siblingStoreGuardExemptions.insert(
                    {rootIdent, active.borrowId});
            }
        }
    }
    return retargetAll();
}

namespace {

// Does this expression mention `name` as a binding
// (closure bodies included: a capture mentions it)?
bool exprMentionsName(const Expr* expr,
                      const std::string& name) {
    if (!expr) {
        return false;
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(expr)) {
        return ident->name == name;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        return exprMentionsName(member->object.get(),
                                name);
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(expr)) {
        return exprMentionsName(index->object.get(),
                                name) ||
            exprMentionsName(index->index.get(), name);
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(expr)) {
        return exprMentionsName(borrow->target.get(),
                                name);
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        if (exprMentionsName(call->callee.get(), name)) {
            return true;
        }
        for (const auto& arg : call->args) {
            if (exprMentionsName(arg.get(), name)) {
                return true;
            }
        }
        return false;
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        return exprMentionsName(binary->left.get(),
                                name) ||
            exprMentionsName(binary->right.get(), name);
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr)) {
        return exprMentionsName(unary->operand.get(),
                                name);
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            if (exprMentionsName(element.get(), name)) {
                return true;
            }
        }
        return false;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            if (exprMentionsName(element.get(), name)) {
                return true;
            }
        }
        return false;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            if (exprMentionsName(field.value.get(),
                                 name)) {
                return true;
            }
        }
        return false;
    }
    if (const auto* closure =
            dynamic_cast<const ClosureExpr*>(expr)) {
        for (const ClosureCapture& capture :
             closure->captures) {
            if (capture.name == name) {
                return true;
            }
        }
        if (exprMentionsName(closure->bodyExpr.get(),
                             name)) {
            return true;
        }
        if (closure->bodyBlock) {
            for (const auto& stmt :
                 closure->bodyBlock->statements) {
                if (const auto* exprStmt =
                        dynamic_cast<const ExprStmt*>(
                            stmt.get())) {
                    if (exprMentionsName(
                            exprStmt->expr.get(), name)) {
                        return true;
                    }
                } else if (const auto* ret =
                               dynamic_cast<
                                   const ReturnStmt*>(
                                   stmt.get())) {
                    if (exprMentionsName(ret->value.get(),
                                         name)) {
                        return true;
                    }
                } else {
                    return true;
                }
            }
        }
        return false;
    }
    if (const auto* fstring =
            dynamic_cast<const FStringExpr*>(expr)) {
        for (const auto& part : fstring->parts) {
            if (part.expr &&
                exprMentionsName(part.expr.get(), name)) {
                return true;
            }
        }
        return false;
    }
    // If/pick expressions and anything unlisted: treat
    // as mentioning, never guess a body is clean.
    return true;
}

bool exprHasCall(const Expr* expr) {
    if (!expr) {
        return false;
    }
    if (dynamic_cast<const CallExpr*>(expr)) {
        return true;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        return exprHasCall(member->object.get());
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(expr)) {
        return exprHasCall(index->object.get()) ||
            exprHasCall(index->index.get());
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(expr)) {
        return exprHasCall(borrow->target.get());
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        return exprHasCall(binary->left.get()) ||
            exprHasCall(binary->right.get());
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr)) {
        return exprHasCall(unary->operand.get());
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            if (exprHasCall(element.get())) return true;
        }
        return false;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            if (exprHasCall(element.get())) return true;
        }
        return false;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            if (exprHasCall(field.value.get())) {
                return true;
            }
        }
        return false;
    }
    if (dynamic_cast<const ClosureExpr*>(expr) ||
        dynamic_cast<const IfExpr*>(expr) ||
        dynamic_cast<const PickExpr*>(expr)) {
        return true;
    }
    return false;
}

// Place descent to a root ident: the root name and the
// path inside it, or nullopt for a non-place.
std::optional<std::pair<std::string,
                        std::vector<std::string>>>
placeRootAndPath(const Expr* place) {
    std::vector<std::string> path;
    while (place) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(place)) {
            path.insert(path.begin(), member->member);
            place = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(
                           place)) {
            path.insert(path.begin(), "[]");
            place = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(
                           place)) {
            place = borrow->target.get();
        } else {
            break;
        }
    }
    const auto* ident =
        dynamic_cast<const IdentExpr*>(place);
    if (!ident) {
        return std::nullopt;
    }
    return std::pair{ident->name, std::move(path)};
}

} // namespace

void OwnershipChecker::markHelperSiblingTransfer(
    CallExpr* call, Expr* arg) {
    if (!call || !arg ||
        !dynamic_cast<const IdentExpr*>(arg)) {
        return;
    }
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    const FunctionSignature* signature =
        methodSignature.has_value()
            ? &methodSignature->function
            : resolveCallSignature(call->callee.get());
    if (!signature || signature->identity.empty() ||
        (methodSignature.has_value() &&
         methodSignature->isBuiltin)) {
        return;
    }
    const auto declIt =
        fnDeclsByIdentity.find(signature->identity);
    if (declIt == fnDeclsByIdentity.end()) {
        return;
    }
    // Input expressions in parameter order (self first
    // for a method), matching FnDecl::params.
    std::vector<Expr*> inputs;
    if (methodSignature.has_value()) {
        if (const auto* member =
                dynamic_cast<MemberExpr*>(
                    call->callee.get())) {
            inputs.push_back(member->object.get());
        }
    }
    for (auto& input : call->args) {
        inputs.push_back(input.get());
    }
    std::optional<size_t> valueParam;
    for (size_t i = 0; i < inputs.size(); ++i) {
        if (inputs[i] == arg) {
            valueParam = i;
        }
    }
    if (!valueParam.has_value()) {
        return;
    }
    // Prove the callee body stores its value parameter
    // into a `ref mut` parameter place by a keeping
    // growth store and never drops, extracts, calls,
    // or escapes it: exactly one unconditional
    // top-level store statement, the value mentioned
    // only there, the target mentioned only there and
    // in header reads, and no other call anywhere in
    // the body (a call could reach the container
    // through a capture or an alias parameter).
    // Forwarding through another proven helper
    // composes. Anything else keeps the conflict.
    const std::function<std::optional<
        std::pair<size_t, std::vector<std::string>>>(
        FnDecl*, size_t, int)>
        proveStore = [&](FnDecl* fn, size_t valueIndex,
                         int depth)
        -> std::optional<
            std::pair<size_t, std::vector<std::string>>> {
        if (!fn || !fn->body || depth > 4 ||
            valueIndex >= fn->params.size() ||
            fn->params[valueIndex].isSelf) {
            return std::nullopt;
        }
        const FunctionSignature* fnSig =
            semantic ? semantic->lookupFunctionSignature(fn)
                     : nullptr;
        if (!fnSig) {
            return std::nullopt;
        }
        const bool hasSelf = !fn->params.empty() &&
            fn->params.front().isSelf;
        const auto paramType =
            [&](size_t index) -> std::optional<ResolvedType> {
            if (index == 0 && hasSelf) {
                return fnSig->receiverType;
            }
            const size_t plain = index - (hasSelf ? 1 : 0);
            if (plain < fnSig->paramTypes.size()) {
                return fnSig->paramTypes[plain];
            }
            return std::nullopt;
        };
        const auto valueType = paramType(valueIndex);
        if (!valueType.has_value() ||
            !valueType->viewKind.empty()) {
            return std::nullopt;
        }
        const std::string valueName =
            fn->params[valueIndex].name;
        std::optional<std::pair<
            size_t, std::vector<std::string>>>
            store;
        std::string targetName;
        const Stmt* storeStmt = nullptr;
        const auto noteStore =
            [&](size_t targetIndex,
                std::vector<std::string> path,
                const Stmt* stmt) {
                if (store.has_value() ||
                    targetIndex >= fn->params.size()) {
                    return false;
                }
                const auto targetType =
                    paramType(targetIndex);
                if (!targetType.has_value() ||
                    targetType->viewKind != "ref mut") {
                    return false;
                }
                store = std::pair{targetIndex,
                                  std::move(path)};
                targetName = fn->params[targetIndex].name;
                storeStmt = stmt;
                return true;
            };
        const auto paramIndexOf =
            [&](const std::string& name)
            -> std::optional<size_t> {
            for (size_t i = 0; i < fn->params.size();
                 ++i) {
                if (fn->params[i].name == name) {
                    return i;
                }
            }
            return std::nullopt;
        };
        // Classify one top-level statement's expression
        // as the store, a header read, or neither.
        const std::function<bool(const Expr*, const Stmt*)>
            classifyCall = [&](const Expr* expr,
                               const Stmt* stmt) {
                const auto* innerCall =
                    dynamic_cast<const CallExpr*>(expr);
                if (!innerCall) {
                    return false;
                }
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        innerCall->callee.get());
                if (member &&
                    (member->member == "push" ||
                     member->member == "alloc") &&
                    innerCall->args.size() == 1) {
                    const auto* stored =
                        dynamic_cast<const IdentExpr*>(
                            innerCall->args[0].get());
                    if (!stored ||
                        stored->name != valueName) {
                        return false;
                    }
                    const auto place = placeRootAndPath(
                        member->object.get());
                    if (!place.has_value()) {
                        return false;
                    }
                    const auto targetIndex =
                        paramIndexOf(place->first);
                    return targetIndex.has_value() &&
                        noteStore(*targetIndex,
                                  place->second, stmt);
                }
                if (member &&
                    (member->member == "len" ||
                     member->member == "is_empty" ||
                     member->member == "capacity")) {
                    // Header read of the target place,
                    // decided after the store is known:
                    // recorded by the mention scan below
                    // through targetName; here it only
                    // must not mention the value.
                    for (const auto& input :
                         innerCall->args) {
                        if (exprMentionsName(
                                input.get(), valueName)) {
                            return false;
                        }
                    }
                    return true;
                }
                // Forwarding call: the value goes to a
                // proven helper at some parameter, and
                // that helper's target actual is a
                // place of one of this body's
                // parameters.
                const auto innerMethod =
                    resolveMethodSignature(
                        innerCall->callee.get());
                const FunctionSignature* innerSig =
                    innerMethod.has_value()
                        ? &innerMethod->function
                        : resolveCallSignature(
                              innerCall->callee.get());
                if (!innerSig ||
                    innerSig->identity.empty() ||
                    (innerMethod.has_value() &&
                     innerMethod->isBuiltin)) {
                    return false;
                }
                const auto innerDecl = fnDeclsByIdentity
                    .find(innerSig->identity);
                if (innerDecl == fnDeclsByIdentity.end()) {
                    return false;
                }
                std::vector<const Expr*> innerInputs;
                if (innerMethod.has_value()) {
                    if (const auto* innerMember =
                            dynamic_cast<const MemberExpr*>(
                                innerCall->callee.get())) {
                        innerInputs.push_back(
                            innerMember->object.get());
                    }
                }
                for (const auto& input : innerCall->args) {
                    innerInputs.push_back(input.get());
                }
                std::optional<size_t> innerValue;
                for (size_t i = 0;
                     i < innerInputs.size(); ++i) {
                    if (const auto* ident =
                            dynamic_cast<const IdentExpr*>(
                                innerInputs[i]);
                        ident &&
                        ident->name == valueName) {
                        innerValue = i;
                    }
                }
                if (!innerValue.has_value()) {
                    return false;
                }
                const auto innerStore = proveStore(
                    innerDecl->second, *innerValue,
                    depth + 1);
                if (!innerStore.has_value() ||
                    innerStore->first >=
                        innerInputs.size()) {
                    return false;
                }
                const auto place = placeRootAndPath(
                    innerInputs[innerStore->first]);
                if (!place.has_value()) {
                    return false;
                }
                const auto targetIndex =
                    paramIndexOf(place->first);
                if (!targetIndex.has_value()) {
                    return false;
                }
                std::vector<std::string> path =
                    place->second;
                path.insert(path.end(),
                            innerStore->second.begin(),
                            innerStore->second.end());
                return noteStore(*targetIndex,
                                 std::move(path), stmt);
            };
        for (const auto& stmtPtr : fn->body->statements) {
            const Stmt* stmt = stmtPtr.get();
            const Expr* stmtExpr = nullptr;
            if (const auto* exprStmt =
                    dynamic_cast<const ExprStmt*>(stmt)) {
                stmtExpr = exprStmt->expr.get();
            } else if (const auto* bind =
                           dynamic_cast<const BindingStmt*>(
                               stmt)) {
                stmtExpr = bind->value.get();
                if (bind->name == valueName) {
                    return std::nullopt;
                }
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(
                               stmt)) {
                stmtExpr = ret->value.get();
                if (stmtExpr &&
                    exprMentionsName(stmtExpr, valueName)) {
                    return std::nullopt;
                }
                if (stmtExpr && exprHasCall(stmtExpr) &&
                    !classifyCall(stmtExpr, stmt)) {
                    return std::nullopt;
                }
                continue;
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(
                               stmt)) {
                if (exprMentionsName(assign->target.get(),
                                     valueName) ||
                    exprMentionsName(assign->value.get(),
                                     valueName) ||
                    exprHasCall(assign->value.get())) {
                    return std::nullopt;
                }
                continue;
            } else {
                return std::nullopt;
            }
            if (!stmtExpr) {
                continue;
            }
            if (dynamic_cast<const CallExpr*>(stmtExpr)) {
                if (!classifyCall(stmtExpr, stmt)) {
                    return std::nullopt;
                }
            } else if (exprMentionsName(stmtExpr,
                                        valueName) ||
                       exprHasCall(stmtExpr)) {
                return std::nullopt;
            }
        }
        if (!store.has_value()) {
            return std::nullopt;
        }
        // The target may be mentioned only in the store
        // statement and in header reads of its place;
        // any other mention (a pop, a reset, a hand-off,
        // an extraction) could drop the element.
        for (const auto& stmtPtr : fn->body->statements) {
            const Stmt* stmt = stmtPtr.get();
            if (stmt == storeStmt) {
                continue;
            }
            const Expr* stmtExpr = nullptr;
            if (const auto* exprStmt =
                    dynamic_cast<const ExprStmt*>(stmt)) {
                stmtExpr = exprStmt->expr.get();
            } else if (const auto* bind =
                           dynamic_cast<const BindingStmt*>(
                               stmt)) {
                stmtExpr = bind->value.get();
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(
                               stmt)) {
                stmtExpr = ret->value.get();
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(
                               stmt)) {
                if (exprMentionsName(assign->target.get(),
                                     targetName) ||
                    exprMentionsName(assign->value.get(),
                                     targetName)) {
                    return std::nullopt;
                }
                continue;
            }
            if (!stmtExpr ||
                !exprMentionsName(stmtExpr, targetName)) {
                continue;
            }
            const auto* innerCall =
                dynamic_cast<const CallExpr*>(stmtExpr);
            const auto* member =
                innerCall
                    ? dynamic_cast<const MemberExpr*>(
                          innerCall->callee.get())
                    : nullptr;
            const bool headerRead = member &&
                (member->member == "len" ||
                 member->member == "is_empty" ||
                 member->member == "capacity");
            if (!headerRead) {
                return std::nullopt;
            }
            const auto place =
                placeRootAndPath(member->object.get());
            if (!place.has_value() ||
                place->first != targetName) {
                return std::nullopt;
            }
        }
        return store;
    };
    const auto store =
        proveStore(declIt->second, *valueParam, 0);
    if (!store.has_value() ||
        store->first >= inputs.size()) {
        return;
    }
    const auto place = placeRootAndPath(inputs[store->first]);
    if (!place.has_value()) {
        return;
    }
    IdentExpr rootIdent;
    rootIdent.name = place->first;
    retargetSiblingGuards(arg, &rootIdent, false, call,
                          inputs[store->first]);
}

void OwnershipChecker::applyBoundStoreTransfers(
    const Expr* value, const std::string& targetName) {
    if (pendingBoundStoreTransfers.empty()) {
        return;
    }
    const auto targetIt = varStates.find(targetName);
    std::vector<BoundStoreTransfer> remaining;
    for (auto& transfer : pendingBoundStoreTransfers) {
        if (transfer.call != value ||
            targetIt == varStates.end()) {
            remaining.push_back(std::move(transfer));
            continue;
        }
        for (const BorrowToken& guard : transfer.guards) {
            BorrowToken retargeted = guard;
            retargeted.rootName = targetName;
            retargeted.rootBindingIdentity =
                targetIt->second.bindingIdentity;
            retargeted.accessPath.clear();
            retargeted.storedElementGuard = true;
            retargeted.borrowId = nextBorrowId++;
            retargeted.reborrowAncestorIds.push_back(
                guard.borrowId);
            bool present = false;
            for (const BorrowToken& active :
                 targetIt->second.activeBorrows) {
                present = present ||
                    (active.storedElementGuard &&
                     active.carrierBindingKey ==
                         retargeted.carrierBindingKey &&
                     active.rootBindingIdentity ==
                         retargeted.rootBindingIdentity);
            }
            if (!present) {
                targetIt->second.activeBorrows.push_back(
                    std::move(retargeted));
            }
        }
    }
    pendingBoundStoreTransfers = std::move(remaining);
}

void OwnershipChecker::applyPlainMakerTransfers(
    const std::string& targetName) {
    if (pendingPlainMakerTransfers.empty()) {
        return;
    }
    const auto targetIt = varStates.find(targetName);
    if (targetIt == varStates.end()) {
        pendingPlainMakerTransfers.clear();
        return;
    }
    for (const PlainMakerTransfer& transfer :
         pendingPlainMakerTransfers) {
        if (transfer.targetName != targetName) {
            continue;
        }
        BorrowToken token = transfer.token;
        token.rootName = targetName;
        token.rootBindingIdentity =
            targetIt->second.bindingIdentity;
        token.accessPath.clear();
        // The element now lives in the target binding:
        // growth of a wrapping Vec copies its header and
        // drops nothing, and exitScope guards a target
        // that drops before the carrier's last use.
        token.storedElementGuard = true;
        bool present = false;
        for (const BorrowToken& active :
             targetIt->second.activeBorrows) {
            present = present ||
                (active.carrierBindingKey ==
                     token.carrierBindingKey &&
                 active.rootBindingIdentity ==
                     token.rootBindingIdentity);
        }
        if (!present) {
            targetIt->second.activeBorrows.push_back(
                std::move(token));
        }
    }
    pendingPlainMakerTransfers.clear();
}

namespace {

// One closure element's environment relation inside a
// body being analyzed for tuple independence: the names
// whose environment it borrows or shares, whether it is
// a parameter (whose relation to a sibling parameter
// the caller decides), and the container it was
// extracted from, if any.
struct TupleElementRelation {
    bool unknown = false;
    bool isParameter = false;
    std::set<std::string> depends;
    std::string extractionRoot;
};

bool tupleRelationsIndependent(
    const std::vector<TupleElementRelation>& relations,
    const std::vector<std::string>& names) {
    for (size_t i = 0; i < relations.size(); ++i) {
        for (size_t j = i + 1; j < relations.size(); ++j) {
            const TupleElementRelation& left = relations[i];
            const TupleElementRelation& right = relations[j];
            if (left.unknown || right.unknown) {
                return false;
            }
            if (left.isParameter && right.isParameter) {
                return false;
            }
            if (!names[i].empty() && names[i] == names[j]) {
                return false;
            }
            if (!names[j].empty() &&
                left.depends.count(names[j])) {
                return false;
            }
            if (!names[i].empty() &&
                right.depends.count(names[i])) {
                return false;
            }
            if (!left.extractionRoot.empty() &&
                left.extractionRoot ==
                    right.extractionRoot) {
                return false;
            }
        }
    }
    return true;
}

} // namespace

bool OwnershipChecker::tupleElementsProvenIndependent(
    const std::vector<Expr*>& elements) const {
    size_t fnDeepTotal = 0;
    for (Expr* element : elements) {
        if (typeContainsFnDeep(typeOfExpr(element))) {
            ++fnDeepTotal;
        }
    }
    if (fnDeepTotal < 2) {
        return true;
    }
    std::vector<TupleElementRelation> relations;
    std::vector<std::string> names;
    size_t fnDeep = 0;
    for (Expr* element : elements) {
        const ResolvedType type = typeOfExpr(element);
        if (!typeContainsFnDeep(type)) {
            continue;
        }
        ++fnDeep;
        if (type.name != "Fn") {
            return false;
        }
        TupleElementRelation relation;
        std::string name;
        if (const auto* literal =
                dynamic_cast<const ClosureExpr*>(element)) {
            for (const ClosureCapture& capture :
                 literal->captures) {
                relation.depends.insert(capture.name);
            }
        } else if (const auto* ident =
                       dynamic_cast<const IdentExpr*>(
                           element)) {
            name = ident->name;
            const auto stateIt = varStates.find(ident->name);
            if (stateIt == varStates.end()) {
                if (!resolveCallSignature(element)) {
                    relation.unknown = true;
                }
            } else {
                relation.isParameter =
                    stateIt->second.isParameter;
                const std::string key =
                    ident->backendBindingKey.empty()
                        ? stateIt->second.backendBindingKey.str()
                        : ident->backendBindingKey;
                // The element depends on every binding
                // whose environment its guard tokens root
                // at (its maker), and on an aggregate
                // whose envguard stamp it carries.
                for (const auto& [ownerName, ownerState] :
                     varStates) {
                    for (const BorrowToken& active :
                         ownerState.activeBorrows) {
                        if (active.carrierBindingKey != key ||
                            key.empty()) {
                            continue;
                        }
                        if (active.rootBindingIdentity ==
                            ownerState.bindingIdentity) {
                            relation.depends.insert(
                                ownerName);
                        } else if (
                            active.rootBindingIdentity
                                    .rfind("envguard:", 0) ==
                                0 ||
                            active.rootBindingIdentity
                                    .rfind("aggregate:", 0) ==
                                0) {
                            const std::string rootKey =
                                active.rootBindingIdentity
                                    .substr(active
                                                .rootBindingIdentity
                                                .find(':') +
                                            1);
                            if (rootKey != key) {
                                relation.extractionRoot =
                                    rootKey;
                            }
                        }
                    }
                }
            }
        } else if (const auto* call =
                       dynamic_cast<const CallExpr*>(element)) {
            const auto collectDepends =
                [&](const Expr* node) {
                    const Expr* root = node;
                    while (root) {
                        if (const auto* member =
                                dynamic_cast<
                                    const MemberExpr*>(
                                    root)) {
                            root = member->object.get();
                        } else if (
                            const auto* index =
                                dynamic_cast<
                                    const IndexExpr*>(root)) {
                            root = index->object.get();
                        } else if (
                            const auto* borrow =
                                dynamic_cast<
                                    const BorrowExpr*>(root)) {
                            root = borrow->target.get();
                        } else {
                            break;
                        }
                    }
                    if (const auto* rootIdent =
                            dynamic_cast<const IdentExpr*>(
                                root)) {
                        relation.depends.insert(
                            rootIdent->name);
                    }
                };
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                if (!resolveCallSignature(
                        call->callee.get())) {
                    relation.depends.insert(
                        calleeIdent->name);
                }
            } else {
                collectDepends(call->callee.get());
            }
            for (const auto& arg : call->args) {
                if (typeContainsFnDeep(
                        typeOfExpr(arg.get()))) {
                    collectDepends(arg.get());
                }
            }
        } else if (dynamic_cast<const MemberExpr*>(element) ||
                   dynamic_cast<const IndexExpr*>(element)) {
            const Expr* root = element;
            while (root) {
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            root)) {
                    root = member->object.get();
                } else if (const auto* index =
                               dynamic_cast<const IndexExpr*>(
                                   root)) {
                    root = index->object.get();
                } else {
                    break;
                }
            }
            if (const auto* rootIdent =
                    dynamic_cast<const IdentExpr*>(root)) {
                relation.extractionRoot = rootIdent->name;
                relation.depends.insert(rootIdent->name);
            } else {
                relation.unknown = true;
            }
        } else {
            relation.unknown = true;
        }
        relations.push_back(std::move(relation));
        names.push_back(std::move(name));
    }
    if (fnDeep < 2) {
        return true;
    }
    return tupleRelationsIndependent(relations, names);
}

bool OwnershipChecker::tupleValueProvenIndependent(
    const Expr* value) const {
    if (!value) {
        return false;
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(value)) {
        std::vector<Expr*> elements;
        for (const auto& element : tuple->elements) {
            elements.push_back(element.get());
        }
        return tupleElementsProvenIndependent(elements);
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(value)) {
        const auto stateIt = varStates.find(ident->name);
        return stateIt != varStates.end() &&
            stateIt->second.provenIndependentTuple;
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(value)) {
        return callReturnsProvenIndependentTuple(call);
    }
    const auto tailOf = [](const BlockStmt* block)
        -> const Expr* {
        if (!block || block->statements.empty()) {
            return nullptr;
        }
        const Stmt* last =
            block->statements.back().get();
        if (const auto* tail =
                dynamic_cast<const ExprStmt*>(last)) {
            return tail->expr.get();
        }
        if (const auto* ret =
                dynamic_cast<const ReturnStmt*>(last)) {
            return ret->value.get();
        }
        return nullptr;
    };
    if (const auto* ifExpr =
            dynamic_cast<const IfExpr*>(value)) {
        return tupleValueProvenIndependent(
                   tailOf(ifExpr->thenBlock.get())) &&
            tupleValueProvenIndependent(
                tailOf(ifExpr->elseBlock.get()));
    }
    if (const auto* pick =
            dynamic_cast<const PickExpr*>(value)) {
        if (pick->branches.empty()) {
            return false;
        }
        for (const PickBranch& branch : pick->branches) {
            if (!tupleValueProvenIndependent(
                    tailOf(branch.body.get()))) {
                return false;
            }
        }
        return true;
    }
    return false;
}


bool OwnershipChecker::tupleReturnBodyProvenIndependent(
    const std::vector<std::string>& params,
    const Expr* bodyExpr, const BlockStmt* bodyBlock,
    std::set<std::string>& visited) const {
    std::unordered_map<std::string, TupleElementRelation>
        relations;
    std::unordered_set<std::string> provenTuples;
    std::unordered_map<std::string, bool> closurePairs;
    for (const std::string& param : params) {
        TupleElementRelation relation;
        relation.isParameter = true;
        relation.depends.insert(param);
        relations[param] = relation;
    }
    bool sawReturn = false;
    bool allReturnsProven = true;

    const std::function<TupleElementRelation(const Expr*)>
        classify = [&](const Expr* node)
        -> TupleElementRelation {
        TupleElementRelation relation;
        if (!node) {
            relation.unknown = true;
            return relation;
        }
        if (const auto* literal =
                dynamic_cast<const ClosureExpr*>(node)) {
            for (const ClosureCapture& capture :
                 literal->captures) {
                relation.depends.insert(capture.name);
            }
            return relation;
        }
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(node)) {
            const auto found = relations.find(ident->name);
            if (found != relations.end()) {
                return found->second;
            }
            if (resolveCallSignature(node)) {
                return relation;
            }
            relation.unknown = true;
            return relation;
        }
        const auto rootNameOf =
            [](const Expr* place) -> std::string {
            const Expr* root = place;
            while (root) {
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(root)) {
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
                    break;
                }
            }
            const auto* rootIdent =
                dynamic_cast<const IdentExpr*>(root);
            return rootIdent ? rootIdent->name
                             : std::string{};
        };
        if (dynamic_cast<const MemberExpr*>(node) ||
            dynamic_cast<const IndexExpr*>(node)) {
            relation.extractionRoot = rootNameOf(node);
            if (relation.extractionRoot.empty()) {
                relation.unknown = true;
            } else {
                relation.depends.insert(
                    relation.extractionRoot);
            }
            return relation;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                if ((calleeIdent->name == "Some" ||
                     calleeIdent->name == "Ok") &&
                    call->args.size() == 1) {
                    return classify(call->args[0].get());
                }
                if (!resolveCallSignature(
                        call->callee.get())) {
                    relation.depends.insert(
                        calleeIdent->name);
                    const auto found =
                        relations.find(calleeIdent->name);
                    if (found != relations.end()) {
                        relation.depends.insert(
                            found->second.depends.begin(),
                            found->second.depends.end());
                    }
                }
            } else {
                const std::string root =
                    rootNameOf(call->callee.get());
                if (!root.empty()) {
                    relation.depends.insert(root);
                }
            }
            for (const auto& arg : call->args) {
                if (typeContainsFnDeep(
                        typeOfExpr(arg.get()))) {
                    const std::string root =
                        rootNameOf(arg.get());
                    if (!root.empty()) {
                        relation.depends.insert(root);
                    } else if (dynamic_cast<const CallExpr*>(
                                   arg.get())) {
                        const TupleElementRelation inner =
                            classify(arg.get());
                        relation.depends.insert(
                            inner.depends.begin(),
                            inner.depends.end());
                        relation.unknown =
                            relation.unknown ||
                            inner.unknown;
                    }
                }
            }
            return relation;
        }
        const auto tailOf = [](const BlockStmt* block)
            -> const Expr* {
            if (!block || block->statements.empty()) {
                return nullptr;
            }
            const Stmt* last =
                block->statements.back().get();
            if (const auto* tail =
                    dynamic_cast<const ExprStmt*>(last)) {
                return tail->expr.get();
            }
            if (const auto* ret =
                    dynamic_cast<const ReturnStmt*>(last)) {
                return ret->value.get();
            }
            return nullptr;
        };
        std::vector<const Expr*> tails;
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            tails.push_back(tailOf(ifExpr->thenBlock.get()));
            tails.push_back(tailOf(ifExpr->elseBlock.get()));
        } else if (const auto* pick =
                       dynamic_cast<const PickExpr*>(node)) {
            for (const PickBranch& branch : pick->branches) {
                tails.push_back(tailOf(branch.body.get()));
            }
        }
        if (!tails.empty()) {
            for (const Expr* tail : tails) {
                const TupleElementRelation branch =
                    classify(tail);
                relation.unknown =
                    relation.unknown || branch.unknown;
                relation.isParameter =
                    relation.isParameter ||
                    branch.isParameter;
                relation.depends.insert(
                    branch.depends.begin(),
                    branch.depends.end());
                if (relation.extractionRoot.empty()) {
                    relation.extractionRoot =
                        branch.extractionRoot;
                } else if (relation.extractionRoot !=
                           branch.extractionRoot) {
                    relation.depends.insert(
                        branch.extractionRoot);
                }
            }
            return relation;
        }
        relation.unknown = true;
        return relation;
    };

    const std::function<bool(const Expr*)> valueProven =
        [&](const Expr* node) -> bool {
        if (!node) {
            return false;
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(node)) {
            std::vector<TupleElementRelation> elementRelations;
            std::vector<std::string> names;
            size_t fnDeep = 0;
            for (const auto& element : tuple->elements) {
                const ResolvedType type =
                    typeOfExpr(element.get());
                if (!typeContainsFnDeep(type)) {
                    continue;
                }
                ++fnDeep;
                if (type.name != "Fn") {
                    return false;
                }
                elementRelations.push_back(
                    classify(element.get()));
                const auto* ident =
                    dynamic_cast<const IdentExpr*>(
                        element.get());
                names.push_back(ident ? ident->name
                                      : std::string{});
            }
            if (fnDeep < 2) {
                return true;
            }
            return tupleRelationsIndependent(
                elementRelations, names);
        }
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(node)) {
            return provenTuples.count(ident->name) != 0;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                const auto found =
                    closurePairs.find(calleeIdent->name);
                if (found != closurePairs.end()) {
                    return found->second;
                }
            }
            const FunctionSignature* signature =
                resolveCallSignature(call->callee.get());
            // The method signature is returned by value:
            // keep the optional alive in this scope, or
            // `signature` dangles past the if block
            // (stack-use-after-scope under ASan).
            std::optional<MethodSignature> methodSignature;
            if (!signature) {
                methodSignature =
                    resolveMethodSignature(call->callee.get());
                if (methodSignature.has_value()) {
                    signature = &methodSignature->function;
                }
            }
            if (!signature || signature->identity.empty() ||
                visited.count(signature->identity)) {
                return false;
            }
            if (signature->tupleReturnProvenIndependent) {
                return true;
            }
            const auto declIt =
                fnDeclsByIdentity.find(signature->identity);
            if (declIt == fnDeclsByIdentity.end() ||
                !declIt->second->body) {
                return false;
            }
            std::vector<std::string> declParams;
            for (const FnParam& param :
                 declIt->second->params) {
                declParams.push_back(param.name);
            }
            visited.insert(signature->identity);
            const bool proven =
                tupleReturnBodyProvenIndependent(
                    declParams, nullptr,
                    declIt->second->body.get(), visited);
            visited.erase(signature->identity);
            return proven;
        }
        const auto tailOf = [](const BlockStmt* block)
            -> const Expr* {
            if (!block || block->statements.empty()) {
                return nullptr;
            }
            const Stmt* last =
                block->statements.back().get();
            if (const auto* tail =
                    dynamic_cast<const ExprStmt*>(last)) {
                return tail->expr.get();
            }
            if (const auto* ret =
                    dynamic_cast<const ReturnStmt*>(last)) {
                return ret->value.get();
            }
            return nullptr;
        };
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            return valueProven(
                       tailOf(ifExpr->thenBlock.get())) &&
                valueProven(tailOf(ifExpr->elseBlock.get()));
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(node)) {
            if (pick->branches.empty()) {
                return false;
            }
            for (const PickBranch& branch : pick->branches) {
                if (!valueProven(tailOf(branch.body.get()))) {
                    return false;
                }
            }
            return true;
        }
        return false;
    };

    const auto recordBinding = [&](const std::string& name,
                                   const Expr* value) {
        if (name.empty() || name == "_") {
            return;
        }
        if (value && typeOfExpr(value).name == "Tuple") {
            if (valueProven(value)) {
                provenTuples.insert(name);
            } else {
                provenTuples.erase(name);
            }
        }
        if (value && typeOfExpr(value).name == "Fn") {
            TupleElementRelation relation = classify(value);
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(value)) {
                // A copy shares the source environment.
                relation.depends.insert(ident->name);
            }
            const auto existing = relations.find(name);
            if (existing != relations.end() &&
                existing->second.isParameter) {
                relation.isParameter = true;
            }
            relations[name] = std::move(relation);
            bool pairProven = false;
            if (const auto* literal =
                    dynamic_cast<const ClosureExpr*>(value)) {
                std::vector<std::string> closureParams;
                for (const ClosureParam& param :
                     literal->params) {
                    closureParams.push_back(param.name);
                }
                pairProven =
                    tupleReturnBodyProvenIndependent(
                        closureParams,
                        literal->bodyExpr.get(),
                        literal->bodyBlock.get(), visited);
            } else if (const auto* ident =
                           dynamic_cast<const IdentExpr*>(
                               value)) {
                const auto found =
                    closurePairs.find(ident->name);
                pairProven = found != closurePairs.end() &&
                    found->second;
            }
            const auto pairIt = closurePairs.find(name);
            closurePairs[name] =
                pairIt == closurePairs.end()
                    ? pairProven
                    : (pairIt->second && pairProven);
        }
    };

    struct Snapshot {
        std::unordered_map<std::string, TupleElementRelation>
            relations;
        std::unordered_set<std::string> provenTuples;
        std::unordered_map<std::string, bool> closurePairs;
    };
    const auto snapshot = [&]() {
        return Snapshot{relations, provenTuples,
                        closurePairs};
    };
    const auto restore = [&](const Snapshot& saved) {
        relations = saved.relations;
        provenTuples = saved.provenTuples;
        closurePairs = saved.closurePairs;
    };
    const auto mergeInto = [&](const Snapshot& branch) {
        for (const auto& [name, relation] :
             branch.relations) {
            TupleElementRelation& slot = relations[name];
            slot.unknown = slot.unknown || relation.unknown;
            slot.isParameter =
                slot.isParameter || relation.isParameter;
            slot.depends.insert(relation.depends.begin(),
                                relation.depends.end());
            if (slot.extractionRoot.empty()) {
                slot.extractionRoot = relation.extractionRoot;
            } else if (slot.extractionRoot !=
                       relation.extractionRoot) {
                slot.depends.insert(relation.extractionRoot);
            }
        }
        std::unordered_set<std::string> kept;
        for (const std::string& name : provenTuples) {
            if (branch.provenTuples.count(name)) {
                kept.insert(name);
            }
        }
        provenTuples = std::move(kept);
        for (const auto& [name, proven] :
             branch.closurePairs) {
            const auto found = closurePairs.find(name);
            closurePairs[name] =
                found == closurePairs.end()
                    ? proven
                    : (found->second && proven);
        }
    };

    const std::function<void(const BlockStmt*, bool)> walk =
        [&](const BlockStmt* block, bool tailIsReturn) {
            if (!block) {
                return;
            }
            for (size_t i = 0; i < block->statements.size();
                 ++i) {
                const Stmt* statement =
                    block->statements[i].get();
                const bool last =
                    i + 1 == block->statements.size();
                if (const auto* binding =
                        dynamic_cast<const BindingStmt*>(
                            statement)) {
                    if (binding->tuplePattern) {
                        const std::function<void(
                            const PickPattern*)>
                            markUnknown =
                                [&](const PickPattern* pattern) {
                                    if (!pattern) {
                                        return;
                                    }
                                    if (pattern->kind ==
                                        PickPatternKind::
                                            Binding) {
                                        TupleElementRelation
                                            relation;
                                        relation.unknown = true;
                                        relations[pattern->name] =
                                            relation;
                                        provenTuples.erase(
                                            pattern->name);
                                    }
                                    for (const auto& element :
                                         pattern->elements) {
                                        markUnknown(
                                            element.get());
                                    }
                                };
                        markUnknown(
                            binding->tuplePattern.get());
                    } else {
                        recordBinding(binding->name,
                                      binding->value.get());
                    }
                } else if (const auto* assign =
                               dynamic_cast<const AssignStmt*>(
                                   statement)) {
                    if (const auto* target =
                            dynamic_cast<const IdentExpr*>(
                                assign->target.get())) {
                        recordBinding(target->name,
                                      assign->value.get());
                    }
                } else if (const auto* tryStmt =
                               dynamic_cast<const TryStmt*>(
                                   statement)) {
                    TupleElementRelation relation;
                    relation.unknown = true;
                    relations[tryStmt->name] = relation;
                    provenTuples.erase(tryStmt->name);
                    const Snapshot base = snapshot();
                    walk(tryStmt->failBlock.get(), false);
                    const Snapshot branch = snapshot();
                    restore(base);
                    mergeInto(branch);
                } else if (const auto* ret =
                               dynamic_cast<const ReturnStmt*>(
                                   statement)) {
                    sawReturn = true;
                    allReturnsProven = allReturnsProven &&
                        valueProven(ret->value.get());
                } else if (const auto* exprStmt =
                               dynamic_cast<const ExprStmt*>(
                                   statement)) {
                    if (last && tailIsReturn) {
                        sawReturn = true;
                        allReturnsProven =
                            allReturnsProven &&
                            valueProven(exprStmt->expr.get());
                    }
                } else if (const auto* ifStmt =
                               dynamic_cast<const IfStmt*>(
                                   statement)) {
                    const Snapshot base = snapshot();
                    walk(ifStmt->thenBlock.get(),
                         last && tailIsReturn);
                    const Snapshot thenBranch = snapshot();
                    restore(base);
                    walk(ifStmt->elseBlock.get(),
                         last && tailIsReturn);
                    const Snapshot elseBranch = snapshot();
                    restore(base);
                    mergeInto(thenBranch);
                    mergeInto(elseBranch);
                } else if (const auto* pickStmt =
                               dynamic_cast<const PickStmt*>(
                                   statement)) {
                    const Snapshot base = snapshot();
                    std::vector<Snapshot> branches;
                    for (const PickBranch& branch :
                         pickStmt->branches) {
                        restore(base);
                        for (const std::string& name :
                             branch.bindings) {
                            TupleElementRelation relation;
                            relation.unknown = true;
                            relations[name] = relation;
                            provenTuples.erase(name);
                        }
                        walk(branch.body.get(),
                             last && tailIsReturn);
                        branches.push_back(snapshot());
                    }
                    restore(base);
                    for (const Snapshot& branch : branches) {
                        mergeInto(branch);
                    }
                } else if (const auto* loop =
                               dynamic_cast<const LoopStmt*>(
                                   statement)) {
                    const Snapshot base = snapshot();
                    walk(loop->body.get(), false);
                    const Snapshot branch = snapshot();
                    restore(base);
                    mergeInto(branch);
                } else if (const auto* scan =
                               dynamic_cast<const ScanStmt*>(
                                   statement)) {
                    const Snapshot base = snapshot();
                    TupleElementRelation relation;
                    relation.unknown = true;
                    relations[scan->itemName] = relation;
                    walk(scan->body.get(), false);
                    const Snapshot branch = snapshot();
                    restore(base);
                    mergeInto(branch);
                } else if (const auto* scoped =
                               dynamic_cast<const ScopeStmt*>(
                                   statement)) {
                    walk(scoped->body.get(),
                         last && tailIsReturn);
                } else if (const auto* blockStmt =
                               dynamic_cast<const BlockStmt*>(
                                   statement)) {
                    walk(blockStmt, last && tailIsReturn);
                } else if (const auto* raw =
                               dynamic_cast<const RawStmt*>(
                                   statement)) {
                    walk(raw->body.get(), false);
                }
            }
        };
    if (bodyExpr) {
        sawReturn = true;
        allReturnsProven = valueProven(bodyExpr);
    }
    walk(bodyBlock, true);
    return sawReturn && allReturnsProven;
}

bool OwnershipChecker::callReturnsProvenIndependentTuple(
    const CallExpr* call) const {
    if (!call) {
        return false;
    }
    if (const auto* calleeIdent =
            dynamic_cast<const IdentExpr*>(call->callee.get())) {
        const auto found =
            closurePairIndependentByName.find(
                calleeIdent->name);
        if (found != closurePairIndependentByName.end()) {
            return found->second;
        }
    }
    const FunctionSignature* signature =
        resolveCallSignature(call->callee.get());
    // Keep the by-value method signature alive in this
    // scope (see valueProven above): pointing into an
    // optional local to the if block dangles.
    std::optional<MethodSignature> methodSignature;
    if (!signature) {
        methodSignature =
            resolveMethodSignature(call->callee.get());
        if (methodSignature.has_value()) {
            signature = &methodSignature->function;
        }
    }
    if (!signature || signature->identity.empty() ||
        signature->externalInfo.has_value()) {
        return false;
    }
    if (signature->tupleReturnProvenIndependent) {
        // An imported maker whose exported signature
        // carries the body proof of independent
        // elements; a contract dispatch signature never
        // carries it.
        return true;
    }
    const auto declIt =
        fnDeclsByIdentity.find(signature->identity);
    if (declIt == fnDeclsByIdentity.end() ||
        !declIt->second->body) {
        return false;
    }
    std::vector<std::string> params;
    for (const FnParam& param : declIt->second->params) {
        params.push_back(param.name);
    }
    std::set<std::string> visited{signature->identity};
    return tupleReturnBodyProvenIndependent(
        params, nullptr, declIt->second->body.get(),
        visited);
}

void OwnershipChecker::recordClosurePairIndependent(
    const std::string& name, const Expr* value) {
    if (name.empty() || name == "_" || !value ||
        typeOfExpr(value).name != "Fn") {
        return;
    }
    bool proven = false;
    if (const auto* literal =
            dynamic_cast<const ClosureExpr*>(value)) {
        std::vector<std::string> params;
        for (const ClosureParam& param : literal->params) {
            params.push_back(param.name);
        }
        std::set<std::string> visited;
        proven = tupleReturnBodyProvenIndependent(
            params, literal->bodyExpr.get(),
            literal->bodyBlock.get(), visited);
    } else if (const auto* ident =
                   dynamic_cast<const IdentExpr*>(value)) {
        const auto found =
            closurePairIndependentByName.find(ident->name);
        proven = found != closurePairIndependentByName.end() &&
            found->second;
    }
    const auto existing =
        closurePairIndependentByName.find(name);
    closurePairIndependentByName[name] =
        existing == closurePairIndependentByName.end()
            ? proven
            : (existing->second && proven);
}

namespace {

// A plain Span value, possibly wrapped in the
// Maybe/Result a `try_span` derivation returns. A
// `ref mut Span` view already carries its proof in the
// type and is not this summary's subject.
bool isPlainSpanLikeType(const ResolvedType& type) {
    if (type.name == "Span" && !type.isView()) {
        return true;
    }
    return (type.name == "Maybe" ||
            type.name == "Result") &&
        !type.params.empty() &&
        type.params.front().name == "Span" &&
        !type.params.front().isView();
}

} // namespace

bool OwnershipChecker::spanReturnBodyProvenWritable(
    const std::vector<
        std::pair<std::string, std::string>>& params,
    const Expr* bodyExpr, const BlockStmt* bodyBlock,
    std::set<std::string>& visited) const {
    (void)visited;
    std::unordered_map<std::string, bool> writable;
    std::unordered_map<std::string, std::string>
        paramViewKinds;
    for (const auto& [param, viewKind] : params) {
        writable[param] = false;
        paramViewKinds[param] = viewKind;
    }
    bool sawReturn = false;
    bool allReturnsProven = true;

    // The proof walk, the value classifier, and the
    // expression scan are mutually recursive: a branch
    // expression anywhere (statement, binding value,
    // call argument, return value) may contain an
    // explicit `return` or an assignment that changes
    // what a later return yields, and every such path
    // must be classified, not only the tail shape.
    // (Integrasi41 audit: statement `if`/`pick` parse as
    // expression statements, so a walk that only
    // recursed into IfStmt/PickStmt never saw a shared
    // return or a shared assignment inside them, and a
    // contract implementation could promise a writable
    // Span while returning a shared derivation.)
    std::function<bool(const Expr*)> classify;
    std::function<void(const BlockStmt*, bool,
                       std::set<std::string>*)>
        walk;
    std::function<void(const Expr*)> scanExpr;

    struct Snapshot {
        std::unordered_map<std::string, bool> writable;
    };
    const auto snapshot = [&]() {
        return Snapshot{writable};
    };
    const auto restore = [&](const Snapshot& saved) {
        writable = saved.writable;
    };
    const auto mergeInto = [&](const Snapshot& branch) {
        for (const auto& [name, value] : branch.writable) {
            const auto found = writable.find(name);
            writable[name] =
                found != writable.end() && found->second &&
                value;
        }
    };
    // Merge exhaustive alternatives (both `if`
    // branches, every `pick` branch): a name is proven
    // afterwards exactly when every alternative leaves
    // it proven, even when it was unproven before and
    // each branch assigns a proven derivation.
    const auto mergeAlternatives =
        [&](const Snapshot& base,
            const std::vector<Snapshot>& branches) {
            std::set<std::string> names;
            for (const auto& [name, value] : base.writable) {
                (void)value;
                names.insert(name);
            }
            for (const Snapshot& branch : branches) {
                for (const auto& [name, value] :
                     branch.writable) {
                    (void)value;
                    names.insert(name);
                }
            }
            writable.clear();
            for (const std::string& name : names) {
                bool proven = !branches.empty();
                for (const Snapshot& branch : branches) {
                    const auto found =
                        branch.writable.find(name);
                    proven = proven &&
                        found != branch.writable.end() &&
                        found->second;
                }
                writable[name] = proven;
            }
        };
    // A binding declared inside a nested block shadows
    // any outer binding of the same name only for that
    // block: restore the outer proof state for every
    // name the block bound, while assignments to outer
    // bindings keep their (merged) effect.
    const auto restoreBound =
        [&](const Snapshot& base,
            const std::set<std::string>& bound) {
            for (const std::string& name : bound) {
                const auto found = base.writable.find(name);
                if (found == base.writable.end()) {
                    writable.erase(name);
                } else {
                    writable[name] = found->second;
                }
            }
        };

    classify = [&](const Expr* node) -> bool {
        if (!node) {
            return false;
        }
        // No plain-Span type gate here: a return value in
        // a branch carries type Never in sema's records,
        // and the derivation shape below is the proof.
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(node)) {
            const auto found = writable.find(ident->name);
            if (found != writable.end() && found->second) {
                return true;
            }
            // A `ref mut Span` parameter copied into the
            // plain return keeps its unique mutable
            // proof; a plain Span parameter does not.
            const ResolvedType type = typeOfExpr(node);
            return type.isView() &&
                type.viewKind == "ref mut";
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                if ((calleeIdent->name == "Some" ||
                     calleeIdent->name == "Ok") &&
                    call->args.size() == 1) {
                    return classify(call->args[0].get());
                }
            }
            const auto methodSignature =
                resolveMethodSignature(call->callee.get());
            if (methodSignature.has_value() &&
                methodSignature->isBuiltin &&
                (methodSignature->name == "span" ||
                 methodSignature->name == "try_span")) {
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                if (!member) {
                    return false;
                }
                const Expr* receiver =
                    member->object.get();
                // The derivation is writable exactly when
                // the receiver is the unique mutable view
                // of its owner: a `ref mut` place, a
                // proven writable Span (sub-span), or a
                // binding holding one. A shared `ref` or
                // an owned container's own Span is the
                // shared view and stays read-only.
                if (typeOfExpr(receiver).viewKind ==
                    "ref mut") {
                    return true;
                }
                const Expr* root = receiver;
                while (root) {
                    if (const auto* memberNode =
                            dynamic_cast<const MemberExpr*>(
                                root)) {
                        root = memberNode->object.get();
                    } else if (const auto* indexNode =
                                   dynamic_cast<
                                       const IndexExpr*>(
                                       root)) {
                        root = indexNode->object.get();
                    } else if (const auto* borrowNode =
                                   dynamic_cast<
                                       const BorrowExpr*>(
                                       root)) {
                        root = borrowNode->target.get();
                    } else {
                        break;
                    }
                }
                if (const auto* rootIdent =
                        dynamic_cast<const IdentExpr*>(
                            root)) {
                    const auto kind =
                        paramViewKinds.find(rootIdent->name);
                    if (kind != paramViewKinds.end() &&
                        kind->second == "ref mut") {
                        return true;
                    }
                }
                return classify(receiver);
            }
            return callReturnsProvenWritableSpan(call);
        }
        const auto tailOf = [](const BlockStmt* block)
            -> const Expr* {
            if (!block || block->statements.empty()) {
                return nullptr;
            }
            const Stmt* last =
                block->statements.back().get();
            if (const auto* tail =
                    dynamic_cast<const ExprStmt*>(last)) {
                return tail->expr.get();
            }
            if (const auto* ret =
                    dynamic_cast<const ReturnStmt*>(last)) {
                return ret->value.get();
            }
            return nullptr;
        };
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            // A branch may `return` before its tail; the
            // walk records every explicit return, and
            // the tail value is classified separately.
            bool proven = true;
            const Snapshot base = snapshot();
            std::vector<Snapshot> branches;
            std::set<std::string> bound;
            for (const BlockStmt* branch :
                 {ifExpr->thenBlock.get(),
                  ifExpr->elseBlock.get()}) {
                restore(base);
                walk(branch, false, &bound);
                proven = proven &&
                    classify(tailOf(branch));
                branches.push_back(snapshot());
            }
            restore(base);
            mergeAlternatives(base, branches);
            restoreBound(base, bound);
            return proven;
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(node)) {
            if (pick->branches.empty()) {
                return false;
            }
            // A payload binding of a proven writable
            // Maybe[Span] scrutinee holds that Span.
            const bool scrutineeWritable =
                classify(pick->value.get());
            bool proven = true;
            const Snapshot base = snapshot();
            std::vector<Snapshot> branches;
            std::set<std::string> bound;
            for (const PickBranch& branch : pick->branches) {
                restore(base);
                bound.insert(branch.bindings.begin(),
                             branch.bindings.end());
                for (const std::string& name :
                     branch.bindings) {
                    writable[name] = scrutineeWritable;
                }
                walk(branch.body.get(), false, &bound);
                proven = proven &&
                    classify(tailOf(branch.body.get()));
                branches.push_back(snapshot());
            }
            restore(base);
            mergeAlternatives(base, branches);
            restoreBound(base, bound);
            return proven;
        }
        return false;
    };

    const auto recordBinding =
        [&](const std::string& name, const Expr* value) {
            if (name.empty() || name == "_") {
                return;
            }
            writable[name] =
                value && classify(value);
        };

    walk = [&](const BlockStmt* block, bool tailIsReturn,
               std::set<std::string>* boundOut) {
        if (!block) {
            return;
        }
        const auto noteBound = [&](const std::string& name) {
            if (boundOut && !name.empty() && name != "_") {
                boundOut->insert(name);
            }
        };
        // Walk one conditional branch and merge its
        // assignment effects back (a name stays proven
        // only when it was proven before and the branch
        // keeps it proven), restoring shadowed names.
        const auto walkBranch =
            [&](const BlockStmt* branch, bool branchTail) {
                const Snapshot base = snapshot();
                std::set<std::string> bound;
                walk(branch, branchTail, &bound);
                const Snapshot after = snapshot();
                restore(base);
                mergeInto(after);
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            };
        // Exhaustive alternatives: merge with
        // mergeAlternatives so a both-branch proven
        // assignment proves the name afterwards.
        const auto walkAlternatives =
            [&](const BlockStmt* thenBlock,
                const BlockStmt* elseBlock, bool branchTail) {
                const Snapshot base = snapshot();
                std::vector<Snapshot> branches;
                std::set<std::string> bound;
                for (const BlockStmt* branch :
                     {thenBlock, elseBlock}) {
                    restore(base);
                    walk(branch, branchTail, &bound);
                    branches.push_back(snapshot());
                }
                restore(base);
                mergeAlternatives(base, branches);
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            };
        const auto walkPickAlternatives =
            [&](const std::vector<PickBranch>& pickBranches,
                bool scrutineeWritable, bool branchTail) {
                const Snapshot base = snapshot();
                std::vector<Snapshot> branches;
                std::set<std::string> bound;
                for (const PickBranch& branch :
                     pickBranches) {
                    restore(base);
                    bound.insert(branch.bindings.begin(),
                                 branch.bindings.end());
                    for (const std::string& name :
                         branch.bindings) {
                        writable[name] = scrutineeWritable;
                    }
                    walk(branch.body.get(), branchTail,
                         &bound);
                    branches.push_back(snapshot());
                }
                restore(base);
                if (!branches.empty()) {
                    mergeAlternatives(base, branches);
                }
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            };
        for (size_t i = 0; i < block->statements.size();
             ++i) {
            const Stmt* statement =
                block->statements[i].get();
            const bool last =
                i + 1 == block->statements.size();
            if (const auto* binding =
                    dynamic_cast<const BindingStmt*>(
                        statement)) {
                scanExpr(binding->value.get());
                if (binding->tuplePattern) {
                    const std::function<void(
                        const PickPattern*)>
                        markUnknown =
                            [&](const PickPattern* pattern) {
                                if (!pattern) {
                                    return;
                                }
                                if (pattern->kind ==
                                    PickPatternKind::
                                        Binding) {
                                    writable[pattern->name] =
                                        false;
                                    noteBound(pattern->name);
                                }
                                for (const auto& element :
                                     pattern->elements) {
                                    markUnknown(
                                        element.get());
                                }
                            };
                    markUnknown(
                        binding->tuplePattern.get());
                } else {
                    noteBound(binding->name);
                    recordBinding(binding->name,
                                  binding->value.get());
                }
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(
                               statement)) {
                scanExpr(assign->value.get());
                if (const auto* target =
                        dynamic_cast<const IdentExpr*>(
                            assign->target.get())) {
                    recordBinding(target->name,
                                  assign->value.get());
                }
            } else if (const auto* tryStmt =
                           dynamic_cast<const TryStmt*>(
                               statement)) {
                scanExpr(tryStmt->expr.get());
                noteBound(tryStmt->name);
                writable[tryStmt->name] =
                    tryStmt->expr &&
                    classify(tryStmt->expr.get());
                walkBranch(tryStmt->failBlock.get(), false);
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(
                               statement)) {
                scanExpr(ret->value.get());
                sawReturn = true;
                allReturnsProven = allReturnsProven &&
                    classify(ret->value.get());
            } else if (const auto* exprStmt =
                           dynamic_cast<const ExprStmt*>(
                               statement)) {
                // Statement `if`/`pick` arrive here as
                // branch expressions: their explicit
                // returns and assignments are proof
                // paths exactly like IfStmt/PickStmt.
                if (const auto* ifExpr =
                        dynamic_cast<const IfExpr*>(
                            exprStmt->expr.get())) {
                    scanExpr(ifExpr->condition.get());
                    walkAlternatives(ifExpr->thenBlock.get(),
                                     ifExpr->elseBlock.get(),
                                     last && tailIsReturn);
                } else if (const auto* pickExpr =
                               dynamic_cast<const PickExpr*>(
                                   exprStmt->expr.get())) {
                    scanExpr(pickExpr->value.get());
                    const bool scrutineeWritable =
                        pickExpr->value &&
                        classify(pickExpr->value.get());
                    walkPickAlternatives(
                        pickExpr->branches,
                        scrutineeWritable,
                        last && tailIsReturn);
                } else {
                    scanExpr(exprStmt->expr.get());
                    if (last && tailIsReturn) {
                        sawReturn = true;
                        allReturnsProven =
                            allReturnsProven &&
                            classify(exprStmt->expr.get());
                    }
                }
            } else if (const auto* ifStmt =
                           dynamic_cast<const IfStmt*>(
                               statement)) {
                scanExpr(ifStmt->condition.get());
                walkAlternatives(ifStmt->thenBlock.get(),
                                 ifStmt->elseBlock.get(),
                                 last && tailIsReturn);
            } else if (const auto* pickStmt =
                           dynamic_cast<const PickStmt*>(
                               statement)) {
                scanExpr(pickStmt->value.get());
                const bool scrutineeWritable =
                    pickStmt->value &&
                    classify(pickStmt->value.get());
                walkPickAlternatives(pickStmt->branches,
                                     scrutineeWritable,
                                     last && tailIsReturn);
            } else if (const auto* loop =
                           dynamic_cast<const LoopStmt*>(
                               statement)) {
                scanExpr(loop->condition.get());
                walkBranch(loop->body.get(), false);
            } else if (const auto* scan =
                           dynamic_cast<const ScanStmt*>(
                               statement)) {
                scanExpr(scan->iterable.get());
                const Snapshot base = snapshot();
                std::set<std::string> bound;
                bound.insert(scan->itemName);
                if (!scan->indexName.empty()) {
                    bound.insert(scan->indexName);
                }
                writable[scan->itemName] = false;
                if (!scan->indexName.empty()) {
                    writable[scan->indexName] = false;
                }
                walk(scan->body.get(), false, &bound);
                const Snapshot after = snapshot();
                restore(base);
                mergeInto(after);
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            } else if (const auto* scoped =
                           dynamic_cast<const ScopeStmt*>(
                               statement)) {
                // Assignments to outer bindings persist;
                // bindings declared in the scope shadow
                // only inside it.
                const Snapshot base = snapshot();
                std::set<std::string> bound;
                walk(scoped->body.get(),
                     last && tailIsReturn, &bound);
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            } else if (const auto* blockStmt =
                           dynamic_cast<const BlockStmt*>(
                               statement)) {
                const Snapshot base = snapshot();
                std::set<std::string> bound;
                walk(blockStmt, last && tailIsReturn,
                     &bound);
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            } else if (const auto* raw =
                           dynamic_cast<const RawStmt*>(
                               statement)) {
                walkBranch(raw->body.get(), false);
            }
        }
    };
    // Scan an expression for branch blocks that may
    // `return` or assign before the expression yields
    // its value (a return inside a call argument or a
    // condition is still a return path of this
    // function). Closure bodies are a later call, not
    // this function's return paths, and are not scanned.
    scanExpr = [&](const Expr* node) {
        if (!node) {
            return;
        }
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            scanExpr(ifExpr->condition.get());
            const Snapshot base = snapshot();
            std::vector<Snapshot> branches;
            std::set<std::string> bound;
            for (const BlockStmt* branch :
                 {ifExpr->thenBlock.get(),
                  ifExpr->elseBlock.get()}) {
                restore(base);
                walk(branch, false, &bound);
                branches.push_back(snapshot());
            }
            restore(base);
            mergeAlternatives(base, branches);
            restoreBound(base, bound);
            return;
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(node)) {
            scanExpr(pick->value.get());
            const Snapshot base = snapshot();
            std::vector<Snapshot> branches;
            std::set<std::string> bound;
            for (const PickBranch& branch : pick->branches) {
                restore(base);
                bound.insert(branch.bindings.begin(),
                             branch.bindings.end());
                for (const std::string& name :
                     branch.bindings) {
                    writable[name] = false;
                }
                walk(branch.body.get(), false, &bound);
                branches.push_back(snapshot());
            }
            restore(base);
            if (!branches.empty()) {
                mergeAlternatives(base, branches);
            }
            restoreBound(base, bound);
            return;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            scanExpr(call->callee.get());
            for (const auto& arg : call->args) {
                scanExpr(arg.get());
            }
            return;
        }
        if (const auto* binary =
                dynamic_cast<const BinaryExpr*>(node)) {
            scanExpr(binary->left.get());
            scanExpr(binary->right.get());
            return;
        }
        if (const auto* unary =
                dynamic_cast<const UnaryExpr*>(node)) {
            scanExpr(unary->operand.get());
            return;
        }
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(node)) {
            scanExpr(member->object.get());
            return;
        }
        if (const auto* index =
                dynamic_cast<const IndexExpr*>(node)) {
            scanExpr(index->object.get());
            scanExpr(index->index.get());
            return;
        }
        if (const auto* borrow =
                dynamic_cast<const BorrowExpr*>(node)) {
            scanExpr(borrow->target.get());
            return;
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(node)) {
            for (const auto& element : tuple->elements) {
                scanExpr(element.get());
            }
            return;
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(node)) {
            for (const auto& element : array->elements) {
                scanExpr(element.get());
            }
            return;
        }
        if (const auto* shapeInit =
                dynamic_cast<const ShapeInitExpr*>(node)) {
            for (const auto& field : shapeInit->fields) {
                scanExpr(field.value.get());
            }
            return;
        }
        if (const auto* fstring =
                dynamic_cast<const FStringExpr*>(node)) {
            for (const auto& part : fstring->parts) {
                scanExpr(part.expr.get());
            }
            return;
        }
    };
    if (bodyExpr) {
        scanExpr(bodyExpr);
        sawReturn = true;
        allReturnsProven = classify(bodyExpr) &&
            allReturnsProven;
    }
    walk(bodyBlock, true, nullptr);
    return sawReturn && allReturnsProven;
}

bool OwnershipChecker::callReturnsProvenWritableSpan(
    const CallExpr* call) const {
    if (!call) {
        return false;
    }
    // No result-type gate: a forwarding return in a
    // branch carries type Never; the callee signature's
    // declared return type is checked below instead.
    if (const auto* calleeIdent =
            dynamic_cast<const IdentExpr*>(
                call->callee.get())) {
        const auto found =
            closureWritableSpanByName.find(
                calleeIdent->name);
        if (found != closureWritableSpanByName.end()) {
            return found->second;
        }
    }
    if (const auto* literal =
            dynamic_cast<const ClosureExpr*>(
                call->callee.get())) {
        std::vector<std::pair<std::string, std::string>>
            params;
        for (const ClosureParam& param : literal->params) {
            params.push_back(
                {param.name,
                 param.type ? param.type->viewKind
                            : std::string{}});
        }
        std::set<std::string> visited;
        return spanReturnBodyProvenWritable(
            params, literal->bodyExpr.get(),
            literal->bodyBlock.get(), visited);
    }
    const FunctionSignature* signature =
        resolveCallSignature(call->callee.get());
    std::optional<MethodSignature> methodSignature;
    if (!signature) {
        methodSignature =
            resolveMethodSignature(call->callee.get());
        if (methodSignature.has_value()) {
            signature = &methodSignature->function;
        }
    }
    if (!signature ||
        !isPlainSpanLikeType(signature->returnType)) {
        return false;
    }
    if (signature->viewReturnProvenWritableSpan) {
        // An imported declaration's exported body proof,
        // or a contract dispatch spelled
        // `-> ref mut Span[T]` (2026-12-27, option A):
        // the generic-bound signature has no defining
        // identity or body here, and the spelling is
        // exactly the proof every implementation is
        // checked against. A plain contract dispatch
        // keeps the flag false and stays read-only.
        return true;
    }
    if (signature->identity.empty()) {
        return false;
    }
    if (signature->externalInfo.has_value()) {
        return false;
    }
    if (writableSpanIdentities.count(
            signature->identity)) {
        return true;
    }
    const auto declIt =
        fnDeclsByIdentity.find(signature->identity);
    if (declIt == fnDeclsByIdentity.end() ||
        !declIt->second->body) {
        return false;
    }
    if (!writableSpanAnalysisStack
             .insert(signature->identity)
             .second) {
        return false;
    }
    std::vector<std::pair<std::string, std::string>>
        params;
    for (const FnParam& param : declIt->second->params) {
        params.push_back(
            {param.name,
             param.type ? param.type->viewKind
                        : std::string{}});
    }
    std::set<std::string> visited;
    const bool proven = spanReturnBodyProvenWritable(
        params, nullptr, declIt->second->body.get(),
        visited);
    writableSpanAnalysisStack.erase(signature->identity);
    return proven;
}

void OwnershipChecker::computeWritableSpanIdentities() {
    writableSpanIdentities.clear();
    std::vector<std::string> candidates;
    for (const auto& [identity, decl] :
         fnDeclsByIdentity) {
        if (!decl || !decl->body) {
            continue;
        }
        const FunctionSignature* signature =
            semantic
                ? semantic->lookupFunctionSignature(decl)
                : nullptr;
        if (!signature ||
            !isPlainSpanLikeType(signature->returnType)) {
            continue;
        }
        candidates.push_back(identity);
        writableSpanIdentities.insert(identity);
    }
    // Greatest fixpoint: start optimistic so recursive
    // forwarding (`return view_of(fs, depth - 1)`)
    // proves by induction on the base case, then drop
    // every candidate whose body derivation fails
    // until stable. A candidate that only ever recurses
    // never produces a Span, so keeping it is harmless;
    // a shared-source base case removes itself and then
    // everything forwarding to it.
    bool changed = true;
    while (changed) {
        changed = false;
        for (const std::string& identity : candidates) {
            if (!writableSpanIdentities.count(identity)) {
                continue;
            }
            const FnDecl* decl =
                fnDeclsByIdentity.at(identity);
            std::vector<std::pair<std::string, std::string>>
                params;
            for (const FnParam& param : decl->params) {
                params.push_back(
                    {param.name,
                     param.type ? param.type->viewKind
                                : std::string{}});
            }
            std::set<std::string> visited;
            writableSpanAnalysisStack.insert(identity);
            const bool proven =
                spanReturnBodyProvenWritable(
                    params, nullptr, decl->body.get(),
                    visited);
            writableSpanAnalysisStack.erase(identity);
            if (!proven) {
                writableSpanIdentities.erase(identity);
                changed = true;
            }
        }
    }
    // Contract obligation (2026-12-27, option A): an
    // implementation of a method spelled
    // `-> ref mut Span[T]` must prove the derivation
    // on every return path -- a shared source, a plain
    // Span parameter, a local owner, or one mixed
    // branch is not the unique `ref mut` derivation
    // the contract promises its callers, so the
    // implementation is rejected here instead of
    // silently downgrading dispatch to read-only.
    for (const std::string& identity : candidates) {
        if (writableSpanIdentities.count(identity)) {
            continue;
        }
        const FnDecl* decl = fnDeclsByIdentity.at(identity);
        const FunctionSignature* signature =
            semantic ? semantic->lookupFunctionSignature(decl)
                     : nullptr;
        if (!signature || !signature->contractRefMutSpanReturn) {
            continue;
        }
        reportError(
            spanOr(decl->nameSpan, decl->span),
            "Implementation of contract '" +
                signature->contractName + "' method '" +
                decl->name +
                "' does not prove the `ref mut Span` "
                "derivation the contract promises: every "
                "return path must derive the Span from a "
                "unique `ref mut` source, and a shared "
                "source, a plain `Span` parameter, a "
                "local owner, or one mixed branch does "
                "not. Hint: take the receiver (or the "
                "source parameter) as `ref mut` and "
                "return its `span()` / `span(a, b)` "
                "derivation (or the `Some` of "
                "`try_span(a, b)`) on every "
                "path -- forwarding a proven writable "
                "Span is fine -- or change the contract "
                "method to return the plain `Span[T]`, "
                "which callers may only read.",
            "CAT0109");
    }
}

void OwnershipChecker::recordClosureWritableSpan(
    const std::string& name, const Expr* value) {
    if (name.empty() || name == "_" || !value ||
        typeOfExpr(value).name != "Fn") {
        return;
    }
    bool proven = false;
    if (const auto* literal =
            dynamic_cast<const ClosureExpr*>(value)) {
        std::vector<std::pair<std::string, std::string>>
            params;
        for (const ClosureParam& param : literal->params) {
            params.push_back(
                {param.name,
                 param.type ? param.type->viewKind
                            : std::string{}});
        }
        std::set<std::string> visited;
        proven = spanReturnBodyProvenWritable(
            params, literal->bodyExpr.get(),
            literal->bodyBlock.get(), visited);
    } else if (const auto* ident =
                   dynamic_cast<const IdentExpr*>(value)) {
        const auto found =
            closureWritableSpanByName.find(ident->name);
        proven = found != closureWritableSpanByName.end() &&
            found->second;
    }
    const auto existing =
        closureWritableSpanByName.find(name);
    closureWritableSpanByName[name] =
        existing == closureWritableSpanByName.end()
            ? proven
            : (existing->second && proven);
}

bool OwnershipChecker::exprProvenWritableSpan(
    const Expr* expr) const {
    if (!expr ||
        (!isPlainSpanLikeType(typeOfExpr(expr)) &&
         typeOfExpr(expr).name != "Never")) {
        return false;
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(expr)) {
        const auto found = varStates.find(ident->name);
        if (found != varStates.end() &&
            found->second.provenWritableSpan) {
            return true;
        }
        const ResolvedType type = typeOfExpr(expr);
        return type.isView() &&
            type.viewKind == "ref mut";
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        if (const auto* calleeIdent =
                dynamic_cast<const IdentExpr*>(
                    call->callee.get())) {
            if ((calleeIdent->name == "Some" ||
                 calleeIdent->name == "Ok") &&
                call->args.size() == 1) {
                return exprProvenWritableSpan(
                    call->args[0].get());
            }
        }
        const auto methodSignature =
            resolveMethodSignature(call->callee.get());
        if (methodSignature.has_value() &&
            methodSignature->isBuiltin &&
            (methodSignature->name == "span" ||
             methodSignature->name == "try_span")) {
            const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            if (!member) {
                return false;
            }
            const Expr* receiver = member->object.get();
            return typeOfExpr(receiver).viewKind ==
                    "ref mut" ||
                exprProvenWritableSpan(receiver);
        }
        return callReturnsProvenWritableSpan(call);
    }
    const auto tailOf = [](const BlockStmt* block)
        -> const Expr* {
        if (!block || block->statements.empty()) {
            return nullptr;
        }
        const Stmt* last =
            block->statements.back().get();
        if (const auto* tail =
                dynamic_cast<const ExprStmt*>(last)) {
            return tail->expr.get();
        }
        if (const auto* ret =
                dynamic_cast<const ReturnStmt*>(last)) {
            return ret->value.get();
        }
        return nullptr;
    };
    if (const auto* ifExpr =
            dynamic_cast<const IfExpr*>(expr)) {
        return exprProvenWritableSpan(
                   tailOf(ifExpr->thenBlock.get())) &&
            exprProvenWritableSpan(
                tailOf(ifExpr->elseBlock.get()));
    }
    if (const auto* pick =
            dynamic_cast<const PickExpr*>(expr)) {
        if (pick->branches.empty()) {
            return false;
        }
        for (const PickBranch& branch : pick->branches) {
            if (!exprProvenWritableSpan(
                    tailOf(branch.body.get()))) {
                return false;
            }
        }
        return true;
    }
    return false;
}

void OwnershipChecker::rejectFnExtractionTransfer(
    const Expr* expr, const Expr* object) {
    if (fnExtractionTransferDepth <= 0 || !expr || !object) {
        return;
    }
    const ResolvedType objectType = typeOfExpr(object);
    if (objectType.name == "Fn" ||
        !typeContainsFnDeep(objectType)) {
        return;
    }
    // Only a named aggregate place owns the environment
    // beside the extracted copy; a temporary aggregate
    // transferred whole with the extraction is the
    // caller's value, not a separation.
    const Expr* root = object;
    while (root) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(root)) {
            root = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(root)) {
            root = index->object.get();
        } else {
            break;
        }
    }
    const auto* rootIdent =
        dynamic_cast<const IdentExpr*>(root);
    if (!rootIdent) {
        return;
    }
    // Extracting through a borrowed receiver/parameter
    // (`return self.f`) is the ratified copy-out form:
    // the aggregate owner is the caller, whose guard
    // tracks the copy. A local owned aggregate is the
    // separation that drops the environment here, as is
    // a maker/result tuple parameter whose elements may
    // borrow each other's environment.
    size_t fnElements = 0;
    if (objectType.name == "Tuple") {
        for (const ResolvedType& param : objectType.params) {
            if (typeContainsFnDeep(param)) {
                ++fnElements;
            }
        }
    }
    const auto rootIt = varStates.find(rootIdent->name);
    const bool borrowedRoot =
        rootIt != varStates.end() &&
        (rootIt->second.isParameter ||
         rootIt->second.type->isView());
    if (borrowedRoot && fnElements < 2) {
        return;
    }
    reportError(
        expr,
        "Cannot transfer a closure extracted from its "
        "aggregate: the copy shares the environment the "
        "aggregate owns, so consuming the copy could drop "
        "that environment while the aggregate is still "
        "alive. Hint: call the closure through the "
        "aggregate, or move the whole aggregate.");
}

void OwnershipChecker::stampAggregateEnvGuard(
    const std::string& name, const std::string& key,
    const ResolvedType& type) {
    if (key.empty() || type.name == "Fn" || type.isView() ||
        isBorrowCarrierType(type) ||
        !typeContainsFnDeep(type)) {
        // A view/carrier binding (Span[fn], ref Vec[fn])
        // owns no environment beside the extracted copy;
        // its authorizing token already guards the owner.
        return;
    }
    auto stateIt = varStates.find(name);
    if (stateIt == varStates.end()) {
        return;
    }
    size_t fnElements = 0;
    if (type.name == "Tuple") {
        for (const ResolvedType& param : type.params) {
            if (typeContainsFnDeep(param)) {
                ++fnElements;
            }
        }
    }
    const auto stamp = [&](const std::string& root) {
        for (const BorrowToken& active :
             stateIt->second.activeBorrows) {
            if (active.carrierBindingKey == key &&
                active.rootBindingIdentity == root) {
                return;
            }
        }
        BorrowToken token;
        token.rootName = name;
        token.viewKind = "ref";
        token.rootBindingIdentity = root;
        token.borrowId = nextBorrowId++;
        token.carrierBindingKey = key;
        stateIt->second.activeBorrows.push_back(
            std::move(token));
    };
    stamp("envguard:" + key);
    if (fnElements >= 2) {
        stamp("aggregate:" + key);
    }
}

std::vector<std::tuple<std::string, std::string,
                       std::string>>
OwnershipChecker::successorUltimatePlaces(
    const IdentExpr* rootIdent) const {
    if (!rootIdent) {
        return {};
    }
    const auto rootIt = varStates.find(rootIdent->name);
    if (rootIt == varStates.end()) {
        return {};
    }
    const TrackedVar& rootState = rootIt->second;
    if (!rootState.type->isView() &&
        !isBorrowCarrierType(rootState.type)) {
        // An owned place root adopts the guard itself; a
        // parameter root has no local key to release on.
        if (rootState.isParameter ||
            rootState.backendBindingKey.empty()) {
            return {};
        }
        return {{rootState.backendBindingKey, rootIdent->name,
                 std::string{}}};
    }
    if (rootState.backendBindingKey.empty()) {
        return {};
    }
    // A `ref mut` alias successor (`val r = ref mut fs;
    // stash(f, r)`, `r.push(f)`, `r[0] = f`): the stored
    // closure lives in the aliased container, not in the
    // alias, so the guard must tag the ultimate owned
    // root(s) and end at their last use -- tagging the
    // alias released the guard at the store while the
    // container could still call the closure after the
    // source changed, which is why the alias successor
    // stayed escaping (sound, not exact). Resolve through
    // the alias's active `ref mut` tokens: a direct
    // borrow names its root, a branch alias names both
    // containers, an alias of an alias recurses through
    // the intermediate view. Capture-guard clones tagged
    // with the alias are shared `ref` tokens on ultimate
    // owners and never name the successor place; a
    // `ref mut` guard clone on a closure container is
    // indistinguishable from an authorizing token and
    // only adds a conservative extra root. Any possible
    // target that is a parameter, a static, or unknown
    // poisons the whole successor: the caller may call
    // the stored closure after this frame changes the
    // source.
    std::vector<std::tuple<std::string, std::string,
                           std::string>>
        roots;
    std::unordered_set<std::string> visitedKeys;
    // Each work item carries the claim place path
    // inside the carrier place, so an alias of an
    // alias composes (`v` over `bag.fs`, then a store
    // at `v[]` lands at `.fs[]` of `bag`).
    std::vector<std::pair<std::string, std::string>>
        worklist{{rootState.backendBindingKey, std::string{}}};
    bool poisoned = false;
    bool sawTarget = false;
    while (!worklist.empty() && !poisoned) {
        const auto [carrierKey, innerPath] = worklist.back();
        worklist.pop_back();
        if (!visitedKeys.insert(carrierKey + "\x1f" + innerPath)
                 .second) {
            continue;
        }
        // The alias binding's own lexical token plus every
        // active token tagged with its key (branch joins
        // keep both branch tokens active).
        // The carrier binding's own lexical token names
        // its ultimate place even when its kind is
        // `ref`: a writable Span binding and a Map
        // `get_mut` payload both carry a shared-kind
        // token over the ultimate container (their
        // writability is proven separately), and
        // skipping it left the store guard/claim on
        // the carrier binding that dies with its
        // branch (integrasi43 audit). Active-token
        // candidates stay `ref mut` only: shared
        // capture-guard clones tagged with the carrier
        // name captured owners, not the successor
        // place.
        std::vector<std::pair<BorrowToken, bool>> candidates;
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey == carrierKey &&
                state.lexicalBorrow.has_value()) {
                candidates.emplace_back(*state.lexicalBorrow,
                                        true);
            }
            for (const BorrowToken& active :
                 state.activeBorrows) {
                if (active.carrierBindingKey == carrierKey &&
                    active.viewKind == "ref mut") {
                    candidates.emplace_back(active, false);
                }
            }
        }
        for (const auto& [token, lexical] : candidates) {
            if (token.viewKind != "ref mut" && !lexical) {
                continue;
            }
            if (token.rootBindingIdentity.rfind(
                    "static:", 0) == 0) {
                poisoned = true;
                break;
            }
            const TrackedVar* targetState = nullptr;
            std::string targetName;
            for (const auto& [name, state] : varStates) {
                if (state.bindingIdentity ==
                    token.rootBindingIdentity) {
                    targetState = &state;
                    targetName = name;
                    break;
                }
            }
            if (!targetState) {
                poisoned = true;
                break;
            }
            sawTarget = true;
            if (targetState->isParameter ||
                targetState->backendBindingKey.empty()) {
                poisoned = true;
                break;
            }
            std::string placePath;
            for (const std::string& segment :
                 token.accessPath) {
                placePath +=
                    segment == "[]" ? "[]" : "." + segment;
            }
            placePath += innerPath;
            if (targetState->type->isView() ||
                isBorrowCarrierType(targetState->type)) {
                worklist.emplace_back(
                    targetState->backendBindingKey, placePath);
                continue;
            }
            if (!typeContainsFnDeep(targetState->type) &&
                !targetState->type->isGeneric) {
                // A guard clone on an owner that cannot
                // hold the stored closure, not the
                // successor place.
                continue;
            }
            const std::tuple<std::string, std::string,
                             std::string>
                root{targetState->backendBindingKey, targetName,
                     placePath};
            if (std::find(roots.begin(), roots.end(), root) ==
                roots.end()) {
                roots.push_back(root);
            }
        }
    }
    if (poisoned || !sawTarget) {
        return {};
    }
    return roots;
}

std::vector<std::pair<std::string, std::string>>
OwnershipChecker::successorUltimateRoots(
    const IdentExpr* rootIdent) const {
    std::vector<std::pair<std::string, std::string>> roots;
    for (const auto& [key, name, path] :
         successorUltimatePlaces(rootIdent)) {
        (void)path;
        const std::pair<std::string, std::string> root{key,
                                                       name};
        if (std::find(roots.begin(), roots.end(), root) ==
            roots.end()) {
            roots.push_back(root);
        }
    }
    return roots;
}

std::unordered_set<size_t>
OwnershipChecker::carrierTokenIds(
    const std::string& carrierKey) const {
    std::unordered_set<size_t> ids;
    for (const auto& [name, state] : varStates) {
        (void)name;
        for (const BorrowToken& active :
             state.activeBorrows) {
            if (active.carrierBindingKey == carrierKey) {
                ids.insert(active.borrowId);
            }
        }
    }
    return ids;
}

void OwnershipChecker::tagSelfGuardSlot(
    const std::string& rootName,
    const std::string& rootKey,
    const std::vector<std::string>& slot,
    const std::unordered_set<size_t>& beforeIds) {
    if (slot.empty() || rootKey.empty()) {
        return;
    }
    const auto rootIt = varStates.find(rootName);
    if (rootIt == varStates.end() ||
        rootIt->second.backendBindingKey != rootKey) {
        return;
    }
    const auto pathsOverlap =
        [](const std::vector<std::string>& left,
           const std::vector<std::string>& right) {
            const size_t common =
                std::min(left.size(), right.size());
            for (size_t i = 0; i < common; ++i) {
                if (left[i] != right[i]) {
                    return false;
                }
            }
            return true;
        };
    rootIt->second.activeBorrows.updateIf(
        [&](const BorrowToken& active) {
            return active.carrierBindingKey == rootKey &&
                !beforeIds.count(active.borrowId) &&
                active.viewKind == "ref" &&
                active.rootBindingIdentity ==
                    rootIt->second.bindingIdentity &&
                !active.accessPath.empty() &&
                !pathsOverlap(active.accessPath, slot) &&
                !active.heldClaimGuard &&
                !active.reservedPlace;
        },
        [&](BorrowToken& active) {
            active.selfGuard = true;
            hasSelfGuardTokens = true;
            active.carrierAccessPath = slot;
        });
}

void OwnershipChecker::duplicateClosureCaptureTokens(
    const Expr* source, const std::string& carrierKey,
    const std::string& carrierName) {
    if (!source || carrierKey.empty()) {
        return;
    }
    // Every closure binding mentioned in the source expression
    // may be the value the new binding holds (a plain copy, a
    // call that returns its closure argument, a branch that
    // yields it), so the new binding adopts a clone of each
    // one's capture tokens and guards the owners until its own
    // last use.
    std::unordered_set<std::string> sourceKeys;
    const std::function<void(const Expr*)> collect =
        [&](const Expr* node) {
            if (!node) {
                return;
            }
            if (const auto* ident = dynamic_cast<const IdentExpr*>(node)) {
                if (!ident->backendBindingKey.empty() &&
                    ident->backendBindingKey != carrierKey &&
                    typeContainsFnDeep(typeOfExpr(node))) {
                    sourceKeys.insert(ident->backendBindingKey);
                }
                return;
            }
            if (const auto* call = dynamic_cast<const CallExpr*>(node)) {
                collect(call->callee.get());
                for (const auto& arg : call->args) {
                    collect(arg.get());
                }
            } else if (const auto* member =
                           dynamic_cast<const MemberExpr*>(node)) {
                collect(member->object.get());
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(node)) {
                collect(index->object.get());
                collect(index->index.get());
            } else if (const auto* tuple =
                           dynamic_cast<const TupleExpr*>(node)) {
                for (const auto& element : tuple->elements) {
                    collect(element.get());
                }
            } else if (const auto* array =
                           dynamic_cast<const ArrayExpr*>(node)) {
                for (const auto& element : array->elements) {
                    collect(element.get());
                }
            } else if (const auto* shape =
                           dynamic_cast<const ShapeInitExpr*>(node)) {
                for (const auto& field : shape->fields) {
                    collect(field.value.get());
                }
            } else if (const auto* binary =
                           dynamic_cast<const BinaryExpr*>(node)) {
                collect(binary->left.get());
                collect(binary->right.get());
            } else if (const auto* unary =
                           dynamic_cast<const UnaryExpr*>(node)) {
                collect(unary->operand.get());
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(node)) {
                collect(borrow->target.get());
            } else if (const auto* ifExpr =
                           dynamic_cast<const IfExpr*>(node)) {
                collect(ifExpr->condition.get());
                for (const BlockStmt* block :
                     {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
                    if (!block) {
                        continue;
                    }
                    for (const auto& statement : block->statements) {
                        if (const auto* exprStmt =
                                dynamic_cast<const ExprStmt*>(statement.get())) {
                            collect(exprStmt->expr.get());
                        }
                    }
                }
            } else if (const auto* pick =
                           dynamic_cast<const PickExpr*>(node)) {
                collect(pick->value.get());
                for (const PickBranch& branch : pick->branches) {
                    if (!branch.body) {
                        continue;
                    }
                    for (const auto& statement : branch.body->statements) {
                        if (const auto* exprStmt =
                                dynamic_cast<const ExprStmt*>(statement.get())) {
                            collect(exprStmt->expr.get());
                        }
                    }
                }
            }
            // A closure literal's body mentions are captures of
            // the new closure, not the value being copied; its
            // own capture tokens arrive through the pending
            // frames instead.
        };
    collect(source);
    if (sourceKeys.empty()) {
        return;
    }
    // The source carrier's own lexical token is not a capture
    // guard: cloning it onto the adopting binding duplicates
    // the exclusive borrow itself (`var view = r.span()` over
    // `r: ref mut Vec[fn]` cloned r's `ref mut fs` token onto
    // `view`, where it conflicted with the Span token derived
    // from that same borrow -- writable Span[fn] could not be
    // created at all, while Span[String] never adopted). The
    // adopting carrier acquires its own token for the value it
    // holds; only the capture guards tagged with the source
    // carrier clone across.
    std::unordered_set<size_t> lexicalTokenIds;
    // A view carrier (`r: ref mut Vec[fn]`, a writable
    // `Span[fn]`) also carries a tagged copy of its own
    // authorizing borrow at the same place and kind as its
    // lexical token, under a different id. Cloning that copy
    // onto the adopting binding (`var view = r.span()`,
    // `var view2 = view`) duplicates the exclusive borrow and
    // the store through the new view then conflicts with the
    // clone, which no exemption names. The adopting carrier
    // acquires its own authorizing token; only capture guards
    // (shared clones on ultimate owners) travel. A closure
    // binding is not a view: its lexical token may be the
    // only guard (direct owner capture), so it still clones.
    std::unordered_set<std::string> viewAuthorizingPlaces;
    for (const auto& [name, state] : varStates) {
        (void)name;
        if (sourceKeys.count(state.backendBindingKey) &&
            state.lexicalBorrow.has_value() &&
            state.lexicalBorrow->borrowId != 0) {
            lexicalTokenIds.insert(state.lexicalBorrow->borrowId);
            if (state.type->isView()) {
                std::string place =
                    state.lexicalBorrow->rootBindingIdentity + "|" +
                    state.lexicalBorrow->viewKind;
                for (const std::string& step :
                     state.lexicalBorrow->accessPath) {
                    place += "/" + step;
                }
                viewAuthorizingPlaces.insert(place);
            }
        }
    }
    const auto isViewAuthorizingToken = [&](const BorrowToken& active) {
        std::string place =
            active.rootBindingIdentity + "|" + active.viewKind;
        for (const std::string& step : active.accessPath) {
            place += "/" + step;
        }
        return viewAuthorizingPlaces.count(place) != 0;
    };
    // A whole-root move into a named binding
    // (`var h2 = h`) transfers a self-store guard with
    // the aggregate: the stored closure now borrows a
    // sibling inside `h2`, so the clone's root retargets
    // to the new binding (slot and guarded path keep
    // their spelling) instead of staying on the
    // moved-from root, where mutating `h2.xs` before
    // calling `h2.fs[0]()` conflicted with nothing and
    // read a stale buffer (integrasi47 audit). An
    // extraction source (`h.fs[0]`, a call result) is
    // not a whole-root move and keeps the old root.
    const auto* wholeRoot =
        dynamic_cast<const IdentExpr*>(source);
    std::vector<BorrowToken> retargeted;
    for (auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        std::vector<BorrowToken> clones;
        for (const BorrowToken& active : ownerState.activeBorrows) {
            if (sourceKeys.count(active.carrierBindingKey) &&
                active.carrierBindingKey != carrierKey &&
                !lexicalTokenIds.count(active.borrowId) &&
                !isViewAuthorizingToken(active) &&
                !(dynamic_cast<const CallExpr*>(source) &&
                  (active.rootBindingIdentity.rfind(
                       "envguard:", 0) == 0 ||
                   active.rootBindingIdentity.rfind(
                       "aggregate:", 0) == 0))) {
                // A call result derived from an aggregate
                // (`handlers.span()`) does not extract a
                // closure copy from it; cloning the
                // envguard stamp onto the result kept the
                // owner's span guard alive past its last
                // use. Extraction/destructure sources
                // (member/index/ident) still clone it.
                BorrowToken clone = active;
                clone.borrowId = nextBorrowId++;
                clone.carrierBindingKey = carrierKey;
                if (std::find(clone.reborrowAncestorIds.begin(),
                              clone.reborrowAncestorIds.end(),
                              active.borrowId) ==
                    clone.reborrowAncestorIds.end()) {
                    clone.reborrowAncestorIds.push_back(active.borrowId);
                }
                if (wholeRoot && !carrierName.empty() &&
                    carrierName != wholeRoot->name &&
                    active.selfGuard &&
                    active.rootName == wholeRoot->name &&
                    active.carrierBindingKey ==
                        wholeRoot->backendBindingKey) {
                    clone.rootName = carrierName;
                    retargeted.push_back(std::move(clone));
                    continue;
                }
                clones.push_back(clone);
            }
        }
        for (BorrowToken& clone : clones) {
            ownerState.activeBorrows.push_back(std::move(clone));
        }
    }
    if (!retargeted.empty()) {
        hasSelfGuardTokens = true;
        const auto carrierIt = varStates.find(carrierName);
        if (carrierIt != varStates.end() &&
            carrierIt->second.backendBindingKey.str() ==
                carrierKey) {
            for (BorrowToken& token : retargeted) {
                token.rootBindingIdentity =
                    carrierIt->second.bindingIdentity;
                carrierIt->second.activeBorrows.push_back(
                    std::move(token));
            }
        } else {
            // The receiving binding is not defined yet
            // (a binding statement adopts before it
            // defines): defineTrackedVar stamps the
            // identity and acquires the guard there.
            auto& pending =
                pendingSelfGuardTokens[carrierKey];
            for (BorrowToken& token : retargeted) {
                pending.push_back(std::move(token));
            }
        }
    }
    // Orphaned guards (a move-capture carrier parameter with
    // no source token to clone) travel with a copy exactly
    // like active tokens: copying the closure into a binding
    // that then returns or stores it must not launder the
    // escape the original binding would have reported.
    {
        std::vector<std::pair<BorrowToken, size_t>> clones;
        for (const auto& [orphan, ownerDepth] :
             orphanedCaptureTokens) {
            if (sourceKeys.count(orphan.carrierBindingKey) &&
                !lexicalTokenIds.count(orphan.borrowId) &&
                !isViewAuthorizingToken(orphan)) {
                BorrowToken clone = orphan;
                clone.borrowId = nextBorrowId++;
                clone.carrierBindingKey = carrierKey;
                if (std::find(clone.reborrowAncestorIds.begin(),
                              clone.reborrowAncestorIds.end(),
                              orphan.borrowId) ==
                    clone.reborrowAncestorIds.end()) {
                    clone.reborrowAncestorIds.push_back(
                        orphan.borrowId);
                }
                clones.emplace_back(std::move(clone), ownerDepth);
            }
        }
        for (auto& clone : clones) {
            orphanedCaptureTokens.push_back(std::move(clone));
        }
    }
}

void OwnershipChecker::adoptClosureValue(
    const Expr* source, const std::string& carrierKey,
    size_t frameDepth, const std::string& carrierName) {
    // The nested claim summary travels with the value
    // into this binding (and its field places), so a
    // later call through any of them stamps the root.
    recordClaimSummary(carrierKey, carrierName,
                       claimSummaryOf(source));
    // A view carrier source (`r.span()` over a `Vec[fn]`, a
    // `ref Vec[fn]` alias) still adopts a clone of the
    // container's capture guards below: its own borrow
    // token guards the container place, not the ultimate
    // owners the stored closures capture, so without the
    // clone the container's guard could only stay lexical
    // (mutating the source after the alias's last call was
    // a false reject, while a Span alias released through
    // its candidate tokens). duplicateClosureCaptureTokens
    // excludes the source carrier's lexical token and any
    // view-authorizing token at the same place, so the
    // clone never duplicates the borrow the alias
    // reborrows; only capture guards on ultimate owners
    // travel, tagged with this binding so they end at its
    // last use.
    if (!carrierKey.empty()) {
        // Record the static Pool claims this binding's call
        // results are proven to carry, or poison the key
        // when the incoming closure's return provenance is
        // unknown: a later call must never stamp a guessed
        // root. Proven sets union across paths (the binding
        // may hold either closure), unknown never downgrades.
        const auto claims = closureReturnStaticClaims(source);
        if (!claims.has_value()) {
            closureReturnClaimUnknownKeys.insert(carrierKey);
            closureReturnClaimsByKey.erase(carrierKey);
        } else if (!closureReturnClaimUnknownKeys.contains(
                       carrierKey)) {
            auto& recorded = closureReturnClaimsByKey[carrierKey];
            for (const BorrowToken& token : *claims) {
                bool present = false;
                for (const BorrowToken& existing : recorded) {
                    present = present ||
                        existing.rootBindingIdentity ==
                            token.rootBindingIdentity;
                }
                if (!present) {
                    recorded.push_back(token);
                }
            }
        }
        const ClosureEnvKnowledge incoming =
            closureEnvKnowledgeOf(source);
        const auto existing =
            closureEnvKnowledgeByKey.find(carrierKey);
        if (existing == closureEnvKnowledgeByKey.end()) {
            closureEnvKnowledgeByKey[carrierKey] = incoming;
        } else if (existing->second ==
                       ClosureEnvKnowledge::ProvenNoEnv &&
                   incoming != ClosureEnvKnowledge::ProvenNoEnv) {
            existing->second = incoming;
        }
        // ProvenEnvMay/Unknown never downgrade: another path
        // may still hold the owned environment.
    }
    // Clone first, remembering which token ids are the clones,
    // then kill every older token tagged with this carrier.
    std::unordered_set<size_t> before;
    for (const auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        for (const BorrowToken& active : ownerState.activeBorrows) {
            if (active.carrierBindingKey == carrierKey) {
                before.insert(active.borrowId);
            }
        }
    }
    for (const auto& [orphan, ownerDepth] :
         orphanedCaptureTokens) {
        (void)ownerDepth;
        if (orphan.carrierBindingKey == carrierKey) {
            before.insert(orphan.borrowId);
        }
    }
    duplicateClosureCaptureTokens(source, carrierKey,
                                  carrierName);
    const bool selfSource = [&] {
        // `f = stash(f)`: the value may be the carrier's own
        // closure, whose captures must stay guarded.
        bool found = false;
        const std::function<void(const Expr*)> scan =
            [&](const Expr* node) {
                if (!node || found) {
                    return;
                }
                if (const auto* ident =
                        dynamic_cast<const IdentExpr*>(node)) {
                    found = ident->backendBindingKey == carrierKey;
                    return;
                }
                if (const auto* call = dynamic_cast<const CallExpr*>(node)) {
                    scan(call->callee.get());
                    for (const auto& arg : call->args) {
                        scan(arg.get());
                    }
                } else if (const auto* member =
                               dynamic_cast<const MemberExpr*>(node)) {
                    scan(member->object.get());
                } else if (const auto* index =
                               dynamic_cast<const IndexExpr*>(node)) {
                    scan(index->object.get());
                    scan(index->index.get());
                } else if (const auto* tuple =
                               dynamic_cast<const TupleExpr*>(node)) {
                    for (const auto& element : tuple->elements) {
                        scan(element.get());
                    }
                } else if (const auto* array =
                               dynamic_cast<const ArrayExpr*>(node)) {
                    for (const auto& element : array->elements) {
                        scan(element.get());
                    }
                }
            };
        scan(source);
        return found;
    }();
    if (!selfSource) {
        std::vector<BorrowToken> ending;
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            for (const BorrowToken& active : ownerState.activeBorrows) {
                if (active.carrierBindingKey == carrierKey &&
                    before.count(active.borrowId)) {
                    ending.push_back(active);
                }
            }
        }
        for (const auto& [orphan, ownerDepth] :
             orphanedCaptureTokens) {
            (void)ownerDepth;
            if (orphan.carrierBindingKey == carrierKey &&
                before.count(orphan.borrowId)) {
                ending.push_back(orphan);
            }
        }
        noteCaptureTokensEnded(ending);
        for (auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            auto& borrows = ownerState.activeBorrows;
            borrows.eraseIf([&](const BorrowToken& active) {
                        return active.carrierBindingKey == carrierKey &&
                               before.count(active.borrowId);
                    });
        }
        orphanedCaptureTokens.erase(
            std::remove_if(
                orphanedCaptureTokens.begin(),
                orphanedCaptureTokens.end(),
                [&](const std::pair<BorrowToken, size_t>& orphan) {
                    return orphan.first.carrierBindingKey ==
                               carrierKey &&
                           before.count(orphan.first.borrowId);
                }),
            orphanedCaptureTokens.end());
    }
    // Tag the pending capture clones before acquiring
    // candidate provenance below: a move capture of a
    // `ref mut` carrier (`cell` from `pool.try_get_mut`)
    // already guards the ultimate owner exclusively under
    // this carrier, and the candidate set names that same
    // owner shared through the capture's lexical token.
    // Acquiring the shared candidate as a sibling of the
    // exclusive clone conflicted with the very guard the
    // closure holds; tagged first, the candidate dedup in
    // acquireCarrierCandidateTokens sees the stronger
    // guard already in place and skips the duplicate.
    tagPendingClosureCaptures(carrierKey, frameDepth);
    if (source && !carrierKey.empty() &&
        !dynamic_cast<const IdentExpr*>(source) &&
        typeContainsFnDeep(typeOfExpr(source))) {
        // A value produced by a call/projection/aggregate
        // carries implicit provenance from its source
        // inputs: acquire exactly the proven candidate
        // owners, tagged with this carrier, so mutating,
        // moving, or dropping a source while the carrier
        // lives conflicts and last use releases it.
        acquireCarrierCandidateTokens(
            const_cast<Expr*>(source), typeOfExpr(source),
            carrierKey, source, 0, false);
    }
    // Maker/result aggregate transfer: the derived guard
    // cloned onto this aggregate rooted at the maker
    // element now roots at the aggregate itself, so the
    // pair cannot be separated afterwards and the guard
    // ends at the aggregate's last use.
    if (!pendingAggregateTransferTokens.empty() &&
        !carrierKey.empty()) {
        std::unordered_set<std::string> transferredRoots;
        for (const BorrowToken& token :
             pendingAggregateTransferTokens) {
            transferredRoots.insert(token.rootBindingIdentity);
        }
        bool retargeted = false;
        for (auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            ownerState.activeBorrows.updateIf(
                [&](const BorrowToken& active) {
                    return active.carrierBindingKey ==
                               carrierKey &&
                           transferredRoots.count(
                               active.rootBindingIdentity) != 0;
                },
                [&](BorrowToken& active) {
                    active.rootName = carrierName;
                    active.rootBindingIdentity =
                        "aggregate:" + carrierKey;
                    active.accessPath.clear();
                    retargeted = true;
                });
        }
        if (retargeted) {
            pendingAggregateTransferTokens.erase(
                std::remove_if(
                    pendingAggregateTransferTokens.begin(),
                    pendingAggregateTransferTokens.end(),
                    [&](const BorrowToken& token) {
                        return transferredRoots.count(
                                   token.rootBindingIdentity) &&
                               token.carrierBindingKey !=
                                   carrierKey;
                    }),
                pendingAggregateTransferTokens.end());
        }
    }
    // Self-referential maker result: the value's stored
    // closure may borrow a place inside the value itself
    // (summary viewReturnSelfPaths, composed through
    // aggregate literals). Guard those paths of the
    // receiving binding, so mutating the sibling before
    // the stored closure's last call conflicts exactly as
    // a direct install in this frame does.
    if (source && !carrierKey.empty() &&
        !carrierName.empty()) {
        std::set<std::vector<std::string>> selfPaths;
        const std::function<void(const Expr*,
                                 std::vector<std::string>)>
            collect = [&](const Expr* node,
                          std::vector<std::string> prefix) {
                if (!node) {
                    return;
                }
                if (const auto* call =
                        dynamic_cast<const CallExpr*>(node)) {
                    if (const FunctionSignature* signature =
                            resolveCallSignature(
                                call->callee.get())) {
                        for (const auto& path :
                             signature->viewReturnSelfPaths) {
                            std::vector<std::string> full =
                                prefix;
                            full.insert(full.end(),
                                        path.begin(),
                                        path.end());
                            selfPaths.insert(
                                std::move(full));
                        }
                    }
                    return;
                }
                if (const auto* shape =
                        dynamic_cast<const ShapeInitExpr*>(
                            node)) {
                    for (const auto& field : shape->fields) {
                        std::vector<std::string> next =
                            prefix;
                        next.push_back(field.name);
                        collect(field.value.get(),
                                std::move(next));
                    }
                    return;
                }
                if (const auto* tuple =
                        dynamic_cast<const TupleExpr*>(node)) {
                    for (size_t i = 0;
                         i < tuple->elements.size(); ++i) {
                        std::vector<std::string> next =
                            prefix;
                        next.push_back(std::to_string(i));
                        collect(tuple->elements[i].get(),
                                std::move(next));
                    }
                    return;
                }
                if (const auto* array =
                        dynamic_cast<const ArrayExpr*>(node)) {
                    std::vector<std::string> next = prefix;
                    next.push_back("[]");
                    for (const auto& element :
                         array->elements) {
                        collect(element.get(), next);
                    }
                    return;
                }
            };
        collect(source, {});
        if (!selfPaths.empty()) {
            const auto stateIt = varStates.find(carrierName);
            if (stateIt != varStates.end() &&
                stateIt->second.backendBindingKey.str() ==
                    carrierKey) {
                for (const auto& path : selfPaths) {
                    BorrowToken token;
                    token.rootName = carrierName;
                    token.accessPath = path;
                    token.viewKind = "ref";
                    token.rootBindingIdentity =
                        stateIt->second.bindingIdentity;
                    token.borrowId = nextBorrowId++;
                    token.carrierBindingKey = carrierKey;
                    token.selfGuard = true;
                    hasSelfGuardTokens = true;
                    acquireBorrowToken(token, source);
                }
            } else {
                pendingSelfGuardPaths[carrierKey].insert(
                    selfPaths.begin(), selfPaths.end());
            }
        }
    }
}

void OwnershipChecker::noteCaptureTokensEnded(
    const std::vector<BorrowToken>& tokens) {
    for (const BorrowToken& token : tokens) {
        for (const size_t ancestor : token.reborrowAncestorIds) {
            endedCaptureSourceIds.insert(ancestor);
        }
    }
}

void OwnershipChecker::releaseTransientBorrowCaptures(
    size_t frameDepth) {
    std::unordered_set<size_t> borrowIds;
    for (size_t frame = frameDepth;
         frame < pendingClosureCaptureFrames.size(); ++frame) {
        // A move-capture carrier closure consumed by this
        // call drops its environment here exactly like a
        // borrow closure: the caller (finishTransient) has
        // already proven the callee cannot keep it and the
        // result carries no borrow/Fn, so its guard ends.
        for (const size_t borrowId :
             pendingClosureCaptureFrames[frame].borrowIds) {
            borrowIds.insert(borrowId);
        }
    }
    if (borrowIds.empty()) {
        return;
    }
    // A token a binding/container already adopted (tagged
    // with its carrier key) is not transient: the adopting
    // carrier may call the closure after this call, so only
    // still-untagged capture tokens end here.
    std::vector<BorrowToken> ending;
    for (const auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        for (const BorrowToken& active : ownerState.activeBorrows) {
            if (borrowIds.count(active.borrowId) &&
                active.carrierBindingKey.empty()) {
                ending.push_back(active);
            }
        }
    }
    for (const auto& [orphan, ownerDepth] :
         orphanedCaptureTokens) {
        (void)ownerDepth;
        if (borrowIds.count(orphan.borrowId) &&
            orphan.carrierBindingKey.empty()) {
            ending.push_back(orphan);
        }
    }
    noteCaptureTokensEnded(ending);
    std::unordered_set<size_t> endingIds;
    for (const BorrowToken& token : ending) {
        endingIds.insert(token.borrowId);
    }
    for (auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        auto& borrows = ownerState.activeBorrows;
        borrows.eraseIf([&](const BorrowToken& active) {
                    return endingIds.count(active.borrowId) != 0;
                });
    }
    orphanedCaptureTokens.erase(
        std::remove_if(
            orphanedCaptureTokens.begin(), orphanedCaptureTokens.end(),
            [&](const std::pair<BorrowToken, size_t>& orphan) {
                return endingIds.count(orphan.first.borrowId) != 0;
            }),
        orphanedCaptureTokens.end());
}

void OwnershipChecker::releaseClosureCaptureTokens(
    const std::string& carrierKey) {
    if (carrierKey.empty()) {
        return;
    }
    {
        std::vector<BorrowToken> ending;
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            for (const BorrowToken& active : ownerState.activeBorrows) {
                if (active.carrierBindingKey == carrierKey) {
                    ending.push_back(active);
                }
            }
        }
        for (const auto& [orphan, ownerDepth] :
             orphanedCaptureTokens) {
            (void)ownerDepth;
            if (orphan.carrierBindingKey == carrierKey) {
                ending.push_back(orphan);
            }
        }
        noteCaptureTokensEnded(ending);
    }
    for (auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        auto& borrows = ownerState.activeBorrows;
        borrows.eraseIf([&](const BorrowToken& active) {
                               return active.carrierBindingKey == carrierKey;
                           });
    }
    orphanedCaptureTokens.erase(
        std::remove_if(
            orphanedCaptureTokens.begin(), orphanedCaptureTokens.end(),
            [&](const std::pair<BorrowToken, size_t>& orphan) {
                return orphan.first.carrierBindingKey == carrierKey;
            }),
        orphanedCaptureTokens.end());
}

bool OwnershipChecker::typeContainsFnDeep(
    const SharedResolvedType& type) const {
    if (const auto cached = type.cachedFnDeep()) {
        return *cached;
    }
    const bool result =
        typeContainsFnDeep(static_cast<const ResolvedType&>(
            type));
    type.setCachedFnDeep(result);
    return result;
}

bool OwnershipChecker::typeContainsFnDeep(const ResolvedType& type) const {
    // Shallowest depth each distinct type was explored at. The
    // visited check must run before the parameter walk: a nested
    // generic (`Wrap[Wrap[...]]`, `Pair[Pair[...]]`) reaches the
    // same subterm through both its type argument and the
    // substituted field, so checking after the parameters
    // re-walked the whole subtree per level (2^depth). A revisit
    // at a greater or equal depth has no more expansion budget
    // than the first exploration, so it contributes nothing; a
    // shallower revisit re-explores with its larger budget.
    std::unordered_map<std::string, int> visiting;
    // Growing generic recursion (`choice C[T] { node(Vec[C[Vec[T]]]) }`)
    // unfolds to a new instantiation at every level, so the visited
    // set alone never closes it. Bound nominal expansion depth like
    // the payload validators do; an `fn` fixed in the definition is
    // seen in the first expansions, and one arriving through a type
    // argument is seen by the parameter walk above the bound.
    const std::function<bool(const ResolvedType&, int)> contains =
        [&](const ResolvedType& candidate, int depth) -> bool {
        if (candidate.name == "Fn") {
            return true;
        }
        const std::string key = candidate.describeQualified();
        const auto seen = visiting.find(key);
        if (seen != visiting.end() && seen->second <= depth) {
            return false;
        }
        visiting[key] = depth;
        for (const ResolvedType& param : candidate.params) {
            if (contains(param, depth)) {
                return true;
            }
        }
        if (depth >= 128 || !semantic) {
            return false;
        }
        if (const ShapeInfo* shape = semantic->lookupShapeForType(candidate)) {
            const auto bindings =
                buildTypeBindings(shape->typeParams, candidate.params);
            for (const auto& [fieldName, fieldType] : shape->fields) {
                (void)fieldName;
                if (contains(substituteType(fieldType, bindings), depth + 1)) {
                    return true;
                }
            }
        }
        if (const ChoiceInfo* choice =
                semantic->lookupChoiceForType(candidate)) {
            const auto bindings =
                buildTypeBindings(choice->typeParams, candidate.params);
            for (const auto& [tag, variant] : choice->variants) {
                (void)tag;
                for (const ResolvedType& payload : variant.payloadTypes) {
                    if (contains(substituteType(payload, bindings), depth + 1)) {
                        return true;
                    }
                }
            }
        }
        return false;
    };
    return contains(type, 0);
}

bool OwnershipChecker::typeMayCarryClaim(
    const ResolvedType& type) const {
    if (type.isGeneric || typeContainsFnDeep(type)) {
        return true;
    }
    for (const ResolvedType& param : type.params) {
        if (typeMayCarryClaim(param)) {
            return true;
        }
    }
    return false;
}

bool OwnershipChecker::tokenRootIsParameterOrStatic(
    const BorrowToken& token) const {
    // A capture taken from a binding derived from a parameter
    // (a pick payload `cell` of `Maybe[ref String]`, a local
    // carrier of a parameter view) carries the parameter's
    // implicit provenance: follow the root binding's own
    // borrow tokens to their roots.
    std::unordered_set<std::string> visited;
    std::vector<BorrowToken> work{token};
    while (!work.empty()) {
        const BorrowToken current = work.back();
        work.pop_back();
        if (current.rootBindingIdentity.rfind("static:", 0) ==
            0) {
            return true;
        }
        if (!visited.insert(current.rootBindingIdentity)
                 .second) {
            continue;
        }
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.bindingIdentity !=
                current.rootBindingIdentity) {
                continue;
            }
            if (state.isParameter) {
                return true;
            }
            if (state.lexicalBorrow.has_value()) {
                work.push_back(*state.lexicalBorrow);
            }
            for (const BorrowToken& active :
                 state.activeBorrows) {
                if (active.rootBindingIdentity !=
                    current.rootBindingIdentity) {
                    work.push_back(active);
                }
            }
        }
    }
    return false;
}

std::string OwnershipChecker::ownerConflictMessage(
    std::string_view ownerName, const BorrowToken& token,
    std::string_view action) const {
    const auto guardsClosure = [&](const BorrowToken& t) {
        if (t.carrierBindingKey.empty() ||
            t.rootBindingIdentity.rfind("envguard:", 0) == 0 ||
            t.rootBindingIdentity.rfind("aggregate:", 0) == 0) {
            return false;
        }
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey ==
                    t.carrierBindingKey &&
                typeContainsFnDeep(state.type) &&
                state.type->name != "Span" &&
                state.type->name != "Str" &&
                state.type->viewKind.empty()) {
                return true;
            }
        }
        return false;
    };
    bool closureGuard = guardsClosure(token);
    if (!closureGuard) {
        const auto ownerIt = varStates.find(
            std::string(ownerName));
        if (ownerIt != varStates.end()) {
            for (const BorrowToken& active :
                 ownerIt->second.activeBorrows) {
                closureGuard =
                    closureGuard || guardsClosure(active);
            }
        }
    }
    if (closureGuard) {
        return "Cannot change `" + std::string(ownerName) +
            "` while a closure that borrows it is still "
            "alive. Hint: finish using the closure first, "
            "or capture the owning value itself instead of "
            "a view of it.";
    }
    return ownerMutationConflictMessage(ownerName, token,
                                        action);
}

std::string OwnershipChecker::pathConflictMessage(
    std::string_view target, const BorrowToken& token) const {
    if (!token.carrierBindingKey.empty() &&
        token.rootBindingIdentity.rfind("envguard:", 0) != 0 &&
        token.rootBindingIdentity.rfind("aggregate:", 0) != 0) {
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey ==
                    token.carrierBindingKey &&
                typeContainsFnDeep(state.type) &&
                state.type->name != "Span" &&
                state.type->name != "Str" &&
                state.type->viewKind.empty()) {
                return "Cannot change `" +
                    std::string(target) +
                    "` while a closure that borrows it is "
                    "still alive. Hint: finish using the "
                    "closure first, or capture the owning "
                    "value itself instead of a view of it.";
            }
        }
    }
    return pathMutationConflictMessage(target, token);
}

void OwnershipChecker::checkClosureCarrierScope(
    const AstNode* node, const std::string& carrierKey,
    size_t targetDepth, const std::string& targetName,
    bool targetEscapesFrame) {
    if (carrierKey.empty()) {
        return;
    }
    std::unordered_set<std::string> reportedOwners;
    const auto reportIfEscapes = [&](const BorrowToken& active,
                                     size_t ownerDepth) {
        if (tokenRootIsParameterOrStatic(active)) {
            // Implicit provenance from a parameter source:
            // the caller guards the owner while the target
            // lives, wherever in this frame it is stored.
            return;
        }
        if (targetEscapesFrame &&
            [&] {
                for (const auto& [name, state] :
                     varStates) {
                    (void)name;
                    for (const BorrowToken& other :
                         state.activeBorrows) {
                        if (other.storedElementGuard &&
                            other.rootName == targetName) {
                            return true;
                        }
                    }
                }
                return false;
            }()) {
            // A proven sibling transfer into a parameter
            // container (`makers.push(m)` while `f` may
            // borrow `m`): the guard retargeted to the
            // container and the store-effect summary
            // forwards it to the caller, who freezes the
            // source while the container lives. The
            // element's environment travels with the
            // container, so this is not an escape past a
            // dying owner (integrasi47 audit: keying
            // `ref mut` parameters made this store adopt
            // and scope-check a guard it previously
            // skipped).
            return;
        }
        const bool frameEscape = targetEscapesFrame;
        // The capture binding can be nested deeper than the
        // token's owner root (a pick pattern binding a stored
        // Map/Pool value): the capture dies with that binding
        // even when the owner and the target container share
        // the outer scope, so measure the deeper of the two.
        size_t effectiveDepth = ownerDepth;
        std::string effectiveName = active.rootName;
        if (!active.captureSourceBindingIdentity.empty()) {
            if (const auto sourcePosition = findBindingPosition(
                    active.captureSourceBindingIdentity);
                sourcePosition.has_value() &&
                sourcePosition->first > effectiveDepth) {
                effectiveDepth = sourcePosition->first;
                effectiveName = active.captureSourceName;
            }
        }
        if (active.carrierBindingKey != carrierKey ||
            (!frameEscape && effectiveDepth <= targetDepth) ||
            !reportedOwners.insert(effectiveName).second) {
            return;
        }
        if (active.moveCarrierCapture) {
            reportError(
                node,
                "This closure escapes its owner: it holds a view "
                "of `" +
                    effectiveName +
                    "` (a `move` capture copies the view, not the "
                    "owner), so `" +
                    targetName + "` may still be called after `" +
                    effectiveName +
                    "` is gone. Hint: keep the closure inside the "
                    "block where `" +
                    effectiveName +
                    "` lives, or capture the owning value itself "
                    "with `move` instead of a view of it.");
            return;
        }
        reportError(
            node,
            "This borrow-capture closure escapes its owner: `" +
                targetName + "` may still be called after `" +
                effectiveName +
                "` is gone. Hint: keep the closure inside the "
                "block where `" +
                effectiveName +
                "` lives, or capture the owning value with "
                "`move` instead of a view of it.");
    };
    for (const auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        for (const BorrowToken& active : ownerState.activeBorrows) {
            const auto ownerPosition =
                findBindingPosition(active.rootBindingIdentity);
            if (ownerPosition.has_value()) {
                reportIfEscapes(active, ownerPosition->first);
            }
        }
    }
    // Owners already out of scope (branch-local captures whose
    // container flowed out of the branch) keep their recorded
    // depth.
    for (const auto& [orphan, ownerDepth] : orphanedCaptureTokens) {
        reportIfEscapes(orphan, ownerDepth);
    }
}

void OwnershipChecker::checkReturnClosureEscape(
    const AstNode* node, const Expr* value, size_t frameDepth) {
    if (!value || !typeContainsFnDeep(typeOfExpr(value))) {
        return;
    }
    std::unordered_set<size_t> pendingIds;
    for (size_t frame = frameDepth;
         frame < pendingClosureCaptureFrames.size(); ++frame) {
        for (const size_t borrowId : pendingClosureCaptureFrames[frame].borrowIds) {
            pendingIds.insert(borrowId);
        }
    }
    // Carriers the returned value mentions (a plain copy, a
    // container binding, a call handing its argument back):
    // their tagged capture tokens travel with the value. A
    // closure literal's body mentions are captures of the new
    // closure, not the value being returned, so the scan does
    // not descend into one.
    std::unordered_set<std::string> carrierKeys;
    const std::function<void(const Expr*)> collect =
        [&](const Expr* current) {
            if (!current || dynamic_cast<const ClosureExpr*>(current)) {
                return;
            }
            if (const auto* ident = dynamic_cast<const IdentExpr*>(current)) {
                if (!ident->backendBindingKey.empty() &&
                    typeContainsFnDeep(typeOfExpr(current))) {
                    carrierKeys.insert(ident->backendBindingKey);
                }
                return;
            }
            if (const auto* call = dynamic_cast<const CallExpr*>(current)) {
                collect(call->callee.get());
                for (const auto& arg : call->args) {
                    collect(arg.get());
                }
            } else if (const auto* member =
                           dynamic_cast<const MemberExpr*>(current)) {
                collect(member->object.get());
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(current)) {
                collect(index->object.get());
                collect(index->index.get());
            } else if (const auto* tuple =
                           dynamic_cast<const TupleExpr*>(current)) {
                for (const auto& element : tuple->elements) {
                    collect(element.get());
                }
            } else if (const auto* array =
                           dynamic_cast<const ArrayExpr*>(current)) {
                for (const auto& element : array->elements) {
                    collect(element.get());
                }
            } else if (const auto* shape =
                           dynamic_cast<const ShapeInitExpr*>(current)) {
                for (const auto& field : shape->fields) {
                    collect(field.value.get());
                }
            } else if (const auto* binary =
                           dynamic_cast<const BinaryExpr*>(current)) {
                collect(binary->left.get());
                collect(binary->right.get());
            } else if (const auto* unary =
                           dynamic_cast<const UnaryExpr*>(current)) {
                collect(unary->operand.get());
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(current)) {
                collect(borrow->target.get());
            } else if (const auto* ifExpr =
                           dynamic_cast<const IfExpr*>(current)) {
                collect(ifExpr->condition.get());
                for (const BlockStmt* block :
                     {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
                    if (!block) {
                        continue;
                    }
                    for (const auto& statement : block->statements) {
                        if (const auto* exprStmt =
                                dynamic_cast<const ExprStmt*>(
                                    statement.get())) {
                            collect(exprStmt->expr.get());
                        }
                    }
                }
            } else if (const auto* pick =
                           dynamic_cast<const PickExpr*>(current)) {
                collect(pick->value.get());
                for (const PickBranch& branch : pick->branches) {
                    if (!branch.body) {
                        continue;
                    }
                    for (const auto& statement : branch.body->statements) {
                        if (const auto* exprStmt =
                                dynamic_cast<const ExprStmt*>(
                                    statement.get())) {
                            collect(exprStmt->expr.get());
                        }
                    }
                }
            }
        };
    collect(value);
    // A maker/result aggregate returned together: the
    // derived guard roots at the maker element (or at
    // the aggregate binding itself), and that owner
    // travels with the returned value, so it does not
    // escape its owner. A guard rooting at any other
    // local (the captured text the maker views) still
    // escapes exactly as before.
    std::unordered_set<std::string> returnedRootIdentities;
    for (const std::string& key : carrierKeys) {
        returnedRootIdentities.insert("aggregate:" + key);
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey == key) {
                returnedRootIdentities.insert(
                    state.bindingIdentity);
            }
        }
    }
    for (const BorrowToken& token :
         pendingAggregateTransferTokens) {
        returnedRootIdentities.insert(
            token.rootBindingIdentity);
    }
    for (const auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        for (const BorrowToken& active : ownerState.activeBorrows) {
            if (!pendingIds.count(active.borrowId) &&
                !carrierKeys.count(active.carrierBindingKey)) {
                continue;
            }
            if (returnedRootIdentities.count(
                    active.rootBindingIdentity)) {
                continue;
            }
            if (tokenRootIsParameterOrStatic(active)) {
                continue;
            }
            if (active.moveCarrierCapture) {
                reportError(
                    node,
                    "This closure escapes its owner: it holds a view "
                    "of `" +
                        active.rootName +
                        "` (a `move` capture copies the view, not "
                        "the owner), so it cannot be returned where "
                        "it may be called after `" +
                        active.rootName +
                        "` is gone. Hint: capture the owning value "
                        "itself with `move`, or keep the closure in "
                        "the function that owns `" +
                        active.rootName + "`.");
                return;
            }
            reportError(
                node,
                "This borrow-capture closure escapes its owner: it "
                "cannot be returned where it may be called after `" +
                    active.rootName +
                    "` is gone. Hint: write `move |...| ...` to take "
                    "ownership of the captures, or keep the closure "
                    "in the function that owns `" +
                    active.rootName + "`.");
            return;
        }
    }
    for (const auto& [orphan, ownerDepth] : orphanedCaptureTokens) {
        (void)ownerDepth;
        if (!pendingIds.count(orphan.borrowId) &&
            !carrierKeys.count(orphan.carrierBindingKey)) {
            continue;
        }
        if (returnedRootIdentities.count(
                orphan.rootBindingIdentity)) {
            continue;
        }
        if (tokenRootIsParameterOrStatic(orphan)) {
            continue;
        }
        if (orphan.moveCarrierCapture) {
            reportError(
                node,
                "This closure escapes its owner: it holds a view "
                "of `" +
                    orphan.rootName +
                    "` (a `move` capture copies the view, not the "
                    "owner), so it cannot be returned where it may "
                    "be called after `" +
                    orphan.rootName +
                    "` is gone. Hint: capture the owning value "
                    "itself with `move`, or keep the closure in "
                    "the function that owns `" +
                    orphan.rootName + "`.");
            return;
        }
        reportError(
            node,
            "This borrow-capture closure escapes its owner: it "
            "cannot be returned where it may be called after `" +
                orphan.rootName +
                "` is gone. Hint: write `move |...| ...` to take "
                "ownership of the captures, or keep the closure "
                "in the function that owns `" +
                orphan.rootName + "`.");
        return;
    }
}

bool OwnershipChecker::callResultSourceUnproven(Expr* source) const {
    auto* call = dynamic_cast<CallExpr*>(source);
    if (!call || !isBorrowCarrierType(typeOfExpr(call))) {
        return false;
    }
    const FunctionSignature* signature =
        resolveCallSignature(call->callee.get());
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    // Exact when the callee summary is body-proven (the
    // whole may-set, however wide, even across a module
    // boundary), a builtin receiver/argument source, or a
    // static return. A conservative summary (contract
    // bound, unproven export) and a closure/foreign result
    // keep every candidate owner borrowed.
    return !callSourceInputExprs(call, signature, methodSignature)
                .has_value();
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
            if (const auto sourceInputs = callSourceInputExprs(
                    call, signature, methodSignature)) {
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
    std::optional<size_t> placeTokenId;
    std::optional<BorrowToken> placeToken;
    if (viewPlaceToken.has_value()) {
        placeToken = viewPlaceToken;
    } else if (spanProofToken.has_value() &&
               spanProofToken->viewKind == "ref mut") {
        placeToken = spanProofToken;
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
        candidate.viewKind = carrierType.isView()
            ? carrierType.viewKind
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
        if (spanProofToken.has_value() &&
            spanProofToken->viewKind == "ref mut" &&
            candidate.rootBindingIdentity ==
                spanProofToken->rootBindingIdentity &&
            candidate.accessPath == spanProofToken->accessPath) {
            candidate.viewKind = "ref mut";
        }
        if (sourceBorrowId != 0 && sourceKind == "ref" &&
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
            // lives.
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
        // source token itself.
        if (sourceBorrowId != 0 &&
            !(candidate.viewKind == "ref mut" &&
              sourceKind != "ref mut") &&
            std::find(candidate.reborrowAncestorIds.begin(),
                      candidate.reborrowAncestorIds.end(),
                      sourceBorrowId) ==
                candidate.reborrowAncestorIds.end()) {
            candidate.reborrowAncestorIds.push_back(
                sourceBorrowId);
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
            candidate.viewKind != "ref mut") {
            // Ancestor capture guard of the place token:
            // nest under the place borrow (acquired in
            // this loop, or the live carrier token it
            // derives from) so the alias/Span itself is
            // exact while sibling mutation still
            // conflicts with the guard.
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
        }
        if (placeToken.has_value() &&
            candidate.rootBindingIdentity ==
                placeToken->rootBindingIdentity &&
            candidate.accessPath ==
                placeToken->accessPath &&
            candidate.viewKind == "ref mut") {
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
