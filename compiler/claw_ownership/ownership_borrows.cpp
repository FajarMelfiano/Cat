#include "claw_ownership/ownership_borrow_internal.h"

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

namespace ownership_detail {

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

} // namespace ownership_detail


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
        if (auto sourceInputs =
                callSourceInputExprs(call, signature, methodSignature)) {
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
        // A bound wrapper from a local closure call
        // (`val w = mk()` where `mk` captures the
        // `ref mut` owner and returns its `try_span`
        // wrapper, integrasi63 residual) names no
        // place through the call, but the closure
        // binding's capture guard names the owner:
        // when every capture guard of the callee
        // names one root and the body proof derives
        // the wrapper from a unique mutable source,
        // that root is the wrapper's owner place.
        // Captures of several roots stay
        // conservative.
        if (auto* call = dynamic_cast<CallExpr*>(expr)) {
            if (const auto* callee =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                const auto found =
                    varStates.find(callee->name);
                if (found != varStates.end() &&
                    exprProvenWritableSpan(expr)) {
                    std::optional<BorrowToken> capture;
                    // The capture guard lives on the
                    // owner state tagged with the
                    // closure binding's key, not on
                    // the closure binding itself.
                    std::vector<BorrowToken> guards(
                        found->second.activeBorrows
                            .begin(),
                        found->second.activeBorrows
                            .end());
                    if (!found->second
                             .backendBindingKey
                             .empty()) {
                        for (const auto& [ownerName,
                                          ownerState] :
                             varStates) {
                            (void)ownerName;
                            for (const BorrowToken&
                                     active :
                                 ownerState
                                     .activeBorrows) {
                                if (active
                                        .carrierBindingKey ==
                                    found->second
                                        .backendBindingKey) {
                                    guards.push_back(
                                        active);
                                }
                            }
                        }
                    }
                    for (const BorrowToken& active :
                         guards) {
                        if (!capture.has_value()) {
                            capture = active;
                        } else if (capture
                                       ->rootBindingIdentity !=
                                   active
                                       .rootBindingIdentity) {
                            capture = std::nullopt;
                            break;
                        } else if (active.borrowId != 0 &&
                                   active.borrowId !=
                                       capture->borrowId) {
                            // Every guard clone of
                            // the same owner is an
                            // ancestor the wrapper
                            // nests under.
                            capture
                                ->reborrowAncestorIds
                                .push_back(
                                    active.borrowId);
                        }
                    }
                    token = capture;
                }
            }
        }
        if (!token.has_value()) {
            return std::nullopt;
        }
    }

    // The source carrier's own kind/identity, before the new token
    // below resets them: a binding copy of a proven mutable Span
    // reborrows nested under the source token it replaces.
    const std::string sourceViewKind = token->viewKind;
    const size_t sourceBorrowId = token->borrowId;
    const std::vector<size_t> sourceAncestorIds = token->reborrowAncestorIds;
    const std::string sourceCarrierKey = token->carrierBindingKey;

    // A confined raw borrow guards its owner by its own
    // mutability: `raw MutBytes` is the exclusive borrow,
    // `raw Bytes` / `raw CStr` the shared one. The surface
    // view kind is `raw` for all three, so the token kind is
    // derived from the type name here.
    token->viewKind = viewType.name == "MutBytes" ? "ref mut"
        : viewType.viewKind == "raw" ? "ref"
        : viewType.isView() ? viewType.viewKind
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
        // come out of an exclusive receiver borrow. The same
        // proof through a bound wrapper from an if/pick tail, a
        // local closure returning the wrapper, or a forwarding
        // call is the same unique mutable view (integrasi63
        // residual: those forms bound a shared token, so
        // assigning through the picked view conflicted with
        // its own wrapper in the helper body beside the
        // helper-drop report at the guarded call, while the
        // plain Span forms were already exact). A wrapper
        // with any shared-source path stays shared.
        if (exprProvenWritableSpan(expr)) {
            token->viewKind = "ref mut";
            // Nested under the source token it
            // derives from (a local closure's
            // capture guard), exactly as the
            // direct receiver form nests under
            // its receiver borrow.
            if (sourceBorrowId != 0) {
                token->reborrowAncestorIds.push_back(
                    sourceBorrowId);
                token->reborrowAncestorIds.insert(
                    token->reborrowAncestorIds.end(),
                    sourceAncestorIds.begin(),
                    sourceAncestorIds.end());
            }
        }
        if (auto* call = dynamic_cast<CallExpr*>(expr)) {
            const auto methodSignature = resolveMethodSignature(call->callee.get());
            if (methodSignature.has_value() && methodSignature->isBuiltin &&
                methodSignature->name == "try_span") {
                if (const auto source = resolveSpanReborrowSource(expr)) {
                    token->viewKind = source->viewKind == "ref mut" ? "ref mut" : "ref";
                    token->reborrowAncestorIds = source->ancestorIds;
                }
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
                if (sourceBorrowId != 0) {
                    token->reborrowAncestorIds
                        .push_back(sourceBorrowId);
                    token->reborrowAncestorIds.insert(
                        token->reborrowAncestorIds
                            .end(),
                        sourceAncestorIds.begin(),
                        sourceAncestorIds.end());
                }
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
        // The family is tagged with the carrier
        // binding's own key as well as the lexical
        // token's carrier key: an Arena/Pool
        // `try_get_mut` payload's guard clone carries
        // the payload binding's key and `ref mut`
        // kind, so a Span derived from it conflicted
        // with its own carrier family where the Map
        // `get_mut` form (shared-kind clone) was
        // exact. A stored-element guard is tagged
        // with the sibling carrier, never either
        // key, so it still conflicts.
        // The carrier binding may be named through a
        // place rooted at it (`g.fs.push(...)`,
        // `g.fs.span()`, `val fs = ref mut g.fs`
        // where `g` is an Arena/Pool `try_get_mut`
        // payload holding a shape with an fn field):
        // the guard clone is tagged with the payload
        // binding's key exactly as the direct
        // receiver form, so the root ident's keys
        // join the family the same way. Only a
        // carrier binding (view/carrier type) has a
        // family to suspend through a place: an
        // owned root (`go(ref mut h.fs, ...)` over a
        // holder whose stored closure borrows its
        // sibling) keeps conflicting with its guard.
        std::vector<std::string> familyKeys{
            sourceCarrierKey};
        const IdentExpr* sourceIdent = nullptr;
        {
            const Expr* root = expr;
            while (root && !sourceIdent) {
                if (const auto* ident =
                        dynamic_cast<const IdentExpr*>(
                            root)) {
                    sourceIdent = ident;
                } else if (const auto* call =
                               dynamic_cast<const CallExpr*>(
                                   root)) {
                    const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            call->callee.get());
                    root = member
                               ? member->object.get()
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
        if (sourceIdent) {
            const auto sourceIt =
                varStates.find(sourceIdent->name);
            const bool placeForm =
                dynamic_cast<const IdentExpr*>(expr) ==
                nullptr;
            if (!placeForm ||
                (sourceIt != varStates.end() &&
                 (sourceIt->second.type->isView() ||
                  isBorrowCarrierType(
                      sourceIt->second.type)))) {
                if (!sourceIdent->backendBindingKey
                         .empty()) {
                    familyKeys.push_back(
                        sourceIdent->backendBindingKey);
                }
                if (sourceIt != varStates.end() &&
                    !sourceIt->second.backendBindingKey
                         .empty()) {
                    familyKeys.push_back(
                        sourceIt->second.backendBindingKey
                            .str());
                }
                // A pick payload's guard clone is
                // tagged with the pattern binding's
                // key, which neither the ident nor
                // the tracked state spells: the
                // lexical token's own carrier key
                // names it.
                if (sourceIt != varStates.end() &&
                    sourceIt->second.lexicalBorrow
                        .has_value() &&
                    !sourceIt->second.lexicalBorrow
                         ->carrierBindingKey.empty()) {
                    familyKeys.push_back(
                        sourceIt->second.lexicalBorrow
                            ->carrierBindingKey);
                }
            }
        }
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            for (const BorrowToken& active :
                 ownerState.activeBorrows) {
                if (std::find(familyKeys.begin(),
                              familyKeys.end(),
                              active.carrierBindingKey) !=
                        familyKeys.end() &&
                    !active.storedElementGuard &&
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
        // that store retargeted to the container, and
        // the receiver of a second bound-result store
        // from the earlier guards its keeping place
        // also takes (see siblingStoreGuardExemptions).
        if (token.viewKind == "ref mut" &&
            siblingStoreGuardExemptions.count(
                {node, active.borrowId})) {
            continue;
        }
        // An extracting builtin receiver (`pop`/
        // `remove`/`replace`/`reset`) drops a stored
        // element, so it conflicts with a
        // stored-element guard on the receiver
        // whatever kind the carrier encoding gave
        // this token: a Map `get_mut` payload token
        // is shared-kind (writability proven
        // separately), so the kind conflict below
        // never fired and popping a guarded sibling
        // through the carrier dropped its environment
        // under the carrier's last call, while the
        // direct container form stayed CAT0202. The
        // guard a bound-result store itself
        // retargeted (`replace(1, m)` keeping the
        // sibling, old element bound) stays exempt
        // above. A guard an earlier store left is
        // exempt only for the receiver node of a
        // second bound-result store whose keeping
        // place also takes that guard (see
        // markStoredSiblingTransfer); every other
        // extracting receiver still conflicts.
        if (extractingReceiverDepth > 0 &&
            active.storedElementGuard &&
            !boundStoreGuardExemptIds.count(
                active.borrowId) &&
            !siblingStoreGuardExemptions.count(
                {node, active.borrowId}) &&
            borrowPathsOverlap(active, token)) {
            reportError(
                node,
                borrowConflictMessage(token, active));
            return false;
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

} // namespace claw::frontend
