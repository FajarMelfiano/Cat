#include "claw_ownership/ownership_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>

namespace claw::frontend {

using namespace ownership_detail;

namespace {

// A plain scalar owned input cannot be the owner a
// closure borrows in a way a change invalidates: the
// value is copied into the callee and no view bits point
// into the caller's slot. Everything else owned (String,
// Vec, shape, container, choice payload) may be changed,
// consumed, or dropped by the callee.
bool plainScalarType(const ResolvedType& type) {
    static const std::unordered_set<std::string> plain = {
        "Int8", "Int16", "Int32", "Int64", "Int128",
        "UInt8", "UInt16", "UInt32", "UInt64", "UInt128",
        "Float16", "Float32", "Float64", "Float128",
        "USize", "ISize", "Bool", "Char", "Unit"};
    return plain.contains(type.name) && type.viewKind.empty() &&
        type.params.empty();
}

bool pathIsPrefix(const std::vector<std::string>& prefix,
                  const std::vector<std::string>& path) {
    if (prefix.size() > path.size()) {
        return false;
    }
    for (size_t i = 0; i < prefix.size(); ++i) {
        if (prefix[i] != path[i] &&
            !isIndexedPathSegment(prefix[i]) &&
            !isIndexedPathSegment(path[i])) {
            return false;
        }
    }
    return true;
}

bool pathsOverlap(const std::vector<std::string>& left,
                  const std::vector<std::string>& right) {
    return pathIsPrefix(left, right) || pathIsPrefix(right, left);
}

std::string joinPath(const std::vector<std::string>& path) {
    std::string joined;
    for (const std::string& step : path) {
        joined += "/" + step;
    }
    return joined;
}

// Match a declaration pattern against an actual type,
// binding generic parameters (the claim summary rule).
bool matchPattern(
    const ResolvedType& pattern, const ResolvedType& actual,
    std::unordered_map<std::string, ResolvedType>& bindings) {
    const auto strip = [](ResolvedType type) {
        if (!(type.name == "Str" && type.viewKind == "ref")) {
            type.viewKind.clear();
            type.viewScope.clear();
        }
        if (type.category == TypeCategory::View) {
            type.category = TypeCategory::Owned;
        }
        return type;
    };
    if (pattern.isGeneric) {
        const ResolvedType value = strip(actual);
        const auto found = bindings.find(pattern.name);
        if (found == bindings.end()) {
            bindings[pattern.name] = value;
            return true;
        }
        return sameType(found->second, value);
    }
    const ResolvedType patternBase = strip(pattern);
    const ResolvedType actualBase = strip(actual);
    if (!patternBase.nominalIdentity.empty() &&
        !actualBase.nominalIdentity.empty()) {
        if (patternBase.nominalIdentity !=
            actualBase.nominalIdentity) {
            return false;
        }
    } else if (canonicalTypeName(patternBase.name) !=
               canonicalTypeName(actualBase.name)) {
        return false;
    }
    if (patternBase.params.size() != actualBase.params.size()) {
        return false;
    }
    bool matched = true;
    for (size_t i = 0; i < patternBase.params.size(); ++i) {
        matched = matchPattern(patternBase.params[i],
                               actualBase.params[i], bindings) &&
            matched;
    }
    return matched;
}

} // namespace

// Candidate owners of a closure literal. The literal
// itself is a closure value: handing it to a plain `fn`
// parameter hands over whatever its captures borrow, and
// a maker literal (`move || make_len(ref text)`) also
// carries the provenance of the closure it returns, one
// depth down. Without this set the maker-parameter form
// proved no owner and the returned closure read a
// changed owner. A capture of a carrier/fn value names
// that value's candidates; a returned value names its
// own candidates in this frame (closure parameters and
// body locals are unknown here, so a return naming one
// keeps the whole set unknown instead of guessed).
std::optional<std::vector<BorrowToken>>
OwnershipChecker::closureLiteralCandidates(ClosureExpr* closure,
                                           int depth) const {
    if (!closure || depth > 8) {
        return std::nullopt;
    }
    std::vector<BorrowToken> candidates;
    const auto add = [&](const BorrowToken& token) {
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
    std::unordered_set<std::string> paramNames;
    for (const auto& param : closure->params) {
        paramNames.insert(param.name);
    }
    for (const ClosureCapture& capture : closure->captures) {
        const auto found = varStates.find(capture.name);
        if (found == varStates.end()) {
            continue;
        }
        const ResolvedType& captureType = found->second.type;
        if (isBorrowCarrierType(captureType) ||
            typeContainsFnDeep(captureType)) {
            IdentExpr ident;
            ident.name = capture.name;
            ident.backendBindingKey =
                found->second.backendBindingKey;
            if (const auto set = borrowCandidateSet(&ident)) {
                for (const BorrowToken& token : *set) {
                    add(token);
                }
            } else if (found->second.lexicalBorrow.has_value()) {
                add(*found->second.lexicalBorrow);
            } else if (!found->second.bindingIdentity.empty()) {
                BorrowToken token;
                token.rootName = capture.name;
                token.viewKind = "ref";
                token.rootBindingIdentity =
                    found->second.bindingIdentity;
                add(token);
            }
        }
    }
    // The returned value's provenance, when the literal
    // returns a closure/carrier: every return expression
    // and the tail, in this frame.
    const ResolvedType literalType = typeOfExpr(closure);
    const bool returnsFnDeep =
        literalType.name == "Fn" && !literalType.params.empty() &&
        typeContainsFnDeep(literalType.params.back());
    const bool returnsCarrier =
        literalType.name == "Fn" && !literalType.params.empty() &&
        isBorrowCarrierType(literalType.params.back());
    if (returnsFnDeep || returnsCarrier) {
        std::vector<Expr*> returnExprs;
        const std::function<void(const BlockStmt*)> collect =
            [&](const BlockStmt* block) {
                if (!block) {
                    return;
                }
                for (size_t i = 0; i < block->statements.size();
                     ++i) {
                    const Stmt* stmt = block->statements[i].get();
                    const bool last =
                        i + 1 == block->statements.size();
                    if (const auto* ret =
                            dynamic_cast<const ReturnStmt*>(stmt)) {
                        if (ret->value) {
                            returnExprs.push_back(ret->value.get());
                        }
                    } else if (const auto* exprStmt =
                                   dynamic_cast<const ExprStmt*>(
                                       stmt)) {
                        if (last && exprStmt->expr) {
                            returnExprs.push_back(
                                exprStmt->expr.get());
                        }
                    } else if (const auto* ifStmt =
                                   dynamic_cast<const IfStmt*>(
                                       stmt)) {
                        collect(ifStmt->thenBlock.get());
                        collect(ifStmt->elseBlock.get());
                    } else if (const auto* pick =
                                   dynamic_cast<const PickStmt*>(
                                       stmt)) {
                        for (const auto& branch : pick->branches) {
                            collect(branch.body.get());
                        }
                    } else if (const auto* loop =
                                   dynamic_cast<const LoopStmt*>(
                                       stmt)) {
                        collect(loop->body.get());
                    } else if (const auto* scan =
                                   dynamic_cast<const ScanStmt*>(
                                       stmt)) {
                        collect(scan->body.get());
                    } else if (const auto* scope =
                                   dynamic_cast<const ScopeStmt*>(
                                       stmt)) {
                        collect(scope->body.get());
                    } else if (const auto* nested =
                                   dynamic_cast<const BlockStmt*>(
                                       stmt)) {
                        collect(nested);
                    }
                }
            };
        if (closure->bodyExpr) {
            returnExprs.push_back(closure->bodyExpr.get());
        }
        collect(closure->bodyBlock.get());
        for (Expr* value : returnExprs) {
            if (auto* inner =
                    dynamic_cast<ClosureExpr*>(value)) {
                const auto set =
                    closureLiteralCandidates(inner, depth + 1);
                if (!set.has_value()) {
                    return std::nullopt;
                }
                for (const BorrowToken& token : *set) {
                    add(token);
                }
                continue;
            }
            const auto set = borrowCandidateSet(value);
            if (!set.has_value()) {
                // A return naming a closure parameter or a
                // body local cannot be proven in this
                // frame; a proven-empty return (a static
                // closure) adds nothing.
                if (!isStaticBorrowExpr(value)) {
                    return std::nullopt;
                }
                continue;
            }
            for (const BorrowToken& token : *set) {
                if (token.rootBindingIdentity.rfind(
                        "static:", 0) == 0) {
                    // A static Pool claim the returned
                    // value makes (`|| pool.take()`,
                    // `|| claim()`) is not provenance the
                    // closure value holds: nothing is
                    // borrowed until the closure is
                    // called, and the claim summary
                    // stamps that root on the call result
                    // then, so a second live claim still
                    // conflicts. Guarding the closure (or
                    // a container holding it) with the
                    // claim root made the first extracted
                    // call conflict with itself. An
                    // already-live claimed handle the
                    // closure captures is guarded by the
                    // capture candidates above, not here.
                    continue;
                }
                if (paramNames.contains(token.rootName) &&
                    !varStates.contains(token.rootName)) {
                    return std::nullopt;
                }
                BorrowToken adjusted = token;
                // A returned closure borrowing an owned
                // capture borrows this literal's
                // environment slot, not the caller's
                // binding the capture moved from: the
                // `$env` path keeps the guard on the
                // maker value itself, so dropping the
                // maker under the result conflicts while
                // rebinding the moved-from slot stays
                // legal. A carrier capture (`ref T`
                // parameter) keeps its parameter source.
                for (const ClosureCapture& capture :
                     closure->captures) {
                    if (capture.name != token.rootName) {
                        continue;
                    }
                    const auto found =
                        varStates.find(capture.name);
                    if (found != varStates.end() &&
                        !isBorrowCarrierType(
                            found->second.type) &&
                        !typeContainsFnDeep(
                            found->second.type) &&
                        (adjusted.accessPath.empty() ||
                         adjusted.accessPath.front() !=
                             "$env")) {
                        adjusted.accessPath.insert(
                            adjusted.accessPath.begin(),
                            "$env");
                    }
                }
                add(adjusted);
            }
        }
    }
    return candidates;
}

namespace {

struct ProvInput {
    Expr* expr = nullptr;
    ResolvedType actual;
    ResolvedType param;
    bool mayHoldFn = false;
    bool changeable = false;
    bool owned = false;
    std::optional<BorrowToken> place;
    std::vector<BorrowToken> candidates;
    bool candidatesKnown = false;
};

} // namespace

// Scan one call's inputs for provenance aliases before
// any argument evaluates: a closure-carrying input whose
// candidate owner is the place another input lets the
// callee change. The candidate set is read now because
// evaluating the arguments consumes bindings and ends
// guard tokens the set is read from.
OwnershipChecker::ProvParamCallFrame
OwnershipChecker::provParamScanCall(
    CallExpr* call, const FunctionSignature* signature,
    const std::optional<MethodSignature>& methodSignature) {
    ProvParamCallFrame frame;
    if (!call) {
        return frame;
    }
    frame.isMethod = methodSignature.has_value();
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    std::vector<ProvInput> inputs;
    const auto addInput = [&](Expr* expr,
                              const ResolvedType& paramType) {
        ProvInput input;
        input.expr = expr;
        input.actual = expr ? typeOfExpr(expr) : makeUnknownType();
        input.param = paramType;
        inputs.push_back(std::move(input));
        frame.inputs.push_back(expr);
        frame.inputTypes.push_back(inputs.back().actual);
        frame.paramTypes.push_back(paramType);
    };
    if (methodSignature.has_value()) {
        if (auto* member =
                dynamic_cast<MemberExpr*>(call->callee.get())) {
            addInput(member->object.get(),
                     methodSignature->receiverType);
        }
    }
    for (size_t i = 0; i < call->args.size(); ++i) {
        const ResolvedType paramType =
            sig && i < sig->paramTypes.size()
                ? sig->paramTypes[i]
                : makeUnknownType();
        addInput(call->args[i].get(), paramType);
    }
    for (ProvInput& input : inputs) {
        if (!input.expr) {
            continue;
        }
        // The instantiated type decides: a generic `T`
        // bound to a closure/container carries, but a
        // generic parameter bound to a concrete carrier
        // (`Maybe[Span[T]]`) or plain value does not
        // become a plain-`fn` source merely because its
        // parameter spelling is `T`; the ordinary borrow
        // guard for that carrier argument stays in force.
        // Only an unknown actual type falls back to the
        // parameter spelling.
        input.mayHoldFn =
            typeContainsFnDeep(input.actual) ||
            input.actual.isGeneric ||
            (input.actual.isUnknown() &&
             (typeContainsFnDeep(input.param) ||
              input.param.isGeneric));
        const ResolvedType effective =
            input.actual.isUnknown() ? input.param : input.actual;
        const bool refMutPlace =
            effective.viewKind == "ref mut" ||
            input.param.viewKind == "ref mut";
        input.owned = effective.isOwned() &&
            !plainScalarType(effective);
        input.changeable = refMutPlace || input.owned ||
            effective.isGeneric ||
            (input.actual.isUnknown() &&
             input.param.isGeneric);
        if (input.changeable &&
            (dynamic_cast<IdentExpr*>(input.expr) ||
             dynamic_cast<MemberExpr*>(input.expr) ||
             dynamic_cast<IndexExpr*>(input.expr) ||
             dynamic_cast<BorrowExpr*>(input.expr))) {
            // Only a place input names storage the callee
            // may change. A call/closure temporary's
            // resolved borrow path names its candidate
            // owner, which would alias every container
            // holding a closure from that owner against
            // the closure being stored into it.
            input.place = resolveBorrowPath(input.expr);
            if (input.place.has_value() &&
                input.place->rootBindingIdentity.empty()) {
                input.place.reset();
            }
        }
        if (input.mayHoldFn) {
            if (auto* literal =
                    dynamic_cast<ClosureExpr*>(input.expr)) {
                if (const auto set =
                        closureLiteralCandidates(literal, 0)) {
                    input.candidates = *set;
                    input.candidatesKnown = true;
                }
            } else if (const auto set =
                           borrowCandidateSet(input.expr)) {
                input.candidates = *set;
                input.candidatesKnown = true;
            }
            {
                // Guard tokens tagged with the binding
                // key on the owner states are candidates
                // beside the general candidate set, not
                // only when that set is unknown: an owned
                // shape holding a closure (`Holder { f }`
                // from a maker) proves the known-empty
                // set for the shape value itself, while
                // the closure's capture guard on the
                // owner names the provenance the pair
                // check must see. A container/closure
                // binding whose set is unknown (a
                // `Vec[fn]`/`Pool[fn]` slot, a maker-call
                // result) is covered by the same tokens.
                const Expr* root = input.expr;
                while (root) {
                    if (const auto* member =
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
                        break;
                    }
                }
                if (const auto* ident =
                        dynamic_cast<const IdentExpr*>(root)) {
                    const auto stateIt =
                        varStates.find(ident->name);
                    if (stateIt != varStates.end() &&
                        !stateIt->second.backendBindingKey
                             .empty()) {
                        for (const auto& [ownerName, ownerState] :
                             varStates) {
                            (void)ownerName;
                            for (const BorrowToken& active :
                                 ownerState.activeBorrows) {
                                if (active.carrierBindingKey !=
                                    stateIt->second
                                        .backendBindingKey) {
                                    continue;
                                }
                                bool duplicate = false;
                                for (const BorrowToken& existing :
                                     input.candidates) {
                                    duplicate = duplicate ||
                                        (existing
                                                 .rootBindingIdentity ==
                                             active
                                                 .rootBindingIdentity &&
                                         existing.accessPath ==
                                             active.accessPath);
                                }
                                if (!duplicate) {
                                    input.candidates.push_back(
                                        active);
                                }
                            }
                        }
                        input.candidatesKnown =
                            input.candidatesKnown ||
                            !input.candidates.empty();
                    }
                }
            }
            // A maker value (a closure returning a
            // closure/carrier) whose candidate is its
            // own slot: the result may borrow the
            // maker's environment, so the candidate
            // path is strictly inside the slot place
            // and the pair check seeds the callee with
            // the maker as both source and changed
            // owner (its drop at frame exit then
            // conflicts with an escaping result).
            if (input.actual.name == "Fn" &&
                !input.actual.params.empty() &&
                (typeContainsFnDeep(
                     input.actual.params.back()) ||
                 isBorrowCarrierType(
                     input.actual.params.back()))) {
                const Expr* root = input.expr;
                while (root) {
                    if (const auto* member =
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
                        break;
                    }
                }
                if (const auto* ident =
                        dynamic_cast<const IdentExpr*>(root)) {
                    const auto stateIt =
                        varStates.find(ident->name);
                    if (stateIt != varStates.end()) {
                        for (BorrowToken& candidate :
                             input.candidates) {
                            if (candidate
                                        .rootBindingIdentity ==
                                    stateIt->second
                                        .bindingIdentity &&
                                (candidate.accessPath.empty() ||
                                 candidate.accessPath.front() !=
                                     "$env")) {
                                candidate.accessPath.insert(
                                    candidate.accessPath.begin(),
                                    "$env");
                            }
                        }
                    }
                }
            }
            // A container/field value whose candidate set
            // is still unknown may hold a closure
            // borrowing any owner; that unknown is not
            // guessed here (a plain parameter forward's
            // provenance is the enclosing body's pair
            // seed, decided by its own recheck).
        }
    }
    for (ProvInput& input : inputs) {
        // A maker literal has no place of its own; its
        // environment candidate names the capture slot
        // it will drop with, which is the changed
        // place for the self-alias.
        if (!input.place.has_value() &&
            dynamic_cast<ClosureExpr*>(input.expr)) {
            for (const BorrowToken& candidate :
                 input.candidates) {
                if (!candidate.accessPath.empty() &&
                    candidate.accessPath.front() == "$env") {
                    BorrowToken place = candidate;
                    place.accessPath.erase(
                        place.accessPath.begin());
                    place.viewKind = "ref mut";
                    input.place = place;
                    input.changeable = true;
                    break;
                }
            }
        }
    }
    // Builtin container methods that never call the
    // closures already stored in the receiver: storing
    // (push/alloc/insert/replace), view derivation
    // (span/try_span/get/get_mut and their try_ forms),
    // extraction that hands the element back
    // (pop/remove), plain reads
    // (len/is_empty/capacity/contains), and `reset`.
    // Reset drops every stored closure, but dropping a
    // closure never calls it and Cat drop glue runs no
    // user code: it only frees the environment and its
    // owned captures, never reading through a borrowed
    // view of a sibling field. A sibling closure that
    // borrows a stored element's environment, and a
    // live view into the receiver, are guarded by
    // their own carrier tokens against this mutation
    // of the receiver place, exactly as against a
    // pop-and-drop method, so the receiver's own
    // over-approximate root candidate is not a pair
    // against the reset itself (`self.a.reset()` in a
    // method over its own Arena/Pool field).
    const bool receiverBuiltin =
        methodSignature.has_value() &&
        methodSignature->isBuiltin &&
        (methodSignature->name == "push" ||
         methodSignature->name == "try_push" ||
         methodSignature->name == "alloc" ||
         methodSignature->name == "try_alloc" ||
         methodSignature->name == "insert" ||
         methodSignature->name == "replace" ||
         methodSignature->name == "span" ||
         methodSignature->name == "try_span" ||
         methodSignature->name == "get" ||
         methodSignature->name == "get_mut" ||
         methodSignature->name == "try_get" ||
         methodSignature->name == "try_get_mut" ||
         methodSignature->name == "pop" ||
         methodSignature->name == "remove" ||
         methodSignature->name == "len" ||
         methodSignature->name == "is_empty" ||
         methodSignature->name == "capacity" ||
         methodSignature->name == "contains" ||
         methodSignature->name == "reset");
    for (size_t s = 0; s < inputs.size(); ++s) {
        if (!inputs[s].mayHoldFn) {
            continue;
        }
        for (size_t m = 0; m < inputs.size(); ++m) {
            if (!inputs[m].changeable ||
                !inputs[m].place.has_value()) {
                continue;
            }
            if (receiverBuiltin && s == 0 && m == 0) {
                // The builtin does not call the closures
                // already in the receiver (reset only
                // drops them, see above), so the
                // receiver container's own
                // over-approximate root candidate is not a
                // pair against the operation itself
                // (`self.fs.push(f)`, `self.fs.span()`, and
                // `self.fs.len()` in a method definition
                // over its own field). A view or element
                // handed back carries the receiver's
                // provenance to the caller, whose guard
                // tokens still reject changing the captured
                // owner before the last call. Argument
                // candidates still pair against the
                // receiver place below.
                continue;
            }
            for (const BorrowToken& candidate :
                 inputs[s].candidates) {
                if (candidate.rootBindingIdentity !=
                    inputs[m].place->rootBindingIdentity) {
                    continue;
                }
                if (!pathsOverlap(candidate.accessPath,
                                  inputs[m].place->accessPath)) {
                    continue;
                }
                BorrowToken effectiveCandidate = candidate;
                if (s == m &&
                    candidate.accessPath ==
                        inputs[m].place->accessPath) {
                    // The closure is created from this very
                    // carrier (`make_push(ref mut text)`):
                    // its guard token, not a pair, protects
                    // the owner. A closure stored inside a
                    // changed place (candidate path strictly
                    // inside) is a pair. One exception: a
                    // live guard token at exactly this
                    // place (the seeded pair guard inside
                    // a forwarding helper's recheck, a
                    // stored-element guard on the
                    // container) names a closure the
                    // callee may change the container
                    // under: record the alias with that
                    // guard so the `ref mut` view
                    // creation defers to the pair check,
                    // which rechecks the callee body
                    // (`stash(m, ref mut makers)` inside
                    // `stash_forward` is exact exactly as
                    // the direct `makers.push(m)` is).
                    std::optional<BorrowToken> guard;
                    for (const auto& [ownerName, ownerState] :
                         varStates) {
                        (void)ownerName;
                        for (const BorrowToken& active :
                             ownerState.activeBorrows) {
                            if (active.rootBindingIdentity ==
                                    candidate
                                        .rootBindingIdentity &&
                                active.accessPath ==
                                    candidate.accessPath &&
                                active.viewKind == "ref" &&
                                active.borrowId != 0 &&
                                !active.carrierBindingKey
                                     .empty() &&
                                !active.reservedPlace &&
                                !active.heldClaimGuard &&
                                // Only the seeded pair
                                // guard and a stored-
                                // element guard: a live
                                // Span/view guard at this
                                // place keeps its ordinary
                                // conflict with the
                                // `ref mut` view (the
                                // callee may reallocate
                                // under the Span), it is
                                // not a pair the recheck
                                // can decide exact.
                                (active.borrowId ==
                                     activeProvParamSeedBorrowId ||
                                 active.storedElementGuard)) {
                                guard = active;
                            }
                        }
                    }
                    if (!guard.has_value()) {
                        continue;
                    }
                    effectiveCandidate = *guard;
                }
                ProvParamAlias alias;
                alias.candidate = effectiveCandidate;
                alias.mutatedPlace = *inputs[m].place;
                alias.sourceInput = s;
                alias.mutatedInput = m;
                bool duplicate = false;
                for (const ProvParamAlias& existing :
                     frame.aliases) {
                    duplicate = duplicate ||
                        (existing.sourceInput == s &&
                         existing.mutatedInput == m &&
                         existing.candidate.accessPath ==
                             effectiveCandidate.accessPath &&
                         existing.mutatedPlace.accessPath ==
                             inputs[m].place->accessPath);
                }
                if (!duplicate) {
                    frame.aliases.push_back(std::move(alias));
                }
            }
        }
    }
    return frame;
}

OwnershipChecker::ProvParamCallFrame
OwnershipChecker::provParamScanClosureCall(CallExpr* call) {
    // A closure value's parameters are its `Fn` type
    // parameters; the body is unknown at the call.
    ProvParamCallFrame frame;
    if (!call) {
        return frame;
    }
    const ResolvedType calleeType = typeOfExpr(call->callee.get());
    FunctionSignature synthetic;
    for (size_t i = 0; i < call->args.size(); ++i) {
        synthetic.paramTypes.push_back(
            calleeType.name == "Fn" &&
                    i + 1 < calleeType.params.size()
                ? calleeType.params[i]
                : makeUnknownType());
    }
    return provParamScanCall(call, &synthetic, std::nullopt);
}

OwnershipChecker::ProvParamCallFrame
OwnershipChecker::provParamScanBinary(BinaryExpr* binary) {
    // An operator is an implicit method call: receiver
    // then right operand.
    ProvParamCallFrame frame;
    if (!binary) {
        return frame;
    }
    const FunctionSignature* signature =
        resolveOperatorSignature(binary);
    if (!signature) {
        return frame;
    }
    frame.isMethod = true;
    CallExpr synthetic;
    synthetic.callee = std::make_unique<MemberExpr>();
    auto* member =
        dynamic_cast<MemberExpr*>(synthetic.callee.get());
    member->object = std::unique_ptr<Expr>(binary->left.get());
    synthetic.args.push_back(
        std::unique_ptr<Expr>(binary->right.get()));
    MethodSignature method;
    method.function = *signature;
    method.receiverType = signature->receiverType.has_value()
        ? *signature->receiverType
        : typeOfExpr(binary->left.get());
    frame = provParamScanCall(&synthetic, signature, method);
    // The synthetic call borrowed the operand pointers;
    // hand ownership back before it destructs.
    (void)member->object.release();
    (void)synthetic.args.front().release();
    return frame;
}

// True when this borrow conflict only restates a
// deferred alias: the `ref mut` place against the
// closure's guard token, or the shared source place
// against the `ref mut` place. The pair check after the
// call decides; every other conflict reports as before.
bool OwnershipChecker::provParamDeferConflict(
    const BorrowToken& requested,
    const BorrowToken& active) const {
    for (const auto& frame : provParamDeferStack) {
        for (const ProvParamAlias& alias : frame) {
            const bool requestedMutated =
                requested.viewKind == "ref mut" &&
                requested.rootBindingIdentity ==
                    alias.mutatedPlace.rootBindingIdentity &&
                pathsOverlap(requested.accessPath,
                             alias.mutatedPlace.accessPath);
            const bool activeCandidate =
                active.rootBindingIdentity ==
                    alias.candidate.rootBindingIdentity &&
                active.accessPath == alias.candidate.accessPath &&
                (alias.candidate.borrowId == 0 ||
                 active.borrowId == alias.candidate.borrowId ||
                 active.carrierBindingKey ==
                     alias.candidate.carrierBindingKey);
            if (requestedMutated && activeCandidate) {
                return true;
            }
            const bool requestedSource =
                requested.viewKind != "ref mut" &&
                requested.rootBindingIdentity ==
                    alias.candidate.rootBindingIdentity &&
                pathsOverlap(requested.accessPath,
                             alias.candidate.accessPath);
            const bool activeMutated =
                active.viewKind == "ref mut" &&
                active.rootBindingIdentity ==
                    alias.mutatedPlace.rootBindingIdentity &&
                pathIsPrefix(active.accessPath,
                             alias.candidate.accessPath);
            if (requestedSource && activeMutated) {
                return true;
            }
        }
    }
    return false;
}

bool OwnershipChecker::provParamDeferMove(
    const std::string& rootName,
    const std::string& rootIdentity,
    const BorrowTokenList& activeBorrows) const {
    if (activeBorrows.empty()) {
        return false;
    }
    for (const BorrowToken& active : activeBorrows) {
        // Moving the seeded source itself when it is also
        // the owned owner (returning/storing a maker or
        // closure through `identity[T]`) transfers the
        // environment with the value. A derived result
        // (`m()`) is decided by the pair scan/frame exit,
        // not by this move.
        bool covered =
            activeProvParamSeed.has_value() &&
            activeProvParamSeed->sourceParam ==
                activeProvParamSeed->mutatedParam &&
            rootName == activeProvParamSeed->sourceParam &&
            (active.borrowId == activeProvParamSeedBorrowId ||
             active.carrierBindingKey ==
                 activeProvParamCarrierKey);
        for (const auto& frame : provParamDeferStack) {
            for (const ProvParamAlias& alias : frame) {
                if (alias.mutatedPlace.rootBindingIdentity ==
                        rootIdentity &&
                    active.rootBindingIdentity ==
                        alias.candidate.rootBindingIdentity &&
                    active.accessPath ==
                        alias.candidate.accessPath) {
                    covered = true;
                }
            }
        }
        if (!covered) {
            return false;
        }
    }
    return true;
}

namespace {

// Tag every still-untagged use of the source parameter
// in the callee body with the synthetic carrier key, so
// candidate/clone machinery sees the seeded guard token
// exactly as a local closure binding's capture token.
// Shadowed local/pick/closure-parameter uses already
// carry their own binding key and are left alone.
void tagParamUses(Expr* expr, const std::string& name,
                  const std::string& key,
                  std::vector<IdentExpr*>& tagged);
void tagParamUses(BlockStmt* block, const std::string& name,
                  const std::string& key,
                  std::vector<IdentExpr*>& tagged) {
    if (!block) {
        return;
    }
    for (auto& stmtPtr : block->statements) {
        Stmt* stmt = stmtPtr.get();
        if (auto* bind = dynamic_cast<BindingStmt*>(stmt)) {
            tagParamUses(bind->value.get(), name, key, tagged);
        } else if (auto* assign =
                       dynamic_cast<AssignStmt*>(stmt)) {
            tagParamUses(assign->target.get(), name, key, tagged);
            tagParamUses(assign->value.get(), name, key, tagged);
        } else if (auto* ret = dynamic_cast<ReturnStmt*>(stmt)) {
            tagParamUses(ret->value.get(), name, key, tagged);
        } else if (auto* exprStmt =
                       dynamic_cast<ExprStmt*>(stmt)) {
            tagParamUses(exprStmt->expr.get(), name, key, tagged);
        } else if (auto* ifStmt = dynamic_cast<IfStmt*>(stmt)) {
            tagParamUses(ifStmt->condition.get(), name, key, tagged);
            tagParamUses(ifStmt->thenBlock.get(), name, key, tagged);
            tagParamUses(ifStmt->elseBlock.get(), name, key, tagged);
        } else if (auto* loop = dynamic_cast<LoopStmt*>(stmt)) {
            tagParamUses(loop->condition.get(), name, key, tagged);
            tagParamUses(loop->body.get(), name, key, tagged);
        } else if (auto* scan = dynamic_cast<ScanStmt*>(stmt)) {
            tagParamUses(scan->iterable.get(), name, key, tagged);
            tagParamUses(scan->body.get(), name, key, tagged);
        } else if (auto* pick = dynamic_cast<PickStmt*>(stmt)) {
            tagParamUses(pick->value.get(), name, key, tagged);
            for (auto& branch : pick->branches) {
                tagParamUses(branch.body.get(), name, key, tagged);
            }
        } else if (auto* scope = dynamic_cast<ScopeStmt*>(stmt)) {
            tagParamUses(scope->body.get(), name, key, tagged);
        } else if (auto* tryStmt = dynamic_cast<TryStmt*>(stmt)) {
            tagParamUses(tryStmt->expr.get(), name, key, tagged);
            tagParamUses(tryStmt->failBlock.get(), name, key,
                         tagged);
        } else if (auto* nested = dynamic_cast<BlockStmt*>(stmt)) {
            tagParamUses(nested, name, key, tagged);
        } else if (auto* raw = dynamic_cast<RawStmt*>(stmt)) {
            tagParamUses(raw->body.get(), name, key, tagged);
        }
    }
}
void tagParamUses(Expr* expr, const std::string& name,
                  const std::string& key,
                  std::vector<IdentExpr*>& tagged) {
    if (!expr) {
        return;
    }
    if (auto* ident = dynamic_cast<IdentExpr*>(expr)) {
        if (ident->name == name &&
            ident->backendBindingKey.empty()) {
            ident->backendBindingKey = key;
            tagged.push_back(ident);
        }
        return;
    }
    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        tagParamUses(call->callee.get(), name, key, tagged);
        for (auto& arg : call->args) {
            tagParamUses(arg.get(), name, key, tagged);
        }
    } else if (auto* member = dynamic_cast<MemberExpr*>(expr)) {
        tagParamUses(member->object.get(), name, key, tagged);
    } else if (auto* index = dynamic_cast<IndexExpr*>(expr)) {
        tagParamUses(index->object.get(), name, key, tagged);
        tagParamUses(index->index.get(), name, key, tagged);
    } else if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
        tagParamUses(borrow->target.get(), name, key, tagged);
    } else if (auto* tuple = dynamic_cast<TupleExpr*>(expr)) {
        for (auto& element : tuple->elements) {
            tagParamUses(element.get(), name, key, tagged);
        }
    } else if (auto* array = dynamic_cast<ArrayExpr*>(expr)) {
        for (auto& element : array->elements) {
            tagParamUses(element.get(), name, key, tagged);
        }
    } else if (auto* shape = dynamic_cast<ShapeInitExpr*>(expr)) {
        for (auto& field : shape->fields) {
            tagParamUses(field.value.get(), name, key, tagged);
        }
    } else if (auto* binary = dynamic_cast<BinaryExpr*>(expr)) {
        tagParamUses(binary->left.get(), name, key, tagged);
        tagParamUses(binary->right.get(), name, key, tagged);
    } else if (auto* unary = dynamic_cast<UnaryExpr*>(expr)) {
        tagParamUses(unary->operand.get(), name, key, tagged);
    } else if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        tagParamUses(ifExpr->condition.get(), name, key, tagged);
        tagParamUses(ifExpr->thenBlock.get(), name, key, tagged);
        tagParamUses(ifExpr->elseBlock.get(), name, key, tagged);
    } else if (auto* pick = dynamic_cast<PickExpr*>(expr)) {
        tagParamUses(pick->value.get(), name, key, tagged);
        for (auto& branch : pick->branches) {
            tagParamUses(branch.body.get(), name, key, tagged);
        }
    } else if (auto* closure = dynamic_cast<ClosureExpr*>(expr)) {
        tagParamUses(closure->bodyExpr.get(), name, key, tagged);
        tagParamUses(closure->bodyBlock.get(), name, key, tagged);
    } else if (auto* fstring = dynamic_cast<FStringExpr*>(expr)) {
        for (auto& part : fstring->parts) {
            tagParamUses(part.expr.get(), name, key, tagged);
        }
    }
}

} // namespace

// Seed the pair alias into the parameters checkFnDecl
// just defined: the source parameter becomes the carrier
// of a shared guard token on the mutated parameter's
// owner, so every existing borrow rule (assignment,
// write-through, move, store clone, last-use release,
// branch/loop flow) decides the alias exactly.
void OwnershipChecker::provParamSeedParameters(FnDecl* fn) {
    activeProvParamSeed.reset();
    activeProvParamCarrierKey.clear();
    activeProvParamSeedBorrowId = 0;
    if (!pendingProvParamSeed.has_value() || !fn) {
        pendingProvParamSeed.reset();
        return;
    }
    const ProvParamSeed seed = *pendingProvParamSeed;
    pendingProvParamSeed.reset();
    const auto sourceIt = varStates.find(seed.sourceParam);
    const auto mutatedIt = varStates.find(seed.mutatedParam);
    if (sourceIt == varStates.end() ||
        mutatedIt == varStates.end()) {
        return;
    }
    const std::string carrierKey =
        "provparam:" + seed.sourceParam + ":" +
        seed.mutatedParam + joinPath(seed.relativePath);
    sourceIt->second.backendBindingKey = carrierKey;
    if (typeContainsFnDeep(seed.sourceType) ||
        isBorrowCarrierType(seed.sourceType)) {
        sourceIt->second.type = seed.sourceType;
    }
    BorrowToken token;
    token.rootName = seed.mutatedParam;
    token.accessPath = seed.relativePath;
    token.viewKind = "ref";
    token.rootBindingIdentity =
        mutatedIt->second.bindingIdentity;
    token.borrowId = nextBorrowId++;
    token.carrierBindingKey = carrierKey;
    token.moveCarrierCapture = true;
    mutatedIt->second.activeBorrows.push_back(token);
    if (seed.mutationAny) {
        // The caller uses the source after the call, so
        // the guard never releases at this body's last
        // use: any change of the owner conflicts.
        escapingUseNames.insert(seed.sourceParam);
        closureMentionedNames.insert(seed.sourceParam);
    }
    activeProvParamSeed = seed;
    activeProvParamCarrierKey = carrierKey;
    activeProvParamSeedBorrowId = token.borrowId;
}

// An owned mutated parameter drops at frame exit. When
// the seeded guard is still live then (the source value
// escaped or may still be called), the drop changes the
// owner under a live closure: the same conflict a
// change inside the body reports. A source whose last
// use ended the guard drops cleanly.
void OwnershipChecker::provParamCheckFrameExit(FnDecl* fn) {
    if (!activeProvParamSeed.has_value() || !fn) {
        return;
    }
    const ProvParamSeed seed = *activeProvParamSeed;
    if (!seed.mutatedOwned) {
        return;
    }
    const auto mutatedIt = varStates.find(seed.mutatedParam);
    if (mutatedIt == varStates.end()) {
        return;
    }
    // The parameter was consumed inside the body (moved
    // into a local/container/return): that move already
    // conflicted with the guard, or the value now lives
    // in the receiving place. Only a parameter still
    // holding its value drops here.
    if (!isDefinitelyInitialized(
            mutatedIt->second.storageState)) {
        return;
    }
    // The original seed token alone at exit means the
    // closure stayed in this frame: its last use (or no
    // use) is over, and dropping the owned parameter
    // under a dead closure is exact. The drop conflicts
    // only when the source escapes (returned/stored
    // through a parameter), a clone token descended
    // from the seed into another carrier, or the caller
    // uses the source after the call.
    bool returnDerivedEscapes = false;
    bool returnTransfersOwner = false;
    // Carrier keys returned in the same aggregate as the
    // owner (`return (m, f)`, `val p = (m, f); return p`):
    // a descended guard clone on one of those carriers
    // travels with the environment instead of escaping
    // it, exactly as returning the owner alone does.
    std::unordered_set<std::string> excusedCarrierKeys;
    std::unordered_map<std::string,
                       std::unordered_set<std::string>>
        aggregateBindings;
    if (fn->body) {
        // A maker result returned from this frame
        // (`return m()`) escapes even though the maker
        // ident use itself is a direct callee use the
        // walker allows: the result may borrow the
        // maker's environment, which drops here.
        // Returning the source itself when it is also
        // the owned owner (`identity[T]` returning a
        // maker/closure, alone or inside a tuple/array/
        // shape) transfers the environment with the
        // closure instead of dropping it.
        const std::function<bool(const Expr*, bool)> mentions =
            [&](const Expr* expr, bool derived) -> bool {
            if (!expr) {
                return false;
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(expr)) {
                return ident->name == seed.sourceParam &&
                    (derived ||
                     seed.sourceParam != seed.mutatedParam);
            }
            if (const auto* call =
                    dynamic_cast<const CallExpr*>(expr)) {
                if (mentions(call->callee.get(), true)) {
                    return true;
                }
                for (const auto& arg : call->args) {
                    if (mentions(arg.get(), true)) {
                        return true;
                    }
                }
                return false;
            }
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(expr)) {
                return mentions(member->object.get(), true);
            }
            if (const auto* index =
                    dynamic_cast<const IndexExpr*>(expr)) {
                return mentions(index->object.get(), true) ||
                    mentions(index->index.get(), true);
            }
            if (const auto* tuple =
                    dynamic_cast<const TupleExpr*>(expr)) {
                for (const auto& element : tuple->elements) {
                    if (mentions(element.get(), derived)) {
                        return true;
                    }
                }
                return false;
            }
            if (const auto* array =
                    dynamic_cast<const ArrayExpr*>(expr)) {
                for (const auto& element : array->elements) {
                    if (mentions(element.get(), derived)) {
                        return true;
                    }
                }
                return false;
            }
            if (const auto* shape =
                    dynamic_cast<const ShapeInitExpr*>(expr)) {
                for (const auto& field : shape->fields) {
                    if (mentions(field.value.get(), derived)) {
                        return true;
                    }
                }
                return false;
            }
            if (const auto* borrow =
                    dynamic_cast<const BorrowExpr*>(expr)) {
                return mentions(borrow->target.get(), true);
            }
            return false;
        };
        const std::function<bool(const Expr*)> transfers =
            [&](const Expr* expr) -> bool {
            if (!expr || seed.sourceParam != seed.mutatedParam) {
                return false;
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(expr)) {
                return ident->name == seed.sourceParam;
            }
            if (const auto* tuple =
                    dynamic_cast<const TupleExpr*>(expr)) {
                for (const auto& element : tuple->elements) {
                    if (transfers(element.get())) {
                        return true;
                    }
                }
            }
            if (const auto* array =
                    dynamic_cast<const ArrayExpr*>(expr)) {
                for (const auto& element : array->elements) {
                    if (transfers(element.get())) {
                        return true;
                    }
                }
            }
            if (const auto* shape =
                    dynamic_cast<const ShapeInitExpr*>(expr)) {
                for (const auto& field : shape->fields) {
                    if (transfers(field.value.get())) {
                        return true;
                    }
                }
            }
            return false;
        };
        const std::function<void(
            const Expr*, std::unordered_set<std::string>&)>
            collectIdentKeys =
                [&](const Expr* expr,
                    std::unordered_set<std::string>& keys) {
                    if (!expr) {
                        return;
                    }
                    if (const auto* ident =
                            dynamic_cast<const IdentExpr*>(
                                expr)) {
                        if (!ident->backendBindingKey.empty()) {
                            keys.insert(
                                ident->backendBindingKey);
                        }
                        return;
                    }
                    if (const auto* tuple =
                            dynamic_cast<const TupleExpr*>(
                                expr)) {
                        for (const auto& element :
                             tuple->elements) {
                            collectIdentKeys(element.get(),
                                             keys);
                        }
                    } else if (const auto* array =
                                   dynamic_cast<
                                       const ArrayExpr*>(
                                       expr)) {
                        for (const auto& element :
                             array->elements) {
                            collectIdentKeys(element.get(),
                                             keys);
                        }
                    } else if (const auto* shape =
                                   dynamic_cast<
                                       const ShapeInitExpr*>(
                                       expr)) {
                        for (const auto& field :
                             shape->fields) {
                            collectIdentKeys(field.value.get(),
                                             keys);
                        }
                    }
                };
        const auto processReturn = [&](const Expr* value) {
            bool together = transfers(value);
            std::unordered_set<std::string> keys;
            collectIdentKeys(value, keys);
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(value)) {
                const auto found =
                    aggregateBindings.find(ident->name);
                if (found != aggregateBindings.end()) {
                    together = true;
                    keys.insert(found->second.begin(),
                                found->second.end());
                }
            }
            if (mentions(value, false) && !together) {
                returnDerivedEscapes = true;
            }
            if (together) {
                returnTransfersOwner = true;
                excusedCarrierKeys.insert(keys.begin(),
                                          keys.end());
            }
        };
        const std::function<void(const BlockStmt*)> walk =
            [&](const BlockStmt* block) {
                if (!block) {
                    return;
                }
                for (size_t i = 0;
                     i < block->statements.size(); ++i) {
                    const Stmt* stmt =
                        block->statements[i].get();
                    const bool last =
                        i + 1 == block->statements.size();
                    if (const auto* binding =
                            dynamic_cast<const BindingStmt*>(
                                stmt)) {
                        if (binding->value &&
                            transfers(binding->value.get())) {
                            std::unordered_set<std::string>
                                keys;
                            collectIdentKeys(
                                binding->value.get(), keys);
                            if (!binding->backendBindingKey
                                     .empty()) {
                                keys.insert(
                                    binding
                                        ->backendBindingKey);
                            }
                            aggregateBindings[binding->name] =
                                keys;
                        }
                    } else if (const auto* ret =
                                   dynamic_cast<
                                       const ReturnStmt*>(
                                       stmt)) {
                        processReturn(ret->value.get());
                    } else if (const auto* exprStmt =
                                   dynamic_cast<const ExprStmt*>(
                                       stmt)) {
                        if (last) {
                            processReturn(exprStmt->expr.get());
                        }
                    } else if (const auto* ifStmt =
                                   dynamic_cast<const IfStmt*>(
                                       stmt)) {
                        walk(ifStmt->thenBlock.get());
                        walk(ifStmt->elseBlock.get());
                    } else if (const auto* pick =
                                   dynamic_cast<const PickStmt*>(
                                       stmt)) {
                        for (const auto& branch :
                             pick->branches) {
                            walk(branch.body.get());
                        }
                    }
                }
            };
        walk(fn->body.get());
    }
    const bool sourceEscapes =
        seed.mutationAny || returnDerivedEscapes ||
        (escapingUseNames.contains(seed.sourceParam) &&
         !(returnTransfersOwner && !returnDerivedEscapes));
    for (const BorrowToken& active :
         mutatedIt->second.activeBorrows) {
        const bool descended =
            std::find(active.reborrowAncestorIds.begin(),
                      active.reborrowAncestorIds.end(),
                      activeProvParamSeedBorrowId) !=
                active.reborrowAncestorIds.end();
        if ((sourceEscapes &&
             active.borrowId == activeProvParamSeedBorrowId) ||
            (descended &&
             active.carrierBindingKey !=
                 activeProvParamCarrierKey &&
             !excusedCarrierKeys.count(
                 active.carrierBindingKey))) {
            reportError(
                fn->body.get(),
                "Cannot change `" + seed.mutatedParam +
                    "` while a closure that borrows it is "
                    "still alive. Hint: finish using the "
                    "closure first, or capture the owning "
                    "value itself instead of a view of it.");
            return;
        }
    }
}

namespace {

std::string provParamMessage(const std::string& owner) {
    // No "mov" substring: the diagnostic code is derived
    // from the message and this conflict is CAT0202.
    return "Cannot change `" + owner +
        "` while a closure that borrows it is still "
        "alive. Hint: the callee may change `" + owner +
        "` before calling the closure, so pass a "
        "different owner, finish using the closure "
        "first, or capture the owning value itself "
        "instead of a view of it.";
}

} // namespace

// Decide every alias one call recorded. A local callee
// body is rechecked with the alias seeded (exact); an
// imported callee's proven conflict pairs decide; a
// contract dispatch resolves to its one admitted
// implementation when the instantiation names it; a
// closure/foreign/builtin callee with no proven summary
// rejects the alias conservatively.
void OwnershipChecker::provParamCheckCall(
    CallExpr* call, const FunctionSignature* signature,
    const std::optional<MethodSignature>& methodSignature,
    const ProvParamCallFrame& frame) {
    if (!call || frame.aliases.empty()) {
        return;
    }
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    const auto bindings =
        sig ? claimCallTypeBindings(call, sig, methodSignature)
            : std::unordered_map<std::string, ResolvedType>{};
    for (const ProvParamAlias& alias : frame.aliases) {
        const bool usedAfter =
            provParamSourceUsedAfter(call, frame, alias);
        bool conflict = false;
        bool decided = false;
        // A proven keeping store (`stash(m, ref mut
        // makers)`, `makers.push(m)`) already retargeted
        // the element's guard to the mutated container:
        // the element is stored, not changed or dropped,
        // and the container freezes until the carrier's
        // last use, so this alias is exact and the
        // callee recheck (which cannot see the guard)
        // must not re-report it.
        for (const auto& [entryCall, entryElement,
                          entryContainer] :
             storedSiblingExemptions) {
            if (entryCall != call ||
                entryElement !=
                    alias.candidate.rootBindingIdentity) {
                continue;
            }
            for (const auto& [name, state] : varStates) {
                (void)name;
                if (state.bindingIdentity !=
                    entryContainer) {
                    continue;
                }
                for (const BorrowToken& active :
                     state.activeBorrows) {
                    if (active.storedElementGuard) {
                        decided = true;
                    }
                }
            }
        }
        if (!decided && sig && !sig->identity.empty()) {
            const auto declIt =
                fnDeclsByIdentity.find(sig->identity);
            if (declIt != fnDeclsByIdentity.end() &&
                declIt->second->body) {
                conflict = provParamRecheck(
                    declIt->second, sig, alias, frame, bindings) ||
                    (usedAfter &&
                     provParamRecheck(declIt->second, sig, alias,
                                      frame, bindings, true));
                decided = true;
            }
        }
        if (!decided && methodSignature.has_value() &&
            (!methodSignature->contractName.empty() ||
             !methodSignature->contractIdentity.empty())) {
            // Bound dispatch: resolve the one admitted
            // implementation at this instantiation, the
            // same unique-match rule claim summaries use.
            if (const auto* member = dynamic_cast<MemberExpr*>(
                    call->callee.get())) {
                ResolvedType receiver =
                    typeOfExpr(member->object.get());
                receiver = substituteType(receiver, claimTypeBindings);
                receiver = substituteType(receiver, bindings);
                if (!receiver.isGeneric && !receiver.isUnknown()) {
                    const std::string suffix =
                        "." + member->member;
                    std::map<std::string,
                             std::pair<const FunctionSignature*,
                                       std::unordered_map<
                                           std::string,
                                           ResolvedType>>>
                        matches;
                    if (semantic) {
                        for (const auto& [key, candidate] :
                             semantic->result().functionsByName) {
                            if (candidate.identity.empty() ||
                                key.size() <= suffix.size() ||
                                key.compare(key.size() -
                                                suffix.size(),
                                            suffix.size(),
                                            suffix) != 0 ||
                                !candidate.receiverType
                                     .has_value()) {
                                continue;
                            }
                            const bool sameContract =
                                !methodSignature
                                         ->contractIdentity
                                         .empty() &&
                                        !candidate.contractIdentity
                                             .empty()
                                    ? methodSignature
                                              ->contractIdentity ==
                                          candidate.contractIdentity
                                    : methodSignature
                                              ->contractName ==
                                          candidate.contractName;
                            if (!sameContract) {
                                continue;
                            }
                            std::unordered_map<std::string,
                                               ResolvedType>
                                bound;
                            if (!matchPattern(
                                    *candidate.receiverType,
                                    receiver, bound)) {
                                continue;
                            }
                            matches.emplace(
                                candidate.identity,
                                std::make_pair(&candidate,
                                               bound));
                        }
                    }
                    if (matches.size() == 1) {
                        const auto& [implSig, bound] =
                            matches.begin()->second;
                        const auto declIt = fnDeclsByIdentity.find(
                            implSig->identity);
                        if (declIt != fnDeclsByIdentity.end() &&
                            declIt->second->body) {
                            conflict = provParamRecheck(
                                declIt->second, implSig, alias,
                                frame, bound) ||
                                (usedAfter &&
                                 provParamRecheck(
                                     declIt->second, implSig,
                                     alias, frame, bound, true));
                            decided = true;
                        } else if (implSig->fnConflictProven) {
                            conflict = provParamSummaryConflict(
                                implSig, alias, usedAfter);
                            decided = true;
                        }
                    }
                }
            }
        }
        if (!decided && sig && sig->fnConflictProven &&
            !sig->externalInfo.has_value()) {
            conflict =
                provParamSummaryConflict(sig, alias, usedAfter);
            decided = true;
        }
        if (!decided &&
            ((alias.candidate.storedElementGuard &&
              methodSignature.has_value() &&
              methodSignature->isBuiltin &&
              (methodSignature->name == "push" ||
               methodSignature->name == "alloc")) ||
             (alias.candidate.rootBindingIdentity ==
                  alias.mutatedPlace.rootBindingIdentity &&
              [&] {
                  for (const auto& entry :
                       storedSiblingExemptions) {
                      if (std::get<0>(entry) == call &&
                          std::get<1>(entry) ==
                              alias.mutatedPlace
                                  .rootBindingIdentity) {
                          return true;
                      }
                  }
                  return false;
              }()) ||
             // A proven helper store (`stash(m, ref mut
             // makers)`): the candidate still names the
             // element, the mutated place is the
             // container the guard retargeted to, and
             // that container now holds the carrier's
             // stored-element guard, so the element is
             // stored, not changed or dropped.
             ([&] {
                  for (const auto& entry :
                       storedSiblingExemptions) {
                      if (std::get<0>(entry) == call &&
                          std::get<1>(entry) ==
                              alias.candidate
                                  .rootBindingIdentity) {
                          return true;
                      }
                  }
                  return false;
              }() &&
              [&] {
                  for (const auto& [name, state] :
                       varStates) {
                      (void)name;
                      if (state.bindingIdentity !=
                          alias.mutatedPlace
                              .rootBindingIdentity) {
                          continue;
                      }
                      for (const BorrowToken& active :
                           state.activeBorrows) {
                          if (active.storedElementGuard &&
                              active.carrierBindingKey ==
                                  alias.candidate
                                      .carrierBindingKey) {
                              return true;
                          }
                      }
                  }
                  return false;
              }()))) {
            // A growth store (`makers.push(m)`) whose
            // element guard retargeted to the local
            // container: the element is stored, not
            // changed or dropped, and the container now
            // freezes until the carrier's last use, so
            // the alias is decided exactly. Growth into
            // the very container a stored-element guard
            // freezes (`fs.push(f)` after `fs.push(m)`)
            // likewise only copies element headers.
            conflict = false;
            decided = true;
        }
        if (!decided) {
            // No body and no proven summary: the callee
            // may change the owner before calling the
            // closure. A builtin storing method is the
            // one exact exception decided by its own
            // guard adoption when the receiver is a
            // different owner, which is not an alias.
            conflict = true;
        }
        if (conflict) {
            reportError(call,
                        provParamMessage(
                            alias.candidate.rootName));
        }
    }
}

void OwnershipChecker::provParamCheckClosureCall(
    CallExpr* call, const ProvParamCallFrame& frame) {
    // The closure body is unknown at the call: an alias
    // between a closure-carrying input and a changeable
    // input rejects conservatively.
    for (const ProvParamAlias& alias : frame.aliases) {
        reportError(call,
                    provParamMessage(alias.candidate.rootName));
    }
}

void OwnershipChecker::provParamCheckBinary(
    BinaryExpr* binary, const ProvParamCallFrame& frame) {
    if (!binary || frame.aliases.empty()) {
        return;
    }
    const FunctionSignature* signature =
        resolveOperatorSignature(binary);
    for (const ProvParamAlias& alias : frame.aliases) {
        const bool usedAfter =
            provParamSourceUsedAfter(binary, frame, alias);
        bool conflict = true;
        if (signature && !signature->identity.empty()) {
            const auto declIt =
                fnDeclsByIdentity.find(signature->identity);
            if (declIt != fnDeclsByIdentity.end() &&
                declIt->second->body) {
                conflict = provParamRecheck(
                    declIt->second, signature, alias, frame, {}) ||
                    (usedAfter &&
                     provParamRecheck(declIt->second, signature,
                                      alias, frame, {}, true));
            } else if (signature->fnConflictProven &&
                       !signature->externalInfo.has_value()) {
                conflict = provParamSummaryConflict(
                    signature, alias, usedAfter);
            }
        }
        if (conflict) {
            reportError(binary,
                        provParamMessage(
                            alias.candidate.rootName));
        }
    }
}

bool OwnershipChecker::provParamSummaryConflict(
    const FunctionSignature* sig,
    const ProvParamAlias& alias, bool sourceUsedAfter) const {
    std::vector<std::string> candidateRelative;
    if (pathIsPrefix(alias.mutatedPlace.accessPath,
                     alias.candidate.accessPath)) {
        candidateRelative.assign(
            alias.candidate.accessPath.begin() +
                static_cast<long>(
                    alias.mutatedPlace.accessPath.size()),
            alias.candidate.accessPath.end());
    }
    if (sourceUsedAfter) {
        const auto mutated =
            sig->fnMutatedPaths.find(alias.mutatedInput);
        if (mutated != sig->fnMutatedPaths.end()) {
            for (const auto& path : mutated->second) {
                if (pathsOverlap(candidateRelative, path)) {
                    return true;
                }
            }
        }
    }
    for (const auto& pair : sig->fnConflictPairs) {
        if (pair.source != alias.sourceInput ||
            pair.mutated != alias.mutatedInput) {
            continue;
        }
        // The body changes the mutated input at
        // `mutatedPath` inside that input; the closure
        // borrows the candidate place relative to the
        // same input. Disjoint fields stay legal.
        if (pathsOverlap(candidateRelative, pair.mutatedPath)) {
            return true;
        }
    }
    return false;
}

// Recheck a local callee body with the alias seeded.
// The body is first rechecked without the seed: its own
// diagnostics are the definition's, not this call's.
// Only diagnostics the seed adds are the pair conflict,
// reported once at the call site by the caller.
bool OwnershipChecker::provParamRecheck(
    FnDecl* callee, const FunctionSignature* sig,
    const ProvParamAlias& alias,
    const ProvParamCallFrame& frame,
    const std::unordered_map<std::string, ResolvedType>&
        bindings,
    bool mutationAny) {
    if (!callee || !callee->body ||
        alias.sourceInput >= callee->params.size() ||
        alias.mutatedInput >= callee->params.size()) {
        return true;
    }
    std::vector<std::string> relativePath;
    if (pathIsPrefix(alias.mutatedPlace.accessPath,
                     alias.candidate.accessPath)) {
        relativePath.assign(
            alias.candidate.accessPath.begin() +
                static_cast<long>(
                    alias.mutatedPlace.accessPath.size()),
            alias.candidate.accessPath.end());
    }
    std::string key = sig ? sig->identity : callee->name;
    key += "|" + std::to_string(alias.sourceInput) + "|" +
        std::to_string(alias.mutatedInput) + "|" +
        joinPath(relativePath) +
        (mutationAny ? "|any" : "");
    for (const auto& [name, type] : bindings) {
        key += "|T:" + name + "=" + type.describeQualified();
    }
    if (provParamRecheckVisited.contains(key)) {
        // A recursive call with the same alias: the outer
        // body check decides it.
        return false;
    }
    if (provParamRecheckCount >= 512) {
        return true;
    }
    provParamRecheckVisited.insert(key);
    ++provParamRecheckCount;

    ProvParamSeed seed;
    seed.sourceParam = callee->params[alias.sourceInput].name;
    seed.mutatedParam = callee->params[alias.mutatedInput].name;
    seed.relativePath = relativePath;
    if (alias.sourceInput < frame.inputTypes.size()) {
        seed.sourceType = frame.inputTypes[alias.sourceInput];
    }
    if (alias.mutatedInput < frame.inputTypes.size()) {
        seed.mutatedType = frame.inputTypes[alias.mutatedInput];
        seed.mutatedOwned = seed.mutatedType.isOwned() &&
            !plainScalarType(seed.mutatedType);
    }
    seed.mutationAny = mutationAny;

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
    const size_t savedLoopDepth = loopDepth;
    const size_t savedClosureBodyDepth = closureBodyDepth;
    const size_t savedDeadDepth = deadBranchDepth;
    const auto savedTypeBindings = claimTypeBindings;
    const auto savedDeferStack = provParamDeferStack;
    const auto savedActiveSeed = activeProvParamSeed;
    const std::string savedActiveKey = activeProvParamCarrierKey;
    const size_t savedActiveBorrowId =
        activeProvParamSeedBorrowId;
    const size_t savedDiagnosticCount = diagnostics.size();

    const auto runBody = [&](bool seeded) {
        pendingParamClaimSeed.clear();
        pendingParamHeldClaimSeed.clear();
        pendingTypeBindingSeed = bindings;
        pendingLiveClaimRoots.clear();
        pendingProvParamSeed =
            seeded ? std::optional<ProvParamSeed>(seed)
                   : std::nullopt;
        provParamDeferStack.clear();
        checkFnDecl(callee);
        std::vector<std::string> added;
        for (size_t i = savedDiagnosticCount;
             i < diagnostics.size(); ++i) {
            const Diagnostic& diagnostic = diagnostics[i];
            added.push_back(
                std::to_string(diagnostic.span.line) + ":" +
                std::to_string(diagnostic.span.column) + ":" +
                diagnostic.message);
        }
        diagnostics.resize(savedDiagnosticCount);
        return added;
    };

    const std::vector<std::string> baseline = runBody(false);

    const std::string carrierKey =
        "provparam:" + seed.sourceParam + ":" +
        seed.mutatedParam + joinPath(seed.relativePath);
    std::vector<IdentExpr*> tagged;
    tagParamUses(callee->body.get(), seed.sourceParam,
                 carrierKey, tagged);
    const std::vector<std::string> seeded = runBody(true);
    for (IdentExpr* ident : tagged) {
        ident->backendBindingKey.clear();
    }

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
    loopDepth = savedLoopDepth;
    closureBodyDepth = savedClosureBodyDepth;
    deadBranchDepth = savedDeadDepth;
    claimTypeBindings = savedTypeBindings;
    provParamDeferStack = savedDeferStack;
    activeProvParamSeed = savedActiveSeed;
    activeProvParamCarrierKey = savedActiveKey;
    activeProvParamSeedBorrowId = savedActiveBorrowId;
    pendingProvParamSeed.reset();

    const std::unordered_set<std::string> baselineSet(
        baseline.begin(), baseline.end());
    for (const std::string& diagnostic : seeded) {
        if (!baselineSet.contains(diagnostic)) {
            return true;
        }
    }
    return false;
}

// True when the source value may be used after this
// call in the caller: its root binding's last use is
// after the call, it escapes, or it was defined outside
// the loop this call sits in (the next iteration uses
// it again). A temporary source ends with the call.
bool OwnershipChecker::provParamSourceUsedAfter(
    const AstNode* call, const ProvParamCallFrame& frame,
    const ProvParamAlias& alias) const {
    if (!call || alias.sourceInput >= frame.inputs.size()) {
        return false;
    }
    const Expr* root = frame.inputs[alias.sourceInput];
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
    const auto* ident = dynamic_cast<const IdentExpr*>(root);
    if (!ident) {
        return false;
    }
    // An escaping use of the root is this call itself
    // when the value moves into the callee; only a use
    // after the call (or the next loop iteration) keeps
    // the source alive past it. A clone guard adopted
    // by another carrier before the call conflicts at
    // the `ref mut` acquisition itself, undeferred.
    const auto stateIt = varStates.find(ident->name);
    if (stateIt != varStates.end() &&
        stateIt->second.definedLoopDepth < loopDepth) {
        return true;
    }
    const auto lastUse = lastUseByName.find(ident->name);
    if (lastUse == lastUseByName.end() ||
        !lastUse->second.isValid() || !call->span.isValid()) {
        return false;
    }
    // The call span names the callee only; the inputs
    // extend past it. A last use at or before the end of
    // the last input is this call's own use.
    int endLine = call->span.line;
    int endColumn = call->span.column + call->span.length;
    for (const Expr* input : frame.inputs) {
        if (input && input->span.isValid() &&
            (input->span.line > endLine ||
             (input->span.line == endLine &&
              input->span.column + input->span.length >
                  endColumn))) {
            endLine = input->span.line;
            endColumn = input->span.column + input->span.length;
        }
    }
    if (lastUse->second.line != endLine) {
        return lastUse->second.line > endLine;
    }
    return lastUse->second.column > endColumn;
}

} // namespace claw::frontend
