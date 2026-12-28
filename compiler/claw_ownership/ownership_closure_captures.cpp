#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

namespace claw::frontend {

using namespace ownership_detail;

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

} // namespace claw::frontend
