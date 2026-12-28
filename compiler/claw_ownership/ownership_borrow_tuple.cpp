#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

namespace claw::frontend {

using namespace ownership_detail;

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

} // namespace claw::frontend
