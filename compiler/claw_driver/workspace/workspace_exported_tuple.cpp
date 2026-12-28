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


bool ExportedSummaryWalk::provenIndependentTuple(const FnDecl* fn) {
    if (!fn || !fn->body ||
        returnPattern.name != "Tuple") {
        return false;
    }
    TupleEnv env;
    for (const auto& [name, pattern] : inputs) {
        (void)pattern;
        Relation relation;
        relation.isParameter = true;
        relation.depends.insert(name);
        env.relations[name] = relation;
    }
    const std::function<Relation(const Expr*)> classify =
        [&](const Expr* node) -> Relation {
        Relation relation;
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
            const auto found =
                env.relations.find(ident->name);
            if (found != env.relations.end()) {
                return found->second;
            }
            if (context.functions.count(ident->name) ||
                context.importedFunctions.count(
                    ident->name)) {
                return relation;
            }
            relation.unknown = true;
            return relation;
        }
        if (dynamic_cast<const MemberExpr*>(node) ||
            dynamic_cast<const IndexExpr*>(node)) {
            const IdentExpr* root = rootIdent(node);
            if (!root) {
                relation.unknown = true;
                return relation;
            }
            relation.extractionRoot = root->name;
            relation.depends.insert(root->name);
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
                    return classify(
                        call->args[0].get());
                }
                if (!context.functions.count(
                        calleeIdent->name) &&
                    !context.importedFunctions.count(
                        calleeIdent->name)) {
                    relation.depends.insert(
                        calleeIdent->name);
                    const auto found = env.relations.find(
                        calleeIdent->name);
                    if (found != env.relations.end()) {
                        relation.depends.insert(
                            found->second.depends
                                .begin(),
                            found->second.depends.end());
                        relation.unknown =
                            found->second.unknown;
                    }
                }
            } else if (const IdentExpr* root =
                           rootIdent(
                               call->callee.get())) {
                relation.depends.insert(root->name);
            }
            for (const auto& arg : call->args) {
                if (const IdentExpr* root =
                        rootIdent(arg.get())) {
                    const auto found =
                        env.relations.find(root->name);
                    if (found != env.relations.end()) {
                        relation.depends.insert(
                            root->name);
                    }
                } else if (dynamic_cast<const CallExpr*>(
                               arg.get())) {
                    const Relation inner =
                        classify(arg.get());
                    relation.depends.insert(
                        inner.depends.begin(),
                        inner.depends.end());
                    relation.unknown =
                        relation.unknown ||
                        inner.unknown;
                }
            }
            return relation;
        }
        std::vector<const Expr*> tails;
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            tails.push_back(
                tailOf(ifExpr->thenBlock.get()));
            tails.push_back(
                tailOf(ifExpr->elseBlock.get()));
        } else if (const auto* pick =
                       dynamic_cast<const PickExpr*>(
                           node)) {
            for (const PickBranch& branch :
                 pick->branches) {
                tails.push_back(
                    tailOf(branch.body.get()));
            }
        }
        if (!tails.empty()) {
            for (const Expr* tail : tails) {
                const Relation branch = classify(tail);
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
            std::vector<Relation> relations;
            std::vector<std::string> names;
            size_t fnDeep = 0;
            for (size_t i = 0;
                 i < tuple->elements.size(); ++i) {
                const bool elementFnDeep =
                    i < returnPattern.params.size() &&
                    fnDeepPattern(
                        returnPattern.params[i]);
                if (!elementFnDeep) {
                    continue;
                }
                ++fnDeep;
                if (returnPattern.params[i].name !=
                    "Fn") {
                    return false;
                }
                relations.push_back(classify(
                    tuple->elements[i].get()));
                const auto* ident =
                    dynamic_cast<const IdentExpr*>(
                        tuple->elements[i].get());
                names.push_back(
                    ident ? ident->name
                          : std::string{});
            }
            if (fnDeep < 2) {
                return true;
            }
            for (size_t i = 0; i < relations.size();
                 ++i) {
                for (size_t j = i + 1;
                     j < relations.size(); ++j) {
                    const Relation& left = relations[i];
                    const Relation& right =
                        relations[j];
                    if (left.unknown || right.unknown ||
                        (left.isParameter &&
                         right.isParameter) ||
                        (!names[i].empty() &&
                         names[i] == names[j]) ||
                        (!names[j].empty() &&
                         left.depends.count(names[j])) ||
                        (!names[i].empty() &&
                         right.depends.count(names[i])) ||
                        (!left.extractionRoot.empty() &&
                         left.extractionRoot ==
                             right.extractionRoot)) {
                        return false;
                    }
                }
            }
            return true;
        }
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(node)) {
            return env.provenTuples.count(ident->name) !=
                0;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                const auto found =
                    env.closurePairs.find(
                        calleeIdent->name);
                if (found != env.closurePairs.end()) {
                    return found->second;
                }
            }
            const std::vector<Candidate> candidates =
                candidatesOf(call);
            if (candidates.empty()) {
                return false;
            }
            for (const Candidate& candidate :
                 candidates) {
                if (candidate.isImported) {
                    if (!candidate
                             .importedIndependent) {
                        return false;
                    }
                    continue;
                }
                if (!candidate.fn ||
                    visited.count(candidate.identity)) {
                    return false;
                }
                ExportedSummaryWalk next =
                    forCandidate(candidate);
                next.visited.insert(candidate.identity);
                if (!next.provenIndependentTuple(
                        candidate.fn)) {
                    return false;
                }
            }
            return true;
        }
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            return valueProven(
                       tailOf(ifExpr->thenBlock.get())) &&
                valueProven(
                    tailOf(ifExpr->elseBlock.get()));
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(node)) {
            if (pick->branches.empty()) {
                return false;
            }
            for (const PickBranch& branch :
                 pick->branches) {
                if (!valueProven(
                        tailOf(branch.body.get()))) {
                    return false;
                }
            }
            return true;
        }
        return false;
    };
    const auto recordBinding =
        [&](TupleEnv& state, const std::string& name,
            const Expr* value) {
            if (name.empty() || name == "_") {
                return;
            }
            if (value &&
                dynamic_cast<const TupleExpr*>(value)) {
                if (valueProven(value)) {
                    state.provenTuples.insert(name);
                } else {
                    state.provenTuples.erase(name);
                }
            } else if (value &&
                       dynamic_cast<const CallExpr*>(
                           value)) {
                // A forwarding call result bound first:
                // proven exactly when the call is.
                if (valueProven(value)) {
                    state.provenTuples.insert(name);
                } else {
                    state.provenTuples.erase(name);
                }
            }
            Relation relation = classify(value);
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(
                        value)) {
                relation.depends.insert(ident->name);
                if (state.provenTuples.count(
                        ident->name)) {
                    state.provenTuples.insert(name);
                }
            }
            const auto existing =
                state.relations.find(name);
            if (existing != state.relations.end() &&
                existing->second.isParameter) {
                relation.isParameter = true;
            }
            state.relations[name] = relation;
            bool pairProven = false;
            if (const auto* literal =
                    dynamic_cast<const ClosureExpr*>(
                        value)) {
                ExportedSummaryWalk next = *this;
                next.inputs.clear();
                for (const ClosureParam& param :
                     literal->params) {
                    ResolvedType pattern;
                    pattern.name = "Unknown";
                    next.inputs[param.name] = pattern;
                }
                // The closure body's tuple return is
                // judged against the same return
                // pattern; its captures are relations
                // of this body, recorded through the
                // dependency names classify reads.
                TupleEnv closureEnv;
                for (const auto& [inputName, pattern] :
                     next.inputs) {
                    (void)pattern;
                    Relation paramRelation;
                    paramRelation.isParameter = true;
                    paramRelation.depends.insert(
                        inputName);
                    closureEnv.relations[inputName] =
                        paramRelation;
                }
                (void)closureEnv;
                pairProven =
                    next.provenIndependentTupleBody(
                        literal->bodyExpr.get(),
                        literal->bodyBlock.get());
            } else if (const auto* ident =
                           dynamic_cast<
                               const IdentExpr*>(value)) {
                const auto found =
                    state.closurePairs.find(ident->name);
                pairProven =
                    found != state.closurePairs.end() &&
                    found->second;
            }
            const auto pairIt =
                state.closurePairs.find(name);
            state.closurePairs[name] =
                pairIt == state.closurePairs.end()
                    ? pairProven
                    : (pairIt->second && pairProven);
        };
    return walkBody<TupleEnv>(
        fn, nullptr, fn->body.get(), env, recordBinding,
        [](TupleEnv& state, const std::string& name) {
            Relation relation;
            relation.unknown = true;
            state.relations[name] = relation;
            state.provenTuples.erase(name);
        },
        [](TupleEnv& state,
           const std::vector<std::string>& names,
           const Expr*) {
            for (const std::string& name : names) {
                Relation relation;
                relation.unknown = true;
                state.relations[name] = relation;
                state.provenTuples.erase(name);
            }
        },
        [](TupleEnv& state, const TupleEnv& branch) {
            for (const auto& [name, relation] :
                 branch.relations) {
                Relation& slot = state.relations[name];
                slot.unknown =
                    slot.unknown || relation.unknown;
                slot.isParameter = slot.isParameter ||
                    relation.isParameter;
                slot.depends.insert(
                    relation.depends.begin(),
                    relation.depends.end());
                if (slot.extractionRoot.empty()) {
                    slot.extractionRoot =
                        relation.extractionRoot;
                } else if (slot.extractionRoot !=
                           relation.extractionRoot) {
                    slot.depends.insert(
                        relation.extractionRoot);
                }
            }
            std::unordered_set<std::string> kept;
            for (const std::string& name :
                 state.provenTuples) {
                if (branch.provenTuples.count(name)) {
                    kept.insert(name);
                }
            }
            state.provenTuples = std::move(kept);
            for (const auto& [name, proven] :
                 branch.closurePairs) {
                const auto found =
                    state.closurePairs.find(name);
                state.closurePairs[name] =
                    found == state.closurePairs.end()
                        ? proven
                        : (found->second && proven);
            }
        },
        valueProven);
}


// Closure-literal maker body: same proof with the
// closure parameters as inputs. The return pattern
// is the enclosing declaration's, which is the tuple
// shape the maker must yield for the pair proof to
// matter at the call.
bool ExportedSummaryWalk::provenIndependentTupleBody(
    const Expr* bodyExpr, const BlockStmt* bodyBlock) {
    // Reuse the declaration proof by wrapping the
    // body in a synthetic walk: relations start from
    // the closure parameters in `inputs`.
    FnDecl synthetic;
    synthetic.body = nullptr;
    TupleEnv env;
    for (const auto& [name, pattern] : inputs) {
        (void)pattern;
        Relation relation;
        relation.isParameter = true;
        relation.depends.insert(name);
        env.relations[name] = relation;
    }
    // Only a direct tuple/if/pick tail is proven
    // here; statement bodies stay conservative in
    // the exported walk (the local checker proves
    // those from the body it owns).
    (void)env;
    (void)synthetic;
    if (bodyExpr) {
        // A tuple literal of closure literals whose
        // captures do not name each other: the
        // elements have no binding names, so only an
        // unknown element can break independence.
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(
                    bodyExpr)) {
            size_t fnDeep = 0;
            for (size_t i = 0;
                 i < tuple->elements.size(); ++i) {
                if (i < returnPattern.params.size() &&
                    fnDeepPattern(
                        returnPattern.params[i])) {
                    ++fnDeep;
                    if (!dynamic_cast<
                            const ClosureExpr*>(
                            tuple->elements[i].get())) {
                        return false;
                    }
                }
            }
            return fnDeep >= 2;
        }
    }
    (void)bodyBlock;
    return false;
}
} // namespace workspace_detail

} // namespace claw::workspace
