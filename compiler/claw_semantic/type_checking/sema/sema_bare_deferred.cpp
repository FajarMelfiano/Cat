#include "claw_semantic/type_checking/sema/sema_bare_names_internal.h"
#include "claw_semantic/type_checking/numeric_literals.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cctype>
#include <functional>

namespace claw::frontend {

using namespace sema_detail;

ResolvedType SemanticAnalyzer::resolveDeferredBareCase(
    Expr* expr, const std::vector<ResolvedType>& candidates,
    std::string_view context) {
    const auto it = deferredBareCaseExprs.find(expr);
    if (it == deferredBareCaseExprs.end()) {
        return makeUnknownType();
    }
    const DeferredBareCaseExpr record = it->second;
    deferredBareCaseExprs.erase(it);

    // Distinct concrete candidates, in first-seen order: a
    // Never branch determines nothing, an unknown branch
    // already carries its own root error, and a borrowed
    // sibling determines the owned case type it borrows.
    std::vector<ResolvedType> distinct;
    for (const ResolvedType& rawCandidate : candidates) {
        ResolvedType candidate =
            numeric_literals::normalizeInferredLiteralType(rawCandidate);
        if (candidate.isUnknown() || candidate.isOpaqueExternal() ||
            candidate.name == "Never") {
            continue;
        }
        if (candidate.viewKind == "ref" ||
            candidate.viewKind == "ref mut") {
            candidate.viewKind.clear();
            candidate.viewScope.clear();
            candidate.scopeName.clear();
            if (candidate.category == TypeCategory::View &&
                lookupChoiceForType(candidate)) {
                candidate.category = TypeCategory::Owned;
            }
        }
        if (std::none_of(distinct.begin(), distinct.end(),
                         [&candidate](const ResolvedType& seen) {
                             return sameType(seen, candidate);
                         })) {
            distinct.push_back(candidate);
        }
    }

    // The unique candidate matching the construct's outer
    // shape and declaring its bare cases determines it
    // (`Color` for `green`, `Vec[Color]` for `vec[green]`,
    // `Maybe[Color]` for `Some(green)`): the expected type
    // then reaches each case through the ordinary
    // propagation positions.
    std::vector<ResolvedType> determining;
    for (const ResolvedType& candidate : distinct) {
        if (bareCaseCandidateDetermines(expr, record.caseNames,
                                        candidate)) {
            determining.push_back(candidate);
        }
    }

    const auto analyzeInRecordContext =
        [this, &record](const ResolvedType* expected) {
            Scope* savedScope = scopes.currentScope();
            const int savedLexicalDepth = lexicalScopeDepth;
            const int savedConditionalDepth = conditionalDepth;
            const int savedRawDepth = rawDepth;
            const bool savedStatementCall = statementCallPending;
            const FnCategoryState savedCategories =
                snapshotFnCategories();
            scopes.restoreScope(record.scope);
            lexicalScopeDepth = record.lexicalDepth;
            conditionalDepth = record.conditionalDepth;
            rawDepth = record.rawDepth;
            statementCallPending = false;
            restoreFnCategories(record.fnCategories);
            const ResolvedType result = analyzeExpr(record.expr, expected);
            restoreFnCategories(savedCategories);
            scopes.restoreScope(savedScope);
            lexicalScopeDepth = savedLexicalDepth;
            conditionalDepth = savedConditionalDepth;
            rawDepth = savedRawDepth;
            statementCallPending = savedStatementCall;
            return result;
        };

    if (determining.size() == 1) {
        return analyzeInRecordContext(&determining.front());
    }


    // A closure whose result is a bare case, against one
    // sibling `fn` type whose return type does not declare
    // it: the same mismatch, naming the case's choice and
    // the sibling return type. The closure is then analyzed
    // against its own case's type so the body surfaces its
    // own errors without a second bare-case root.
    if (determining.empty() && distinct.size() == 1) {
        if (auto* closure = dynamic_cast<ClosureExpr*>(expr);
            closure && distinct.front().name == "Fn" &&
            !distinct.front().params.empty()) {
            std::vector<Expr*> results;
            collectClosureResultExprs(closure, results);
            std::set<std::string> paramNames;
            for (const auto& param : closure->params) {
                paramNames.insert(param.name);
            }
            std::string caseName;
            for (Expr* result : results) {
                const IdentExpr* resultHead =
                    dynamic_cast<const IdentExpr*>(result);
                if (!resultHead) {
                    if (const auto* resultCall =
                            dynamic_cast<const CallExpr*>(result)) {
                        resultHead = dynamic_cast<const IdentExpr*>(
                            resultCall->callee.get());
                    }
                }
                if (resultHead &&
                    !paramNames.contains(resultHead->name) &&
                    std::find(record.caseNames.begin(),
                              record.caseNames.end(),
                              resultHead->name) !=
                        record.caseNames.end()) {
                    caseName = resultHead->name;
                    break;
                }
            }
            if (!caseName.empty()) {
                std::vector<std::string> owners;
                for (const auto& [choiceName, info] :
                     analysisResult.choicesByName) {
                    if (!choiceName.empty() &&
                        std::isupper(static_cast<unsigned char>(
                            choiceName.front())) &&
                        info.variants.contains(caseName)) {
                        owners.push_back(choiceName);
                    }
                }
                std::sort(owners.begin(), owners.end());
                if (!owners.empty()) {
                    std::string ownerPhrase;
                    for (size_t i = 0; i < owners.size(); ++i) {
                        if (i != 0) {
                            ownerPhrase +=
                                i + 1 == owners.size() ? " and " : ", ";
                        }
                        ownerPhrase += "`" + owners[i] + "`";
                    }
                    const ResolvedType& candidate = distinct.front();
                    const ResolvedType& returnType =
                        candidate.params.back();
                    std::string message =
                        "`" + caseName + "` is a case of " +
                        (owners.size() == 1 ? "choice " : "choices ") +
                        ownerPhrase;
                    if (context == "generic") {
                        message +=
                            ", but this argument's type is inferred "
                            "as `" +
                            candidate.describeDiagnostic() +
                            "` from the other arguments or the "
                            "expected result. Hint: make this closure "
                            "return `" +
                            returnType.describeDiagnostic() + "`";
                    } else if (context == "collection") {
                        message +=
                            ", but the other elements produce `" +
                            candidate.describeDiagnostic() +
                            "`. Hint: make this closure return `" +
                            returnType.describeDiagnostic() + "`";
                    } else if (context == "return") {
                        message +=
                            ", but the other returns produce `" +
                            candidate.describeDiagnostic() +
                            "`. Hint: make this closure return `" +
                            returnType.describeDiagnostic() + "`";
                    } else {
                        message +=
                            ", but the other branches produce `" +
                            candidate.describeDiagnostic() +
                            "`. Hint: make this closure return `" +
                            returnType.describeDiagnostic() + "`";
                    }
                    if (const ChoiceInfo* returnInfo =
                            lookupChoiceForType(returnType)) {
                        message += " (its cases are " +
                                   joinNames(returnInfo->variantOrder) +
                                   ")";
                    }
                    message += ", or change the other side to return " +
                               (owners.size() == 1
                                    ? "`" + owners.front() + "`"
                                    : std::string("one of those choices")) +
                               ".";
                    reportError(expr, message, "CAT0101");
                    ResolvedType modified = candidate;
                    ResolvedType ownerType;
                    ownerType.name = owners.front();
                    ownerType.category = TypeCategory::Owned;
                    if (const ChoiceInfo* ownerInfo =
                            lookupChoice(owners.front())) {
                        for (const std::string& param :
                             ownerInfo->typeParams) {
                            ownerType.params.push_back(
                                makeUnknownType(param));
                        }
                    }
                    if (modified.params.size() - 1 ==
                        closure->params.size()) {
                        modified.params.back() = ownerType;
                        analyzeInRecordContext(&modified);
                    } else {
                        analyzeInRecordContext(nullptr);
                    }
                    analysisResult.exprTypes[expr] = makeUnknownType();
                    return makeUnknownType();
                }
            }
        }
    }

    // One candidate, and it does not declare the case: that is
    // a type mismatch naming both sides, not a missing
    // annotation. Only the direct case form gets the tailored
    // message; a nested form keeps the ordinary CAT0116 from
    // analyzing it without an expected type.
    const IdentExpr* head = dynamic_cast<const IdentExpr*>(expr);
    const CallExpr* directCall = dynamic_cast<const CallExpr*>(expr);
    if (!head && directCall) {
        head = dynamic_cast<const IdentExpr*>(directCall->callee.get());
    }
    const bool directCase =
        head && std::find(record.caseNames.begin(), record.caseNames.end(),
                          head->name) != record.caseNames.end() &&
        (dynamic_cast<const IdentExpr*>(expr) != nullptr ||
         directCall != nullptr);
    if (determining.empty() && distinct.size() == 1 && directCase) {
        std::vector<std::string> owners;
        for (const auto& [choiceName, info] : analysisResult.choicesByName) {
            if (!choiceName.empty() &&
                std::isupper(static_cast<unsigned char>(choiceName.front())) &&
                info.variants.contains(head->name)) {
                owners.push_back(choiceName);
            }
        }
        std::sort(owners.begin(), owners.end());
        std::string ownerPhrase;
        for (size_t i = 0; i < owners.size(); ++i) {
            if (i != 0) {
                ownerPhrase += i + 1 == owners.size() ? " and " : ", ";
            }
            ownerPhrase += "`" + owners[i] + "`";
        }
        const ResolvedType& candidate = distinct.front();
        const std::string spelled =
            "`" + head->name + (directCall ? "(...)" : "") + "`";
        std::string message = spelled + " is a case of " +
            (owners.size() == 1 ? "choice " : "choices ") + ownerPhrase;
        std::string ownerType;
        if (owners.size() == 1) {
            ownerType = spelledChoiceType(owners.front(),
                                          lookupChoice(owners.front()));
        }
        if (context == "generic") {
            message += ", but this argument's type is inferred as `" +
                       candidate.describeDiagnostic() +
                       "` from the other arguments or the expected "
                       "result. Hint: pass a `" +
                       candidate.describeDiagnostic() + "` value here, or make the "
                       "other arguments and the expected result " +
                       (ownerType.empty()
                            ? "one of those choices"
                            : "`" + ownerType + "`") +
                       " so the case is constructed where that type is "
                       "expected.";
        } else {
            const bool collection = context == "collection";
            const bool returns = context == "return";
            message += collection
                ? ", but the other elements produce `"
                : returns ? ", but the other returns produce `"
                          : ", but the other branches produce `";
            message += candidate.describeDiagnostic() +
                       "`. Hint: make this " +
                       (collection ? "element"
                                   : returns ? "return" : "branch") +
                       " produce `" + candidate.describeDiagnostic() + "`";
            if (const ChoiceInfo* candidateInfo =
                    lookupChoiceForType(candidate)) {
                message += " (its cases are " +
                           joinNames(candidateInfo->variantOrder) + ")";
            }
            message += collection
                ? ", or change the other elements to "
                : returns ? ", or change the other returns to "
                          : ", or change the other branches to ";
            message += (ownerType.empty()
                            ? std::string("one of those choices")
                            : "`" + ownerType + "`") +
                       ".";
        }
        reportError(expr, message, "CAT0101");
        if (directCall) {
            // Surface the payload arguments' own errors; the
            // constructor itself is the mismatch above.
            analysisResult.exprTypes[directCall->callee.get()] =
                makeUnknownType(head->name);
            for (const auto& arg : directCall->args) {
                Scope* savedScope = scopes.currentScope();
                const int savedLexicalDepth = lexicalScopeDepth;
                const int savedConditionalDepth = conditionalDepth;
                const int savedRawDepth = rawDepth;
                const FnCategoryState savedCategories =
                    snapshotFnCategories();
                scopes.restoreScope(record.scope);
                lexicalScopeDepth = record.lexicalDepth;
                conditionalDepth = record.conditionalDepth;
                rawDepth = record.rawDepth;
                restoreFnCategories(record.fnCategories);
                analyzeExpr(arg.get());
                restoreFnCategories(savedCategories);
                scopes.restoreScope(savedScope);
                lexicalScopeDepth = savedLexicalDepth;
                conditionalDepth = savedConditionalDepth;
                rawDepth = savedRawDepth;
            }
        }
        analysisResult.exprTypes[expr] = makeUnknownType(head->name);
        return makeUnknownType(head->name);
    }

    // No determining candidate (no sibling binder, or two
    // sibling choices both declare the case): a construct
    // with no determining context of its own gets one
    // CAT0116 root naming its candidate type; a construct
    // with its own context (method receiver, `is`, comparison,
    // `Show` position, concrete call) goes through the
    // ordinary analysis, which determines or rejects it
    // there.
    if (deferredBareCaseSelfDetermining(expr)) {
        // The construct's own inner context already proves its
        // type (a nested collection with a concrete sibling, a
        // closure with a concrete sibling return, a receiver
        // selected by its method): plain analysis constructs
        // it, no annotation root on top.
        return analyzeInRecordContext(nullptr);
    }
    const bool withoutOwnContext =
        dynamic_cast<ClosureExpr*>(expr) ||
        dynamic_cast<ArrayExpr*>(expr) ||
        dynamic_cast<TupleExpr*>(expr) ||
        dynamic_cast<IfExpr*>(expr) ||
        dynamic_cast<PickExpr*>(expr) ||
        (directCall &&
         (isAnchorStaticConstructorCall(directCall->callee.get()) ||
          (head && !bareCaseOwners(head->name).empty()) ||
          (head && lookupFunctionSignature(head->name) &&
           !lookupFunctionSignature(head->name)
                ->typeParams.empty())));
    if (withoutOwnContext) {
        Scope* savedScope = scopes.currentScope();
        const int savedLexicalDepth = lexicalScopeDepth;
        const int savedConditionalDepth = conditionalDepth;
        const int savedRawDepth = rawDepth;
        const bool savedStatementCall = statementCallPending;
        const FnCategoryState savedCategories = snapshotFnCategories();
        scopes.restoreScope(record.scope);
        lexicalScopeDepth = record.lexicalDepth;
        conditionalDepth = record.conditionalDepth;
        rawDepth = record.rawDepth;
        statementCallPending = false;
        restoreFnCategories(record.fnCategories);
        ResolvedType withoutType;
        const bool handled =
            analyzeBareConstructWithoutContext(expr, withoutType);
        restoreFnCategories(savedCategories);
        scopes.restoreScope(savedScope);
        lexicalScopeDepth = savedLexicalDepth;
        conditionalDepth = savedConditionalDepth;
        rawDepth = savedRawDepth;
        statementCallPending = savedStatementCall;
        if (handled) {
            return withoutType;
        }
    }
    return analyzeInRecordContext(nullptr);
}


void SemanticAnalyzer::resolveDeferredBranchTails(
    const std::vector<Expr*>& tails,
    std::vector<ResolvedType>& branchTypes,
    std::string_view context) {
    std::vector<ResolvedType> candidates;
    for (size_t i = 0; i < tails.size() && i < branchTypes.size(); ++i) {
        if (tails[i] && deferredBareCaseEncountered(tails[i])) {
            continue;
        }
        candidates.push_back(branchTypes[i]);
    }
    std::vector<size_t> pending;
    for (size_t i = 0; i < tails.size() && i < branchTypes.size(); ++i) {
        if (!tails[i]) {
            continue;
        }
        if (!deferredBareCaseEncountered(tails[i])) {
            eraseDeferredBareCase(tails[i]);
            continue;
        }
        pending.push_back(i);
    }
    // Resolve in determination order, not source order: a
    // tail with a determining candidate, or a construct whose
    // own inner sibling determines it, resolves first and its
    // type joins the candidate pool for the remaining tails
    // (`if flag { if flag { make() } else { green } } else
    // { red }` and its mirror both resolve). Tails nothing
    // determines resolve last, with the CAT0116 tutor.
    while (!pending.empty()) {
        bool progressed = false;
        for (size_t at = 0; at < pending.size();) {
            const size_t i = pending[at];
            if (!deferredBareCaseHasDeterminingCandidate(tails[i],
                                                         candidates) &&
                !deferredBareCaseSelfDetermining(tails[i])) {
                ++at;
                continue;
            }
            const ResolvedType resolved =
                resolveDeferredBareCase(tails[i], candidates, context);
            branchTypes[i] = resolved;
            if (!resolved.isUnknown() && !resolved.isOpaqueExternal() &&
                resolved.name != "Never") {
                candidates.push_back(resolved);
            }
            pending.erase(pending.begin() +
                          static_cast<std::ptrdiff_t>(at));
            progressed = true;
        }
        if (!progressed) {
            break;
        }
    }
    const bool hasConcreteCandidate = std::any_of(
        candidates.begin(), candidates.end(),
        [](const ResolvedType& candidate) {
            return !candidate.isUnknown() &&
                   !candidate.isOpaqueExternal() &&
                   candidate.name != "Never";
        });
    bool reportedUndeterminedRoot = false;
    for (const size_t i : pending) {
        // Several deferred constructs that nothing determines
        // have one undetermined root per pool, not one
        // CAT0116 per construct: the first reports it, the
        // rest are analyzed
        // against their own first candidate only so payload
        // and nested errors still surface without a cascade.
        if (!hasConcreteCandidate && reportedUndeterminedRoot) {
            const DeferredBareCaseExpr record =
                deferredBareCaseExprs.at(tails[i]);
            eraseDeferredBareCase(tails[i]);
            const std::vector<ResolvedType> own =
                bareCaseConstructCandidates(tails[i]);
            if (!own.empty()) {
                Scope* savedScope = scopes.currentScope();
                const int savedLexicalDepth = lexicalScopeDepth;
                const int savedConditionalDepth = conditionalDepth;
                const int savedRawDepth = rawDepth;
                const FnCategoryState savedCategories =
                    snapshotFnCategories();
                scopes.restoreScope(record.scope);
                lexicalScopeDepth = record.lexicalDepth;
                conditionalDepth = record.conditionalDepth;
                rawDepth = record.rawDepth;
                restoreFnCategories(record.fnCategories);
                analyzeExpr(tails[i], &own.front());
                restoreFnCategories(savedCategories);
                scopes.restoreScope(savedScope);
                lexicalScopeDepth = savedLexicalDepth;
                conditionalDepth = savedConditionalDepth;
                rawDepth = savedRawDepth;
            }
            analysisResult.exprTypes[tails[i]] = makeUnknownType();
            branchTypes[i] = makeUnknownType();
            continue;
        }
        const ResolvedType resolved =
            resolveDeferredBareCase(tails[i], candidates, context);
        if (!hasConcreteCandidate && resolved.isUnknown()) {
            reportedUndeterminedRoot = true;
        }
        // A collection element stays unknown (its root error
        // is already reported); a branch tail becomes Never
        // for unification against the concrete sibling.
        branchTypes[i] = resolved.isUnknown() && hasConcreteCandidate &&
                context != "collection"
            ? makePlainType("Never")
            : resolved;
    }
}

// Bare-case scrutinee inference. The same expected-type rule
// as the sibling, generic-argument, and collection-element
// forms: a bare case is constructed where its expected type
// is already determined. For a `pick` scrutinee the branch
// patterns are that determination -- exactly one visible
// choice declaring every variant pattern and the scrutinee
// case -- and for a `try` operand the statement itself names
// the `Result`. Generic type arguments of that choice are
// bound from nested patterns and from the payload arguments
// (a bare payload case by its unique owner before the one
// analysis of the scrutinee, a concrete payload by its type
// after it), so `pick on(7) { on(v) { v } off { 0 } }` and
// `pick on(green) { on(red) { 1 } ... }` both determine
// their `Flag[...]`. No determining pattern, two candidate
// choices, or a type argument nothing binds stays the
// ordinary CAT0116 tutor (never a guess from the case name's
// uniqueness alone); a scrutinee case of another choice than
// the patterns is a CAT0101 mismatch naming both sides, and
// patterns that agree on no choice keep the CAT0108
// unknown-variant diagnostic against the anchored choice.

namespace sema_detail {

bool inferredTypeHasUnknownLeaf(const ResolvedType& type) {
    return type.isUnknown() ||
        std::any_of(type.params.begin(), type.params.end(),
                    inferredTypeHasUnknownLeaf);
}

// Fill unknown leaves of `slot` from `actual`; a concrete
// slot keeps its meaning on conflict (the analysis against
// it reports the mismatch), so this never invents a type.
void mergeInferredType(ResolvedType& slot, const ResolvedType& actual) {
    if (actual.isUnknown() || actual.isOpaqueExternal()) {
        return;
    }
    if (slot.isUnknown()) {
        slot = actual;
        return;
    }
    if (slot.name != actual.name ||
        slot.params.size() != actual.params.size() ||
        (!slot.nominalIdentity.empty() &&
         !actual.nominalIdentity.empty() &&
         slot.nominalIdentity != actual.nominalIdentity)) {
        return;
    }
    for (size_t i = 0; i < slot.params.size(); ++i) {
        mergeInferredType(slot.params[i], actual.params[i]);
    }
}

// A payload template copy whose unknown leaves are tagged
// with the choice parameter they came from: write the
// bindings a pre/post-bind walk filled into it back into
// the choice type's parameters.
void extractTemplateBindings(const ResolvedType& original,
                             const ResolvedType& filled,
                             const ChoiceInfo* info,
                             ResolvedType& choiceType) {
    if (original.isUnknown()) {
        for (size_t i = 0; i < info->typeParams.size() &&
                            i < choiceType.params.size();
             ++i) {
            if (info->typeParams[i] == original.name) {
                mergeInferredType(choiceType.params[i], filled);
            }
        }
        return;
    }
    if (original.params.size() != filled.params.size() ||
        original.name != filled.name) {
        return;
    }
    for (size_t i = 0; i < original.params.size(); ++i) {
        extractTemplateBindings(original.params[i], filled.params[i],
                                info, choiceType);
    }
}

std::vector<ResolvedType> substitutedPayloadTemplates(
    const ChoiceInfo* info, const ResolvedType& choiceType,
    const std::string& variantName) {
    const auto variantIt = info->variants.find(variantName);
    if (variantIt == info->variants.end()) {
        return {};
    }
    std::unordered_map<std::string, ResolvedType> bindings;
    for (size_t i = 0; i < info->typeParams.size() &&
                        i < choiceType.params.size();
         ++i) {
        bindings[info->typeParams[i]] = choiceType.params[i];
    }
    std::vector<ResolvedType> templates;
    for (const ResolvedType& payload : variantIt->second.payloadTypes) {
        templates.push_back(substituteType(payload, bindings));
    }
    return templates;
}

std::string foldedCaseName(const std::string& text) {
    std::string lower = text;
    for (char& ch : lower) {
        ch = static_cast<char>(
            std::tolower(static_cast<unsigned char>(ch)));
    }
    return lower;
}

// An inferred choice type must obey the same borrowed
// payload rule as a spelled one (the type catalog rejects
// `Flag[Str]` at the annotation): the tracked carriers
// `Maybe[ref T]`, `Maybe[Span[T]]`, and
// `Result[ref T, ArenaError]` are the only exceptions.
bool inferredChoiceStoresBorrow(const ResolvedType& type) {
    const bool trackedMaybeRef =
        type.name == "Maybe" && type.params.size() == 1 &&
        type.params.front().isView() &&
        type.params.front().viewKind == "ref" &&
        type.params.front().scopeName.empty() &&
        type.params.front().viewScope.empty();
    const bool trackedMaybeSpan =
        type.name == "Maybe" && type.params.size() == 1 &&
        type.params.front().name == "Span" &&
        !type.params.front().isView() &&
        type.params.front().params.size() == 1 &&
        type.params.front().viewKind.empty() &&
        type.params.front().scopeName.empty() &&
        type.params.front().viewScope.empty();
    const bool trackedArenaResult =
        type.name == "Result" && type.params.size() == 2 &&
        type.params.front().isView() &&
        type.params.front().viewScope.empty() &&
        ((type.params[1].name == "ArenaError" &&
          type.params[1].params.empty() &&
          type.params[1].viewKind.empty()) ||
         (type.params.front().name == "CStr" &&
          type.params.front().viewKind == "raw" &&
          type.params[1].name == "CStrError" &&
          type.params[1].params.empty() &&
          type.params[1].viewKind.empty()));
    if (trackedMaybeRef || trackedMaybeSpan || trackedArenaResult) {
        return false;
    }
    return std::any_of(type.params.begin(), type.params.end(),
                       hasBorrowedStorageType);
}

} // namespace sema_detail

std::vector<std::pair<std::string, const ChoiceInfo*>>
SemanticAnalyzer::visibleBareCaseChoices() const {
    std::vector<std::pair<std::string, const ChoiceInfo*>> choices;
    std::vector<std::string> seen;
    for (const auto& [name, info] : analysisResult.choicesByName) {
        // Skip the lowercase canonical alias of a builtin
        // choice (`maybe` beside `Maybe`); one entry per
        // choice, deduplicated by nominal identity so an
        // imported choice under two aliases stays one
        // candidate.
        if (name.empty() ||
            !std::isupper(static_cast<unsigned char>(name.front()))) {
            continue;
        }
        const std::string identity = typeCatalog.nominalIdentityFor(name);
        const std::string key = identity.empty() ? name : identity;
        if (std::find(seen.begin(), seen.end(), key) != seen.end()) {
            continue;
        }
        seen.push_back(key);
        choices.emplace_back(name, &info);
    }
    std::sort(choices.begin(), choices.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });
    return choices;
}

std::vector<std::pair<std::string, const ChoiceInfo*>>
SemanticAnalyzer::bareCaseOwners(const std::string& caseName) const {
    std::vector<std::pair<std::string, const ChoiceInfo*>> owners;
    for (const auto& choice : visibleBareCaseChoices()) {
        if (choice.second->variants.contains(caseName)) {
            owners.push_back(choice);
        }
    }
    return owners;
}

ResolvedType SemanticAnalyzer::bareCaseChoiceType(
    const std::string& name, const ChoiceInfo* info) const {
    ResolvedType type = makeOwnedType(name);
    type.nominalIdentity = typeCatalog.nominalIdentityFor(name);
    // Type arguments start as unknown leaves tagged with the
    // parameter name, so template walks can write bindings
    // back to the parameter they came from.
    for (const std::string& param : info->typeParams) {
        type.params.push_back(makeUnknownType(param));
    }
    return type;
}


IdentExpr* SemanticAnalyzer::bareCaseHead(Expr* expr,
                                          bool& shadowed) const {
    IdentExpr* head = dynamic_cast<IdentExpr*>(expr);
    if (!head) {
        if (auto* call = dynamic_cast<CallExpr*>(expr)) {
            head = dynamic_cast<IdentExpr*>(call->callee.get());
        }
    }
    shadowed = false;
    if (head) {
        const auto sym = lookupSymbol(head->name);
        shadowed = sym && sym->kind == SymbolKind::Variable;
    }
    return head;
}

// One structural walk over the expected-type positions of a
// scrutinee (the form itself, payload arguments, nested
// if/pick tails, collection elements, generic-call
// arguments, an Anchor payload), in three modes around the
// scrutinee's single analysis against the expected type:
// Prebind fills unknown leaves from the bare cases inside
// (`on(green)` binds `Flag[Color]` by green's unique
// owner, a collection literal by its shape), Postbind fills
// them from the concrete payload types the analysis
// produced (`on(7)` binds `Flag[Int32]`, `on(value)` in a
// generic body binds `Flag[T]`), and Apply writes the
// filled type back over the recorded expression and
// constructor types so ownership, MIR, and the backend see
// the determined type. Merging only fills unknown leaves
// of a same-shaped type, so a form whose type is something
// else (a generic call's other argument) is untouched, and
// nothing here guesses a type the form does not determine.
void SemanticAnalyzer::walkBareCaseExpected(ResolvedType& slot,
                                            Expr* expr,
                                            BareCaseWalk mode) {
    if (!expr) {
        return;
    }
    bool shadowed = false;
    IdentExpr* head = bareCaseHead(expr, shadowed);
    auto* call = dynamic_cast<CallExpr*>(expr);

    if (mode == BareCaseWalk::Apply) {
        if (auto it = analysisResult.exprTypes.find(expr);
            it != analysisResult.exprTypes.end()) {
            mergeInferredType(it->second, slot);
        }
    }

    if (mode == BareCaseWalk::Prebind && slot.isUnknown()) {
        if (head && !shadowed) {
            const auto owners = bareCaseOwners(head->name);
            if (owners.size() == 1) {
                slot = bareCaseChoiceType(owners.front().first,
                                          owners.front().second);
                // Fall through to the payload recursion below.
            } else if (call &&
                       isAnchorStaticConstructorCall(call->callee.get())) {
                slot = makeOwnedType("Anchor");
                slot.params.push_back(makeUnknownType());
                for (auto& arg : call->args) {
                    walkBareCaseExpected(slot.params.front(),
                                         arg.get(), mode);
                }
                return;
            } else if (call) {
                const FunctionSignature* signature =
                    lookupFunctionSignature(head->name);
                if (signature && signature->isGeneric()) {
                    for (auto& arg : call->args) {
                        walkBareCaseExpected(slot, arg.get(), mode);
                    }
                }
                return;
            } else {
                return;
            }
        } else if (auto* array = dynamic_cast<ArrayExpr*>(expr)) {
            if (array->isMap) {
                slot = makeOwnedType("Map");
                slot.params.push_back(makeUnknownType());
                slot.params.push_back(makeUnknownType());
            } else {
                slot = makeOwnedType(array->isVec    ? "Vec"
                                     : array->isSet  ? "Set"
                                                     : "Array");
                slot.params.push_back(makeUnknownType());
                if (!array->isVec && !array->isSet) {
                    slot.params.push_back(makePlainType(
                        std::to_string(array->elements.size())));
                }
            }
            // Fall through to the element recursion below.
        } else if (dynamic_cast<IfExpr*>(expr) ||
                   dynamic_cast<PickExpr*>(expr)) {
            // Fall through to the tail recursion below.
        } else {
            return;
        }
    }

    if (const ChoiceInfo* info = lookupChoiceForType(slot);
        info && head && !shadowed &&
        info->variants.contains(head->name)) {
        const auto templates =
            substitutedPayloadTemplates(info, slot, head->name);
        if (mode == BareCaseWalk::Apply) {
            if (auto it = analysisResult.choiceConstructors.find(expr);
                it != analysisResult.choiceConstructors.end()) {
                mergeInferredType(it->second.resultType, slot);
                for (size_t i = 0;
                     i < it->second.payloadTypes.size() &&
                     i < templates.size();
                     ++i) {
                    mergeInferredType(it->second.payloadTypes[i],
                                      templates[i]);
                }
            }
        }
        if (call) {
            for (size_t i = 0; i < call->args.size() &&
                                i < templates.size();
                 ++i) {
                ResolvedType filled = templates[i];
                walkBareCaseExpected(filled, call->args[i].get(),
                                     mode);
                if (mode != BareCaseWalk::Apply) {
                    extractTemplateBindings(templates[i], filled,
                                            info, slot);
                }
            }
        }
        return;
    }
    if (slot.name == "Anchor" && slot.params.size() == 1 && call &&
        isAnchorStaticConstructorCall(call->callee.get())) {
        for (auto& arg : call->args) {
            walkBareCaseExpected(slot.params.front(), arg.get(),
                                 mode);
        }
        return;
    }
    if (auto* array = dynamic_cast<ArrayExpr*>(expr)) {
        const std::string expectedName = array->isVec    ? "Vec"
                                         : array->isSet  ? "Set"
                                         : array->isMap  ? "Map"
                                                         : "Array";
        if (slot.name == expectedName && !slot.params.empty()) {
            for (size_t i = 0; i < array->elements.size(); ++i) {
                const size_t at = array->isMap ? i % 2 : 0;
                if (at < slot.params.size()) {
                    walkBareCaseExpected(slot.params[at],
                                         array->elements[i].get(),
                                         mode);
                }
            }
        }
        return;
    }
    if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        walkBareCaseExpected(slot,
                             bareBlockTailExpr(ifExpr->thenBlock.get()),
                             mode);
        walkBareCaseExpected(slot,
                             bareBlockTailExpr(ifExpr->elseBlock.get()),
                             mode);
        return;
    }
    if (auto* pickExpr = dynamic_cast<PickExpr*>(expr)) {
        for (auto& branch : pickExpr->branches) {
            walkBareCaseExpected(slot,
                                 bareBlockTailExpr(branch.body.get()),
                                 mode);
        }
        return;
    }
    if (call && head && !shadowed) {
        const FunctionSignature* signature =
            lookupFunctionSignature(head->name);
        if (signature && signature->isGeneric()) {
            for (auto& arg : call->args) {
                walkBareCaseExpected(slot, arg.get(), mode);
            }
            return;
        }
    }
    if (mode == BareCaseWalk::Postbind) {
        if (const ResolvedType* actual = lookupExprType(expr)) {
            mergeInferredType(
                slot,
                numeric_literals::normalizeInferredLiteralType(
                    *actual));
        }
    }
}

// Bind unknown leaves from nested variant patterns:
// `on(red)` against `Flag[?T]` binds `T` to the unique
// choice declaring `red`. A binding pattern (a lowercase
// name no choice declares) binds nothing; a pattern the
// slot choice does not declare is left for the ordinary
// CAT0108 pattern validation.
void SemanticAnalyzer::prebindBareCasePattern(ResolvedType& slot,
                                              PickPattern* pattern) {
    if (!pattern || pattern->kind == PickPatternKind::Wildcard) {
        return;
    }
    if (pattern->kind == PickPatternKind::Tuple) {
        if (slot.name == "Tuple" &&
            slot.params.size() == pattern->elements.size()) {
            for (size_t i = 0; i < pattern->elements.size(); ++i) {
                prebindBareCasePattern(slot.params[i],
                                       pattern->elements[i].get());
            }
        }
        return;
    }
    if (pattern->kind == PickPatternKind::Binding &&
        bareCaseOwners(pattern->name).empty()) {
        return;
    }
    if (slot.isUnknown()) {
        const auto owners = bareCaseOwners(pattern->name);
        if (owners.size() != 1) {
            return;
        }
        slot = bareCaseChoiceType(owners.front().first,
                                  owners.front().second);
    }
    const ChoiceInfo* info = lookupChoiceForType(slot);
    if (!info || !info->variants.contains(pattern->name)) {
        return;
    }
    const auto templates =
        substitutedPayloadTemplates(info, slot, pattern->name);
    for (size_t i = 0; i < pattern->elements.size() &&
                        i < templates.size();
         ++i) {
        ResolvedType filled = templates[i];
        prebindBareCasePattern(filled, pattern->elements[i].get());
        extractTemplateBindings(templates[i], filled, info, slot);
    }
}

// After the scrutinee's one analysis: a type argument
// nothing bound, or a borrowed payload the spelled type
// would reject, is reported here instead of letting an
// unknown or borrowed choice type reach pattern validation
// and the backend. Returns false when it reported (the
// caller then treats the picked type as unknown, so branch
// bodies do not cascade). The caller only asks when the
// scrutinee analysis itself reported nothing.
bool SemanticAnalyzer::checkInferredBareCaseType(
    Expr* expr, const std::string& caseSpelled,
    const std::string& choiceName, const ChoiceInfo* info,
    const ResolvedType& type, bool tryContext) {
    std::vector<std::string> undetermined;
    for (size_t i = 0; i < info->typeParams.size() &&
                        i < type.params.size();
         ++i) {
        if (inferredTypeHasUnknownLeaf(type.params[i])) {
            undetermined.push_back(info->typeParams[i]);
        }
    }
    if (!undetermined.empty()) {
        const std::string spelled = spelledChoiceType(choiceName, info);
        std::string message =
            "`" + caseSpelled + "` is a case of choice `" + choiceName +
            "`, and " +
            (tryContext ? std::string("`try` determines `Result`")
                        : "the pick patterns determine `" + choiceName +
                              "`") +
            ", but nothing determines its type argument" +
            (undetermined.size() == 1 ? " " : "s ") +
            joinNames(undetermined) + ". Hint: ";
        if (tryContext) {
            message +=
                "annotate the outcome first, for example `val outcome: " +
                spelled + " = " + exampleCase(info) +
                "`, then `try outcome`; or declare the binding type "
                "and propagate the failure from a `Result`-returning "
                "function so both type arguments are known.";
        } else {
            message +=
                "annotate the value first, for example `val value: " +
                spelled + " = " + exampleCase(info) +
                "`, then `pick value { ... }`; or construct a case "
                "whose payload determines " +
                joinNames(undetermined) + ".";
        }
        reportError(expr, message, "CAT0116");
        return false;
    }
    if (inferredChoiceStoresBorrow(type)) {
        reportError(
            expr,
            "Type `" + type.describeDiagnostic() +
                "` cannot store a borrowed view inside its payload. "
                "Hint: use `String` for owned text, or keep `Str` as "
                "a local view and pass it directly; a choice payload "
                "must be owned because the choice can be kept after "
                "the borrowed data is gone.",
            "CAT0114");
        return false;
    }
    return true;
}

} // namespace claw::frontend
