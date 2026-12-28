#include "claw_semantic/type_checking/sema/sema_bare_names_internal.h"
#include "claw_semantic/type_checking/numeric_literals.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cctype>
#include <functional>

namespace claw::frontend {

using namespace sema_detail;

ResolvedType SemanticAnalyzer::analyzePickScrutinee(
    Expr* scrutinee, std::vector<PickBranch>& branches) {
    using ChoiceRef = std::pair<std::string, const ChoiceInfo*>;
    const auto plain = [this, scrutinee]() {
        return analyzeExpr(scrutinee);
    };
    const std::vector<std::string> bareNames =
        bareCaseNamesInExpectedPosition(scrutinee);
    if (bareNames.empty()) {
        return plain();
    }
    bool shadowed = false;
    IdentExpr* head = bareCaseHead(scrutinee, shadowed);
    if (shadowed) {
        return plain();
    }
    const auto choiceKey = [this](const ChoiceRef& choice) {
        const std::string identity =
            typeCatalog.nominalIdentityFor(choice.first);
        return identity.empty() ? choice.first : identity;
    };
    const auto containsChoice =
        [&choiceKey](const std::vector<ChoiceRef>& choices,
                     const ChoiceRef& choice) {
            return std::any_of(
                choices.begin(), choices.end(),
                [&](const ChoiceRef& seen) {
                    return choiceKey(seen) == choiceKey(choice);
                });
        };

    // The determining patterns: a variant pattern, or a bare
    // branch name some visible choice declares as a case (in
    // a choice pick that name is a variant, never a binding;
    // a name no choice declares is the binding catch-all and
    // determines nothing).
    std::vector<std::string> patternNames;
    for (const auto& branch : branches) {
        const PickPattern* pattern = branch.pattern.get();
        if (!pattern || pattern->kind == PickPatternKind::Wildcard ||
            pattern->kind == PickPatternKind::Tuple) {
            continue;
        }
        if (pattern->kind == PickPatternKind::Binding &&
            bareCaseOwners(pattern->name).empty()) {
            continue;
        }
        if (std::find(patternNames.begin(), patternNames.end(),
                      pattern->name) == patternNames.end()) {
            patternNames.push_back(pattern->name);
        }
    }
    if (patternNames.empty()) {
        // No pattern determines a choice; the case name's
        // uniqueness alone never does, so the ordinary
        // CAT0116 tutor stands.
        return plain();
    }
    std::vector<ChoiceRef> patternChoices;
    for (const auto& choice : visibleBareCaseChoices()) {
        if (std::all_of(patternNames.begin(), patternNames.end(),
                        [&](const std::string& name) {
                            return choice.second->variants.contains(
                                name);
                        })) {
            patternChoices.push_back(choice);
        }
    }

    // The case names at the scrutinee's own result level
    // (the direct head, nested if/pick tails, a generic
    // argument whose parameter type is the return type):
    // their owners narrow the pattern candidates, so
    // `pick level(1) { none { 0 } _ { 1 } }` determines
    // `Signal` although `none` alone is ambiguous.
    std::vector<std::string> resultNames;
    const std::function<void(Expr*)> collectResultNames =
        [&](Expr* expr) {
            if (!expr) {
                return;
            }
            bool innerShadowed = false;
            IdentExpr* innerHead = bareCaseHead(expr, innerShadowed);
            if (innerShadowed) {
                return;
            }
            if (innerHead &&
                !bareCaseOwners(innerHead->name).empty() &&
                (dynamic_cast<IdentExpr*>(expr) ||
                 dynamic_cast<CallExpr*>(expr))) {
                // A generic function named like a case is a
                // call, not a construction, when its signature
                // is generic and the name is a declared
                // function; a payload case has no signature.
                const FunctionSignature* signature =
                    lookupFunctionSignature(innerHead->name);
                if (!signature || !signature->isGeneric()) {
                    if (std::find(resultNames.begin(),
                                  resultNames.end(),
                                  innerHead->name) ==
                        resultNames.end()) {
                        resultNames.push_back(innerHead->name);
                    }
                    return;
                }
            }
            if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
                collectResultNames(
                    bareBlockTailExpr(ifExpr->thenBlock.get()));
                collectResultNames(
                    bareBlockTailExpr(ifExpr->elseBlock.get()));
                return;
            }
            if (auto* pickExpr = dynamic_cast<PickExpr*>(expr)) {
                for (auto& branch : pickExpr->branches) {
                    collectResultNames(
                        bareBlockTailExpr(branch.body.get()));
                }
                return;
            }
            if (auto* call = dynamic_cast<CallExpr*>(expr);
                call && innerHead) {
                const FunctionSignature* signature =
                    lookupFunctionSignature(innerHead->name);
                if (signature && signature->isGeneric() &&
                    signature->returnType.isGeneric) {
                    for (size_t i = 0; i < call->args.size() &&
                                        i < signature->paramTypes.size();
                         ++i) {
                        const ResolvedType& param =
                            signature->paramTypes[i];
                        if (param.isGeneric &&
                            param.name ==
                                signature->returnType.name &&
                            param.viewKind.empty()) {
                            collectResultNames(call->args[i].get());
                        }
                    }
                }
            }
        };
    collectResultNames(scrutinee);

    std::vector<ChoiceRef> scrutineeChoices;
    bool scrutineeConstrains = !resultNames.empty();
    if (scrutineeConstrains) {
        scrutineeChoices = bareCaseOwners(resultNames.front());
        for (size_t i = 1; i < resultNames.size(); ++i) {
            const auto owners = bareCaseOwners(resultNames[i]);
            std::vector<ChoiceRef> narrowed;
            for (const auto& choice : scrutineeChoices) {
                if (containsChoice(owners, choice)) {
                    narrowed.push_back(choice);
                }
            }
            scrutineeChoices = std::move(narrowed);
        }
    }

    std::vector<ChoiceRef> candidates;
    for (const auto& choice : patternChoices) {
        if (!scrutineeConstrains ||
            containsChoice(scrutineeChoices, choice)) {
            candidates.push_back(choice);
        }
    }

    const std::string caseSpelled =
        (resultNames.empty() ? bareNames.front() : resultNames.front()) +
        (dynamic_cast<CallExpr*>(scrutinee) && head &&
                 !resultNames.empty() &&
                 resultNames.front() == head->name
             ? "(...)"
             : "");

    // Analyze the scrutinee once against the candidate
    // choice as its expected type, binding generic type
    // arguments from nested patterns and payload arguments
    // around that analysis. `primary` is false when the
    // candidate is only an anchor for pattern validation
    // (conflicting patterns), whose CAT0108 is the one
    // diagnostic; the outer-form, undetermined-argument,
    // and borrowed-payload reports then stay silent.
    const auto analyzeWithCandidate =
        [&](const ChoiceRef& candidate, bool primary) {
            ResolvedType picked =
                bareCaseChoiceType(candidate.first, candidate.second);
            for (auto& branch : branches) {
                prebindBareCasePattern(picked, branch.pattern.get());
            }
            ResolvedType expected = picked;
            bool outerMismatch = false;
            std::string outerForm;
            if (auto* array = dynamic_cast<ArrayExpr*>(scrutinee)) {
                outerMismatch = true;
                outerForm = array->isVec    ? "a `vec[...]` literal"
                            : array->isSet  ? "a `set(...)` literal"
                            : array->isMap  ? "a `map{...}` literal"
                                            : "an array literal";
                expected = makeOwnedType(array->isVec    ? "Vec"
                                         : array->isSet  ? "Set"
                                         : array->isMap  ? "Map"
                                                         : "Array");
                if (array->isMap) {
                    // Only the side holding the bare case
                    // takes the pattern choice; the other
                    // side keeps its own element type.
                    bool bareInKeys = false;
                    bool bareInValues = false;
                    for (size_t i = 0; i < array->elements.size();
                         ++i) {
                        if (!bareCaseNamesInExpectedPosition(
                                 array->elements[i].get())
                                 .empty()) {
                            (i % 2 == 0 ? bareInKeys
                                        : bareInValues) = true;
                        }
                    }
                    expected.params.push_back(
                        bareInKeys ? picked : makeUnknownType());
                    expected.params.push_back(
                        bareInValues ? picked : makeUnknownType());
                } else {
                    expected.params.push_back(picked);
                }
                if (!array->isMap && !array->isVec &&
                    !array->isSet) {
                    expected.params.push_back(makePlainType(
                        std::to_string(array->elements.size())));
                }
            } else if (auto* call =
                           dynamic_cast<CallExpr*>(scrutinee);
                       call && isAnchorStaticConstructorCall(
                                   call->callee.get())) {
                outerMismatch = true;
                outerForm = "an `Anchor` value";
                expected = makeOwnedType("Anchor");
                expected.params.push_back(picked);
            }
            if (outerMismatch && primary) {
                reportError(
                    scrutinee,
                    "The pick patterns are cases of choice `" +
                        candidate.first + "` (its cases are " +
                        joinNames(candidate.second->variantOrder) +
                        "), but the scrutinee is " + outerForm +
                        ", not a `" + candidate.first +
                        "`. Hint: pick an element or the anchored "
                        "value, or change the patterns to cases of "
                        "the scrutinee's type.",
                    "CAT0101");
            }
            walkBareCaseExpected(expected, scrutinee,
                                 BareCaseWalk::Prebind);
            const size_t errorsBefore = diagnostics.size();
            const ResolvedType actual =
                analyzeExpr(scrutinee, &expected);
            walkBareCaseExpected(expected, scrutinee,
                                 BareCaseWalk::Postbind);
            mergeInferredType(
                expected,
                numeric_literals::normalizeInferredLiteralType(
                    actual));
            walkBareCaseExpected(expected, scrutinee,
                                 BareCaseWalk::Apply);
            picked = outerMismatch ? expected.params.front()
                                   : expected;
            if (primary && !outerMismatch &&
                diagnostics.size() == errorsBefore &&
                !checkInferredBareCaseType(
                    scrutinee, caseSpelled, candidate.first,
                    candidate.second, picked, false)) {
                return makeUnknownType();
            }
            return picked;
        };

    if (candidates.size() == 1) {
        return analyzeWithCandidate(candidates.front(), true);
    }
    if (candidates.size() > 1) {
        // The patterns and the scrutinee together still
        // name two choices; the ordinary ambiguous CAT0116
        // names them both.
        return plain();
    }

    // No choice satisfies both sides.
    if (patternChoices.size() == 1) {
        const ChoiceRef& candidate = patternChoices.front();
        ResolvedType picked =
            bareCaseChoiceType(candidate.first, candidate.second);
        for (auto& branch : branches) {
            prebindBareCasePattern(picked, branch.pattern.get());
        }
        if (head && !resultNames.empty() &&
            resultNames.front() == head->name) {
            // A case-only miss against the pattern choice is
            // the spelling tutor, not a mismatch: `pick none
            // { None { ... } Some(v) { ... } }`.
            std::string exactVariant;
            for (const std::string& variant :
                 candidate.second->variantOrder) {
                if (variant != head->name &&
                    foldedCaseName(variant) ==
                        foldedCaseName(head->name)) {
                    exactVariant = variant;
                    break;
                }
            }
            auto* call = dynamic_cast<CallExpr*>(scrutinee);
            if (!exactVariant.empty()) {
                reportError(
                    scrutinee,
                    "`" + head->name +
                        "` is not a case spelling here; did you mean `" +
                        exactVariant + "`, a case of choice `" +
                        candidate.first +
                        "`? Cases are case-sensitive. Hint: write "
                        "`pick " +
                        exactVariant +
                        (call ? "(...)" : "") +
                        " { ... }`, or annotate the value with `" +
                        spelledChoiceType(candidate.first,
                                          candidate.second) +
                        "` first.",
                    "CAT0116");
                if (call) {
                    const auto templates = substitutedPayloadTemplates(
                        candidate.second, picked, exactVariant);
                    for (size_t i = 0; i < call->args.size(); ++i) {
                        const ResolvedType* payload =
                            i < templates.size() ? &templates[i]
                                                 : nullptr;
                        analyzeExpr(call->args[i].get(), payload);
                    }
                }
                analysisResult.exprTypes[scrutinee] = picked;
                return picked;
            }
            const auto owners = bareCaseOwners(head->name);
            std::string ownerPhrase;
            for (size_t i = 0; i < owners.size(); ++i) {
                if (i != 0) {
                    ownerPhrase +=
                        i + 1 == owners.size() ? " and " : ", ";
                }
                ownerPhrase += "`" + owners[i].first + "`";
            }
            reportError(
                scrutinee,
                "`" + caseSpelled + "` is a case of " +
                    (owners.size() == 1 ? "choice " : "choices ") +
                    ownerPhrase +
                    ", but the pick patterns are cases of choice `" +
                    candidate.first + "` (its cases are " +
                    joinNames(candidate.second->variantOrder) +
                    "). Hint: pick a `" + candidate.first +
                    "` value here, or change the patterns to cases "
                    "of " +
                    ownerPhrase + ".",
                "CAT0101");
            if (call) {
                // Surface the payload arguments' own errors
                // against the case's own payload types; the
                // constructor itself is the mismatch above.
                std::vector<ResolvedType> templates;
                if (owners.size() == 1) {
                    ResolvedType ownerType = bareCaseChoiceType(
                        owners.front().first, owners.front().second);
                    walkBareCaseExpected(ownerType, scrutinee,
                                         BareCaseWalk::Prebind);
                    templates = substitutedPayloadTemplates(
                        owners.front().second, ownerType, head->name);
                }
                for (size_t i = 0; i < call->args.size(); ++i) {
                    const ResolvedType* payload =
                        i < templates.size() ? &templates[i] : nullptr;
                    analyzeExpr(call->args[i].get(), payload);
                }
            }
            analysisResult.exprTypes[scrutinee] = picked;
            return picked;
        }
        if (scrutineeChoices.size() == 1) {
            // Nested scrutinee (`if`/`pick`/generic tails) of
            // another choice than the patterns.
            const ChoiceRef& scrutineeChoice =
                scrutineeChoices.front();
            reportError(
                scrutinee,
                "The scrutinee cases are cases of choice `" +
                    scrutineeChoice.first +
                    "`, but the pick patterns are cases of choice `" +
                    candidate.first + "` (its cases are " +
                    joinNames(candidate.second->variantOrder) +
                    "). Hint: pick a `" + candidate.first +
                    "` value here, or change the patterns to cases "
                    "of `" +
                    scrutineeChoice.first + "`.",
                "CAT0101");
            ResolvedType scrutineeType = bareCaseChoiceType(
                scrutineeChoice.first, scrutineeChoice.second);
            walkBareCaseExpected(scrutineeType, scrutinee,
                                 BareCaseWalk::Prebind);
            analyzeExpr(scrutinee, &scrutineeType);
            walkBareCaseExpected(scrutineeType, scrutinee,
                                 BareCaseWalk::Postbind);
            walkBareCaseExpected(scrutineeType, scrutinee,
                                 BareCaseWalk::Apply);
            return picked;
        }
        return plain();
    }

    if (patternChoices.empty()) {
        // The patterns agree on no choice. Anchor pattern
        // validation on the scrutinee's choice when it is
        // unique, else on the choices the patterns before
        // the conflict agreed on, so the conflicting pattern
        // keeps the ordinary CAT0108 unknown-variant
        // diagnostic naming its own choice.
        std::vector<ChoiceRef> anchor = scrutineeChoices;
        if (anchor.size() != 1) {
            anchor = visibleBareCaseChoices();
            if (scrutineeConstrains) {
                std::vector<ChoiceRef> narrowed;
                for (const auto& choice : anchor) {
                    if (containsChoice(scrutineeChoices, choice)) {
                        narrowed.push_back(choice);
                    }
                }
                if (!narrowed.empty()) {
                    anchor = std::move(narrowed);
                }
            }
            for (const std::string& name : patternNames) {
                const auto owners = bareCaseOwners(name);
                std::vector<ChoiceRef> narrowed;
                for (const auto& choice : anchor) {
                    if (containsChoice(owners, choice)) {
                        narrowed.push_back(choice);
                    }
                }
                if (narrowed.empty()) {
                    break;
                }
                anchor = std::move(narrowed);
            }
        }
        if (!anchor.empty()) {
            return analyzeWithCandidate(anchor.front(), false);
        }
        return plain();
    }

    // The patterns name several choices and the scrutinee
    // case belongs to none of them.
    if (scrutineeChoices.size() == 1) {
        std::string patternPhrase;
        for (size_t i = 0; i < patternChoices.size(); ++i) {
            if (i != 0) {
                patternPhrase +=
                    i + 1 == patternChoices.size() ? " and " : ", ";
            }
            patternPhrase += "`" + patternChoices[i].first + "`";
        }
        reportError(
            scrutinee,
            "`" + caseSpelled + "` is a case of choice `" +
                scrutineeChoices.front().first +
                "`, but the pick patterns are cases of choices " +
                patternPhrase +
                ". Hint: pick a value of one of those choices "
                "here, or change the patterns to cases of `" +
                scrutineeChoices.front().first + "`.",
            "CAT0101");
        ResolvedType scrutineeType = bareCaseChoiceType(
            scrutineeChoices.front().first,
            scrutineeChoices.front().second);
        walkBareCaseExpected(scrutineeType, scrutinee,
                             BareCaseWalk::Prebind);
        analyzeExpr(scrutinee, &scrutineeType);
        walkBareCaseExpected(scrutineeType, scrutinee,
                             BareCaseWalk::Postbind);
        walkBareCaseExpected(scrutineeType, scrutinee,
                             BareCaseWalk::Apply);
        return makeUnknownType();
    }
    return plain();
}

ResolvedType SemanticAnalyzer::analyzeTryOperand(
    Expr* operand, const ResolvedType* declaredOkType,
    bool autoPropagate) {
    const auto plain = [this, operand]() {
        return analyzeExpr(operand);
    };
    if (bareCaseNamesInExpectedPosition(operand).empty()) {
        return plain();
    }
    bool shadowed = false;
    IdentExpr* head = bareCaseHead(operand, shadowed);
    if (shadowed) {
        return plain();
    }
    const bool directHead =
        head && (dynamic_cast<IdentExpr*>(operand) ||
                 dynamic_cast<CallExpr*>(operand));
    if (directHead && head->name != "Ok" && head->name != "Fail" &&
        !bareCaseOwners(head->name).empty()) {
        const auto owners = bareCaseOwners(head->name);
        if (owners.size() != 1) {
            // Ambiguous or unknown name: the ordinary
            // CAT0116 / undefined-name diagnostic stands.
            return plain();
        }
        auto* call = dynamic_cast<CallExpr*>(operand);
        reportError(
            operand,
            "`" + head->name + (call ? "(...)" : "") +
                "` is a case of choice `" + owners.front().first +
                "`, but `try` requires a `Result[T, E]` value. "
                "Hint: construct `Ok(...)` or `Fail(...)` where "
                "the `Result` type is known, or handle the `" +
                owners.front().first + "` value with `pick`.",
            "CAT0101");
        if (call) {
            ResolvedType ownerType = bareCaseChoiceType(
                owners.front().first, owners.front().second);
            walkBareCaseExpected(ownerType, operand,
                                 BareCaseWalk::Prebind);
            const auto templates = substitutedPayloadTemplates(
                owners.front().second, ownerType, head->name);
            for (size_t i = 0; i < call->args.size(); ++i) {
                const ResolvedType* payload =
                    i < templates.size() ? &templates[i] : nullptr;
                analyzeExpr(call->args[i].get(), payload);
            }
        }
        analysisResult.exprTypes[operand] = makeUnknownType();
        return makeUnknownType();
    }
    if (!directHead &&
        !dynamic_cast<IfExpr*>(operand) &&
        !dynamic_cast<PickExpr*>(operand) &&
        !dynamic_cast<CallExpr*>(operand)) {
        return plain();
    }

    // A nested operand (`if`/`pick` tails, a generic
    // argument) whose result-level cases belong to one
    // other choice is one CAT0101 mismatch, like the
    // direct case above, not an unknown-variant error per
    // tail against `Result`.
    if (!directHead || (head->name != "Ok" && head->name != "Fail")) {
        std::vector<std::string> resultNames;
        const std::function<void(Expr*)> collect =
            [&](Expr* expr) {
                if (!expr) {
                    return;
                }
                bool innerShadowed = false;
                IdentExpr* innerHead =
                    bareCaseHead(expr, innerShadowed);
                if (innerShadowed) {
                    return;
                }
                if (innerHead &&
                    !bareCaseOwners(innerHead->name).empty() &&
                    (dynamic_cast<IdentExpr*>(expr) ||
                     dynamic_cast<CallExpr*>(expr))) {
                    const FunctionSignature* signature =
                        lookupFunctionSignature(innerHead->name);
                    if (!signature || !signature->isGeneric()) {
                        if (std::find(resultNames.begin(),
                                      resultNames.end(),
                                      innerHead->name) ==
                            resultNames.end()) {
                            resultNames.push_back(innerHead->name);
                        }
                        return;
                    }
                }
                if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
                    collect(bareBlockTailExpr(ifExpr->thenBlock.get()));
                    collect(bareBlockTailExpr(ifExpr->elseBlock.get()));
                    return;
                }
                if (auto* pickExpr =
                        dynamic_cast<PickExpr*>(expr)) {
                    for (auto& branch : pickExpr->branches) {
                        collect(bareBlockTailExpr(branch.body.get()));
                    }
                    return;
                }
                if (auto* call = dynamic_cast<CallExpr*>(expr);
                    call && innerHead) {
                    const FunctionSignature* signature =
                        lookupFunctionSignature(innerHead->name);
                    if (signature && signature->isGeneric() &&
                        signature->returnType.isGeneric) {
                        for (size_t i = 0;
                             i < call->args.size() &&
                             i < signature->paramTypes.size();
                             ++i) {
                            const ResolvedType& param =
                                signature->paramTypes[i];
                            if (param.isGeneric &&
                                param.name ==
                                    signature->returnType.name &&
                                param.viewKind.empty()) {
                                collect(call->args[i].get());
                            }
                        }
                    }
                }
            };
        collect(operand);
        if (!resultNames.empty()) {
            auto owners = bareCaseOwners(resultNames.front());
            for (size_t i = 1; i < resultNames.size(); ++i) {
                const auto next = bareCaseOwners(resultNames[i]);
                std::vector<std::pair<std::string, const ChoiceInfo*>>
                    narrowed;
                for (const auto& owner : owners) {
                    if (std::any_of(
                            next.begin(), next.end(),
                            [&](const auto& seen) {
                                return seen.first == owner.first;
                            })) {
                        narrowed.push_back(owner);
                    }
                }
                owners = std::move(narrowed);
            }
            if (owners.size() == 1 &&
                owners.front().first != "Result") {
                reportError(
                    operand,
                    "The `try` operand cases are cases of choice `" +
                        owners.front().first +
                        "`, but `try` requires a `Result[T, E]` "
                        "value. Hint: construct `Ok(...)` or "
                        "`Fail(...)` where the `Result` type is "
                        "known, or handle the `" +
                        owners.front().first +
                        "` value with `pick`.",
                    "CAT0101");
                ResolvedType ownerType = bareCaseChoiceType(
                    owners.front().first, owners.front().second);
                walkBareCaseExpected(ownerType, operand,
                                     BareCaseWalk::Prebind);
                analyzeExpr(operand, &ownerType);
                walkBareCaseExpected(ownerType, operand,
                                     BareCaseWalk::Postbind);
                walkBareCaseExpected(ownerType, operand,
                                     BareCaseWalk::Apply);
                return makeUnknownType();
            }
        }
    }

    // `try` itself determines the choice: the operand is a
    // `Result`. Its type arguments come from the declared
    // binding type, the propagated failure type, and the
    // payload arguments, exactly as the pick patterns bind
    // a generic choice's arguments.
    const ChoiceInfo* resultInfo = lookupChoice("Result");
    if (!resultInfo) {
        return plain();
    }
    ResolvedType candidate = bareCaseChoiceType("Result", resultInfo);
    if (declaredOkType && !declaredOkType->isUnknown() &&
        !declaredOkType->isOpaqueExternal() &&
        candidate.params.size() == 2) {
        candidate.params[0] = *declaredOkType;
    }
    if (autoPropagate && currentSignature &&
        currentSignature->returnType.name == "Result" &&
        currentSignature->returnType.params.size() == 2 &&
        !currentSignature->returnType.params[1].isUnknown() &&
        candidate.params.size() == 2) {
        candidate.params[1] = currentSignature->returnType.params[1];
    }
    walkBareCaseExpected(candidate, operand, BareCaseWalk::Prebind);
    const size_t errorsBefore = diagnostics.size();
    const ResolvedType actual = analyzeExpr(operand, &candidate);
    walkBareCaseExpected(candidate, operand, BareCaseWalk::Postbind);
    mergeInferredType(
        candidate,
        numeric_literals::normalizeInferredLiteralType(actual));
    walkBareCaseExpected(candidate, operand, BareCaseWalk::Apply);
    if (diagnostics.size() == errorsBefore) {
        const std::string caseSpelled =
            directHead
                ? head->name +
                      (dynamic_cast<CallExpr*>(operand) ? "(...)" : "")
                : std::string("Ok(...)");
        if (!checkInferredBareCaseType(operand, caseSpelled, "Result",
                                       resultInfo, candidate,
                                       true)) {
            return makeUnknownType();
        }
    }
    return candidate;
}

// Bare-case context determination. The rule is the same one
// the annotation, sibling, generic, collection, scrutinee,
// and try forms follow: a bare case is constructed where its
// expected type is already determined. Here the determining
// context is the construct around the case -- a method
// receiver is selected by the method (its existence, arity,
// argument types, bounds, and the expected result), the left
// operand of `is` by the variant tag, a closure result by
// the expected `fn` type or a sibling return, a comparison
// operand by the other operand's `Equal`, and a print or
// f-string operand by `Show`. Candidate generation below is
// pure: it enumerates the types the construct could have
// (the choices declaring its cases, with generic leaves
// bound from payloads and concrete subexpressions), the
// context filters that set, and the expression is then
// analyzed exactly once against the one determined type --
// the ordinary expected-type construction path, so lowering
// sees nothing new. The case name's uniqueness alone never
// determines a candidate: a container literal's element is
// only determined when the method's arguments, bounds, or
// expected result constrain that element, never by a
// `len()` that every element type would satisfy.

namespace sema_detail {

ResolvedType peelRefType(ResolvedType type) {
    type.viewKind.clear();
    type.viewScope.clear();
    type.scopeName.clear();
    if (type.category == TypeCategory::View) {
        type.category = TypeCategory::Owned;
    }
    return type;
}

bool typeHasUnknownLeaf(const ResolvedType& type) {
    return inferredTypeHasUnknownLeaf(type);
}

std::vector<std::string> unknownLeafNames(
    const ResolvedType& type) {
    std::vector<std::string> names;
    const std::function<void(const ResolvedType&)> walk =
        [&](const ResolvedType& node) {
            if (node.isUnknown()) {
                const std::string name =
                    node.name.empty() ? "T" : node.name;
                if (std::find(names.begin(), names.end(), name) ==
                    names.end()) {
                    names.push_back(name);
                }
                return;
            }
            for (const ResolvedType& param : node.params) {
                walk(param);
            }
        };
    walk(type);
    return names;
}

// Merge two candidate types for the same construct position:
// unknown leaves fill from the other side, a numeric literal
// adapts to the concrete numeric type, and any concrete
// disagreement (name, nominal identity, view kind, generic
// parameter) makes the pair incompatible.
std::optional<ResolvedType> mergeCandidateTypes(
    const ResolvedType& left, const ResolvedType& right) {
    if (left.isUnknown()) {
        return right;
    }
    if (right.isUnknown()) {
        return left;
    }
    if (numeric_literals::isNumericLiteralType(left) &&
        numeric_literals::isConcreteNumericType(right)) {
        return right;
    }
    if (numeric_literals::isNumericLiteralType(right) &&
        numeric_literals::isConcreteNumericType(left)) {
        return left;
    }
    if (left.isGeneric || right.isGeneric) {
        if (left.isGeneric && right.isGeneric &&
            left.name == right.name &&
            left.viewKind == right.viewKind) {
            return left;
        }
        // A generic parameter of the enclosing definition is
        // a concrete type there; it merges only with itself.
        return std::nullopt;
    }
    if (left.name != right.name ||
        left.params.size() != right.params.size() ||
        left.viewKind != right.viewKind ||
        (!left.nominalIdentity.empty() &&
         !right.nominalIdentity.empty() &&
         left.nominalIdentity != right.nominalIdentity)) {
        return std::nullopt;
    }
    ResolvedType merged = left;
    if (merged.nominalIdentity.empty()) {
        merged.nominalIdentity = right.nominalIdentity;
    }
    if (merged.category == TypeCategory::Unknown) {
        merged.category = right.category;
    }
    for (size_t i = 0; i < left.params.size(); ++i) {
        const auto param =
            mergeCandidateTypes(left.params[i], right.params[i]);
        if (!param.has_value()) {
            return std::nullopt;
        }
        merged.params[i] = *param;
    }
    return merged;
}

std::vector<ResolvedType> distinctCandidateTypes(
    std::vector<ResolvedType> candidates) {
    std::vector<ResolvedType> distinct;
    for (ResolvedType& candidate : candidates) {
        bool merged = false;
        for (ResolvedType& seen : distinct) {
            if (sameType(seen, candidate) &&
                seen.nominalIdentity == candidate.nominalIdentity &&
                seen.viewKind == candidate.viewKind) {
                merged = true;
                break;
            }
        }
        if (!merged) {
            distinct.push_back(std::move(candidate));
        }
    }
    return distinct;
}

// Intersection of option sets for one position: every
// position in a construct (branch tails, collection
// elements) must agree on one type, unknown leaves filling
// from the positions that bind them.
std::vector<ResolvedType> intersectCandidateOptions(
    const std::vector<std::vector<ResolvedType>>& optionSets) {
    std::vector<ResolvedType> current;
    bool first = true;
    for (const auto& options : optionSets) {
        if (options.empty()) {
            continue;
        }
        if (first) {
            current = options;
            first = false;
            continue;
        }
        std::vector<ResolvedType> next;
        for (const ResolvedType& have : current) {
            for (const ResolvedType& option : options) {
                if (const auto merged =
                        mergeCandidateTypes(have, option)) {
                    next.push_back(*merged);
                }
            }
        }
        current = distinctCandidateTypes(std::move(next));
        if (current.empty()) {
            break;
        }
    }
    return distinctCandidateTypes(std::move(current));
}

void extractUnknownBindings(
    const ResolvedType& pattern, const ResolvedType& filled,
    std::unordered_map<std::string, ResolvedType>& bindings) {
    if (pattern.isUnknown()) {
        if (!pattern.name.empty() && !filled.isUnknown()) {
            const auto it = bindings.find(pattern.name);
            if (it == bindings.end()) {
                bindings[pattern.name] = peelRefType(filled);
            } else if (const auto merged =
                           mergeCandidateTypes(it->second, filled)) {
                it->second = peelRefType(*merged);
            }
        }
        return;
    }
    if (pattern.params.size() != filled.params.size() ||
        pattern.name != filled.name) {
        return;
    }
    for (size_t i = 0; i < pattern.params.size(); ++i) {
        extractUnknownBindings(pattern.params[i],
                               filled.params[i], bindings);
    }
}

ResolvedType applyUnknownBindings(
    ResolvedType type,
    const std::unordered_map<std::string, ResolvedType>&
        bindings) {
    if (type.isUnknown()) {
        const auto it = bindings.find(type.name);
        return it == bindings.end() ? type : it->second;
    }
    for (ResolvedType& param : type.params) {
        param = applyUnknownBindings(param, bindings);
    }
    return type;
}

bool typeContainsSubterm(const ResolvedType& type,
                         const ResolvedType& subterm) {
    if (sameType(peelRefType(type), peelRefType(subterm)) &&
        type.nominalIdentity == subterm.nominalIdentity) {
        return true;
    }
    return std::any_of(
        type.params.begin(), type.params.end(),
        [&](const ResolvedType& param) {
            return typeContainsSubterm(param, subterm);
        });
}

std::string candidateListPhrase(
    const std::vector<ResolvedType>& candidates) {
    std::string phrase;
    for (size_t i = 0; i < candidates.size(); ++i) {
        if (i != 0) {
            phrase += i + 1 == candidates.size() ? " and " : ", ";
        }
        phrase += "`" + candidates[i].describeDiagnostic() + "`";
    }
    return phrase;
}

std::string bareConstructSpelling(Expr* expr) {
    if (auto* ident = dynamic_cast<IdentExpr*>(expr)) {
        return ident->name;
    }
    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        if (auto* ident =
                dynamic_cast<IdentExpr*>(call->callee.get())) {
            return ident->name + "(...)";
        }
    }
    return "";
}

} // namespace sema_detail

} // namespace claw::frontend
