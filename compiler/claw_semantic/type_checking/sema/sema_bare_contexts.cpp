#include "claw_semantic/type_checking/sema/sema_bare_names_internal.h"
#include "claw_semantic/type_checking/numeric_literals.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cctype>
#include <functional>

namespace claw::frontend {

using namespace sema_detail;

ResolvedType SemanticAnalyzer::analyzeMethodReceiver(
    CallExpr* call, MemberExpr* member,
    const ResolvedType* expectedType, bool& handledError) {
    handledError = false;
    Expr* receiver = member->object.get();
    const std::string& methodName = member->member;
    const auto plain = [this, receiver]() {
        return analyzeExpr(receiver);
    };
    if (bareCaseNamesInExpectedPosition(receiver).empty() ||
        bareCaseExprShadowed(receiver)) {
        return plain();
    }
    const std::vector<ResolvedType> candidates =
        bareCaseConstructCandidates(receiver);
    if (candidates.empty()) {
        const ResolvedType type = plain();
        if (type.isUnknown()) {
            // The receiver's own root error is reported; a
            // bare-case argument must not cascade a second
            // one against a method that was never resolved.
            for (auto& arg : call->args) {
                if (!bareCaseNamesInExpectedPosition(arg.get())
                         .empty()) {
                    const std::vector<ResolvedType> argCandidates =
                        bareCaseConstructCandidates(arg.get());
                    if (!argCandidates.empty()) {
                        analyzeExpr(arg.get(),
                                    &argCandidates.front());
                        continue;
                    }
                }
                analyzeExpr(arg.get());
            }
            handledError = true;
        }
        return type;
    }

    struct ReceiverCandidate {
        ResolvedType type;
        std::optional<MethodSignature> method;
        bool viable = false;
        bool constrained = false;
    };
    const auto analyzeSuppressedArgs =
        [this, call](const std::optional<MethodSignature>& method) {
            for (size_t i = 0; i < call->args.size(); ++i) {
                Expr* arg = call->args[i].get();
                const ResolvedType* param =
                    method.has_value() &&
                            i < method->function.paramTypes.size()
                        ? &method->function.paramTypes[i]
                        : nullptr;
                if (!bareCaseNamesInExpectedPosition(arg).empty() &&
                    !bareCaseExprShadowed(arg)) {
                    if (param &&
                        bareCaseCandidateDetermines(
                            arg,
                            bareCaseNamesInExpectedPosition(arg),
                            peelRefType(*param))) {
                        analyzeExpr(arg, param);
                        continue;
                    }
                    const std::vector<ResolvedType> argCandidates =
                        bareCaseConstructCandidates(arg);
                    if (!argCandidates.empty()) {
                        analyzeExpr(arg, &argCandidates.front());
                        continue;
                    }
                }
                analyzeExpr(arg, param);
            }
        };
    const auto reportUndetermined =
        [this, receiver, &methodName](const ResolvedType& candidate) {
            const std::vector<std::string> leaves =
                unknownLeafNames(candidate);
            const std::string spelled =
                bareConstructSpelling(receiver);
            const std::string example =
                undeterminedExampleType(*this, candidate);
            std::string message =
                (spelled.empty()
                     ? "This receiver could be `" +
                           candidate.describeDiagnostic() + "`"
                     : "`" + spelled + "` is a case of choice `" +
                           candidate.name + "`") +
                ", and method `" + methodName + "(...)` determines `" +
                candidate.name +
                "`, but nothing determines its type argument" +
                (leaves.size() == 1 ? " " : "s ") +
                joinNames(leaves) +
                ". Hint: annotate the value first, for example "
                "`val value: " +
                example + " = " +
                (spelled.empty() ? std::string("...") : spelled) +
                "`, then call `value." + methodName + "(...)`; or "
                "construct a case whose payload determines " +
                joinNames(leaves) + ".";
            reportError(receiver, message, "CAT0116");
        };

    std::vector<ReceiverCandidate> evaluated;
    for (const ResolvedType& rawCandidate : candidates) {
        ReceiverCandidate entry;
        entry.type = rawCandidate;
        entry.method = lookupMethodSignature(
            peelRefType(entry.type), methodName, call->args.size());
        if (!entry.method.has_value()) {
            evaluated.push_back(std::move(entry));
            continue;
        }
        // Bind generic leaves of the receiver from the
        // arguments and the expected result: `off.at(7)`
        // binds `Flag[Int32]` from the argument, and
        // `val f: Flag[Color] = off.flip()` from the result.
        bool argsViable = true;
        for (size_t i = 0; i < call->args.size() &&
                            i < entry.method->function.paramTypes.size();
             ++i) {
            Expr* arg = call->args[i].get();
            std::vector<ResolvedType> options;
            if (!bareCaseNamesInExpectedPosition(arg).empty() &&
                !bareCaseExprShadowed(arg)) {
                options = bareCaseConstructCandidates(arg);
            }
            if (options.empty()) {
                if (const auto peek = peekBareCaseExprType(arg)) {
                    options.push_back(*peek);
                }
            }
            if (options.empty()) {
                continue;
            }
            bool optionViable = false;
            for (const ResolvedType& option : options) {
                ResolvedType filled =
                    entry.method->function.paramTypes[i];
                ResolvedType adapted = option;
                adapted.viewKind = filled.viewKind;
                mergeInferredType(filled, adapted);
                if (!bareArgOptionViable(option, filled)) {
                    continue;
                }
                std::unordered_map<std::string, ResolvedType>
                    bindings;
                extractUnknownBindings(
                    entry.method->function.paramTypes[i], filled,
                    bindings);
                entry.type =
                    applyUnknownBindings(entry.type, bindings);
                optionViable = true;
                break;
            }
            if (!optionViable) {
                argsViable = false;
            }
        }
        bool expectedViable = true;
        if (expectedType && !expectedType->isUnknown() &&
            !expectedType->isOpaqueExternal()) {
            ResolvedType filled = entry.method->function.returnType;
            ResolvedType adapted = *expectedType;
            adapted.viewKind = filled.viewKind;
            mergeInferredType(filled, adapted);
            std::unordered_map<std::string, ResolvedType> bindings;
            extractUnknownBindings(
                entry.method->function.returnType, filled, bindings);
            entry.type = applyUnknownBindings(entry.type, bindings);
            expectedViable =
                bareArgOptionViable(filled, *expectedType) ||
                canAssignType(peelRefType(filled),
                              peelRefType(*expectedType));
        }
        // Re-resolve the method on the bound receiver so bound
        // checks and the return type carry the bound leaves.
        if (const auto rebound = lookupMethodSignature(
                peelRefType(entry.type), methodName,
                call->args.size())) {
            entry.method = rebound;
        }
        const bool arityViable =
            entry.method->function.paramTypes.size() ==
                call->args.size() ||
            (entry.method->isBuiltin && methodName == "span" &&
             call->args.empty());
        bool boundsViable = true;
        for (const BoundCheck& check : entry.method->boundChecks) {
            if (typeHasUnknownLeaf(check.actual) ||
                !satisfiesContract(check.actual, check.contract,
                                   check.contractArgs,
                                   currentBounds)) {
                boundsViable = false;
            }
        }
        const bool mutabilityViable =
            entry.method->receiverType.viewKind != "ref mut" ||
            entry.type.viewKind == "ref mut";
        // A container literal's element is determined only
        // when the method constrains that element: through a
        // `Show`/`Hash`/`Equal` bound, an argument whose
        // parameter mentions the element type, a bound check
        // on it, or an expected result mentioning it. A
        // `len()` every element type satisfies determines
        // nothing, however unique the element case's owner.
        const bool containerCandidate =
            entry.type.name == "Vec" || entry.type.name == "Array" ||
            entry.type.name == "Set" || entry.type.name == "Map" ||
            entry.type.name == "Queue" ||
            entry.type.name == "Anchor" ||
            entry.type.name == "Span";
        entry.constrained = !containerCandidate;
        if (containerCandidate) {
            if (methodName == "show" || methodName == "hash" ||
                methodName == "equal") {
                entry.constrained = true;
            }
            std::vector<ResolvedType> leaves;
            for (size_t i = 0; i < entry.type.params.size(); ++i) {
                if (entry.type.name == "Array" && i == 1) {
                    continue;
                }
                leaves.push_back(entry.type.params[i]);
            }
            for (size_t i = 0;
                 i < entry.method->function.paramTypes.size() &&
                 i < call->args.size();
                 ++i) {
                for (const ResolvedType& leaf : leaves) {
                    if (typeContainsSubterm(
                            entry.method->function.paramTypes[i],
                            leaf)) {
                        entry.constrained = true;
                    }
                }
            }
            if (expectedType && !expectedType->isUnknown()) {
                for (const ResolvedType& leaf : leaves) {
                    if (typeContainsSubterm(
                            entry.method->function.returnType,
                            leaf)) {
                        entry.constrained = true;
                    }
                }
            }
            for (const BoundCheck& check :
                 entry.method->boundChecks) {
                for (const ResolvedType& leaf : leaves) {
                    if (typeContainsSubterm(check.actual, leaf)) {
                        entry.constrained = true;
                    }
                }
            }
        }
        entry.viable = arityViable && argsViable && expectedViable &&
                       boundsViable && mutabilityViable &&
                       entry.constrained &&
                       !typeHasUnknownLeaf(entry.type);
        evaluated.push_back(std::move(entry));
    }
    // Distinct candidate types, first evaluation wins.
    std::vector<ReceiverCandidate> distinct;
    for (ReceiverCandidate& entry : evaluated) {
        const bool seen = std::any_of(
            distinct.begin(), distinct.end(),
            [&](const ReceiverCandidate& other) {
                return sameType(other.type, entry.type) &&
                       other.type.nominalIdentity ==
                           entry.type.nominalIdentity &&
                       other.type.viewKind == entry.type.viewKind;
            });
        if (!seen) {
            distinct.push_back(std::move(entry));
        }
    }
    evaluated = std::move(distinct);

    std::vector<ReceiverCandidate*> viable;
    std::vector<ReceiverCandidate*> methodCandidates;
    for (ReceiverCandidate& entry : evaluated) {
        if (entry.viable) {
            viable.push_back(&entry);
        }
        if (entry.method.has_value() && entry.constrained) {
            methodCandidates.push_back(&entry);
        }
    }
    if (viable.size() == 1) {
        return analyzeExpr(receiver, &viable.front()->type);
    }
    if (viable.size() > 1) {
        std::vector<ResolvedType> types;
        for (const ReceiverCandidate* entry : viable) {
            types.push_back(entry->type);
        }
        reportBareCaseAmbiguous(
            receiver, types,
            "method `" + methodName +
                "(...)` is available on every candidate");
        analyzeExpr(receiver, &viable.front()->type);
        analyzeSuppressedArgs(viable.front()->method);
        handledError = true;
        return makeUnknownType();
    }
    if (methodCandidates.size() == 1) {
        ReceiverCandidate& entry = *methodCandidates.front();
        if (typeHasUnknownLeaf(entry.type)) {
            reportUndetermined(entry.type);
            analyzeExpr(receiver, &entry.type);
            analyzeSuppressedArgs(entry.method);
            handledError = true;
            return makeUnknownType();
        }
        // The method selected the one receiver type; its
        // arity, argument, bound, or mutability disagreement
        // is the ordinary precise diagnostic of the call
        // path, not a missing annotation.
        return analyzeExpr(receiver, &entry.type);
    }
    if (methodCandidates.size() > 1) {
        std::vector<ResolvedType> types;
        for (const ReceiverCandidate* entry : methodCandidates) {
            types.push_back(entry->type);
        }
        reportBareCaseAmbiguous(
            receiver, types,
            "method `" + methodName +
                "(...)` does not select one candidate");
        analyzeExpr(receiver, &methodCandidates.front()->type);
        analyzeSuppressedArgs(methodCandidates.front()->method);
        handledError = true;
        return makeUnknownType();
    }
    if (evaluated.size() == 1 &&
        evaluated.front().type.name != "Vec" &&
        evaluated.front().type.name != "Array" &&
        evaluated.front().type.name != "Set" &&
        evaluated.front().type.name != "Map" &&
        evaluated.front().type.name != "Queue" &&
        evaluated.front().type.name != "Anchor" &&
        evaluated.front().type.name != "Span") {
        // One receiver type and no such method on it: the
        // ordinary unknown-method (or missing-`Show`)
        // diagnostic names that type exactly.
        return analyzeExpr(receiver, &evaluated.front().type);
    }
    if (evaluated.size() > 1) {
        std::vector<ResolvedType> types;
        for (const ReceiverCandidate& entry : evaluated) {
            types.push_back(entry.type);
        }
        reportBareCaseAmbiguous(
            receiver, types,
            "no candidate provides method `" + methodName +
                "(...)`");
        analyzeExpr(receiver, &evaluated.front().type);
        analyzeSuppressedArgs(std::nullopt);
        handledError = true;
        return makeUnknownType();
    }
    // A container literal whose element the method does not
    // constrain: the bare element keeps its CAT0116 root.
    const ResolvedType type = plain();
    if (type.isUnknown()) {
        analyzeSuppressedArgs(std::nullopt);
        handledError = true;
    }
    return type;
}

ResolvedType SemanticAnalyzer::analyzeIsExpr(BinaryExpr* binary) {
    Expr* left = binary->left.get();
    const auto* variantIdent =
        dynamic_cast<const IdentExpr*>(binary->right.get());
    const std::string variantName =
        variantIdent ? variantIdent->name : std::string{};
    const ResolvedType boolType = makePlainType("Bool");
    const auto finishPlain = [this, binary, left, &variantName,
                              &boolType]() {
        const ResolvedType leftType = analyzeExpr(left);
        if (!leftType.isUnknown()) {
            const ChoiceInfo* choice =
                lookupChoiceForType(leftType);
            if (choice == nullptr) {
                reportError(
                    binary,
                    "Operator `is` only tests a choice variant, but the "
                    "left side has type " +
                        leftType.describeDiagnostic() +
                        ". Hint: write `value is variant` where `value` is "
                        "a choice (or Result/Maybe), for example "
                        "`shape is circle`; use `==` to compare plain values.",
                    "CAT0101");
            } else if (!choice->variants.contains(variantName)) {
                std::string known;
                for (const std::string& tag : choice->variantOrder) {
                    if (!known.empty()) {
                        known += ", ";
                    }
                    known += "`" + tag + "`";
                }
                reportError(
                    binary->right.get(),
                    "Unknown choice variant '" + variantName +
                        "' for type '" + leftType.name +
                        "'. Hint: `" + leftType.name +
                        "` declares " + known + ".",
                    "CAT0103");
            }
        }
        analysisResult.exprTypes[binary] = boolType;
        return boolType;
    };
    if (bareCaseNamesInExpectedPosition(left).empty() ||
        bareCaseExprShadowed(left)) {
        return finishPlain();
    }
    const std::vector<ResolvedType> candidates =
        bareCaseConstructCandidates(left);
    if (candidates.empty()) {
        return finishPlain();
    }
    std::vector<ResolvedType> tagCandidates;
    for (const ResolvedType& candidate : candidates) {
        if (const ChoiceInfo* info =
                lookupChoiceForType(candidate);
            info && info->variants.contains(variantName)) {
            tagCandidates.push_back(candidate);
        }
    }
    std::vector<ResolvedType> viable;
    for (const ResolvedType& candidate : tagCandidates) {
        if (!typeHasUnknownLeaf(candidate)) {
            viable.push_back(candidate);
        }
    }
    if (viable.size() == 1) {
        analyzeExpr(left, &viable.front());
        analysisResult.exprTypes[binary] = boolType;
        return boolType;
    }
    if (viable.size() > 1) {
        reportBareCaseAmbiguous(
            left, viable,
            "variant tag `" + variantName +
                "` belongs to every candidate");
        analyzeExpr(left, &viable.front());
        analysisResult.exprTypes[binary] = boolType;
        return boolType;
    }
    if (tagCandidates.size() == 1) {
        const ResolvedType& candidate = tagCandidates.front();
        const std::vector<std::string> leaves =
            unknownLeafNames(candidate);
        const std::string spelled = bareConstructSpelling(left);
        reportError(
            left,
            (spelled.empty()
                 ? "This value could be `" + candidate.describeDiagnostic() +
                       "`"
                 : "`" + spelled + "` is a case of choice `" +
                       candidate.name + "`") +
                ", and the `is " + variantName + "` tag determines `" +
                candidate.name +
                "`, but nothing determines its type argument" +
                (leaves.size() == 1 ? " " : "s ") +
                joinNames(leaves) +
                ". Hint: annotate the value first, for example "
                "`val value: " +
                undeterminedExampleType(*this, candidate) + " = " +
                (spelled.empty() ? std::string("...") : spelled) +
                "`, then write `value is " + variantName +
                "`; or construct a case whose payload determines " +
                joinNames(leaves) + ".",
            "CAT0116");
        analyzeExpr(left, &candidate);
        analysisResult.exprTypes[binary] = boolType;
        return boolType;
    }
    if (tagCandidates.size() > 1) {
        reportBareCaseAmbiguous(
            left, tagCandidates,
            "variant tag `" + variantName +
                "` belongs to every candidate");
        analyzeExpr(left, &tagCandidates.front());
        analysisResult.exprTypes[binary] = boolType;
        return boolType;
    }
    // No candidate declares the tag.
    analyzeExpr(left, &candidates.front());
    const auto tagOwners = bareCaseOwners(variantName);
    if (!tagOwners.empty()) {
        std::vector<ResolvedType> ownerTypes;
        for (const auto& [name, info] : tagOwners) {
            ownerTypes.push_back(bareCaseChoiceType(name, info));
        }
        const std::string spelled = bareConstructSpelling(left);
        std::string message;
        if (!spelled.empty() && candidates.size() == 1) {
            message = "`" + spelled + "` is a case of `" +
                      candidates.front().describeDiagnostic() + "`, but `is " +
                      variantName + "` tests a case of " +
                      candidateListPhrase(ownerTypes) + ".";
        } else {
            message = "The left side could be " +
                      candidateListPhrase(candidates) + ", but `is " +
                      variantName + "` tests a case of " +
                      candidateListPhrase(ownerTypes) + ".";
        }
        if (const ChoiceInfo* info =
                lookupChoiceForType(candidates.front())) {
            message += " Hint: test one of its cases (" +
                       joinNames(info->variantOrder) +
                       ") here, or change the left side to a " +
                       candidateListPhrase(ownerTypes) + " value.";
        }
        reportError(binary, message, "CAT0101");
        analysisResult.exprTypes[binary] = boolType;
        return boolType;
    }
    // A case-only miss against a candidate's variant is the
    // spelling tutor, not an unknown variant.
    for (const ResolvedType& candidate : candidates) {
        const ChoiceInfo* info = lookupChoiceForType(candidate);
        if (!info) {
            continue;
        }
        for (const std::string& variant : info->variantOrder) {
            if (variant != variantName &&
                foldedCaseName(variant) ==
                    foldedCaseName(variantName)) {
                reportError(
                    binary->right.get(),
                    "`" + variantName +
                        "` is not a case spelling here; did you mean `" +
                        variant + "`, a case of choice `" +
                        candidate.name +
                        "`? Cases are case-sensitive. Hint: write "
                        "`value is " +
                        variant + "`.",
                    "CAT0116");
                analysisResult.exprTypes[binary] = boolType;
                return boolType;
            }
        }
    }
    if (candidates.size() == 1) {
        const ChoiceInfo* info =
            lookupChoiceForType(candidates.front());
        std::string known;
        if (info) {
            for (const std::string& tag : info->variantOrder) {
                if (!known.empty()) {
                    known += ", ";
                }
                known += "`" + tag + "`";
            }
        }
        reportError(
            binary->right.get(),
            "Unknown choice variant '" + variantName + "' for type '" +
                candidates.front().name + "'. Hint: `" +
                candidates.front().name + "` declares " + known + ".",
            "CAT0103");
    } else {
        reportBareCaseAmbiguous(
            left, candidates,
            "variant tag `" + variantName +
                "` belongs to none of the candidates");
    }
    analysisResult.exprTypes[binary] = boolType;
    return boolType;
}

bool SemanticAnalyzer::analyzeBareCaseShowContext(
    Expr* expr, ResolvedType& type, bool printContext) {
    if (bareCaseNamesInExpectedPosition(expr).empty() ||
        bareCaseExprShadowed(expr)) {
        return false;
    }
    const std::vector<ResolvedType> candidates =
        bareCaseConstructCandidates(expr);
    if (candidates.empty()) {
        return false;
    }
    std::vector<ResolvedType> viable;
    for (const ResolvedType& candidate : candidates) {
        // `Show` selects the candidate even when `println`
        // itself cannot print that type directly (a choice
        // value): the caller's ordinary print diagnostic then
        // names the selected type, and two `Show` candidates
        // stay ambiguous here.
        if (!typeHasUnknownLeaf(candidate) &&
            satisfiesContract(candidate, "Show", {},
                              currentBounds)) {
            viable.push_back(candidate);
        }
    }
    const std::string contextName =
        printContext ? "`println`" : "f-string interpolation";
    if (viable.size() == 1) {
        type = analyzeExpr(expr, &viable.front());
        return true;
    }
    if (viable.size() > 1) {
        reportBareCaseAmbiguous(
            expr, viable,
            "every candidate implements `Show` for " + contextName);
        analyzeExpr(expr, &viable.front());
        type = makeUnknownType();
        return true;
    }
    if (candidates.size() == 1) {
        const ResolvedType& candidate = candidates.front();
        if (typeHasUnknownLeaf(candidate) &&
            lookupChoiceForType(candidate) != nullptr) {
            const std::vector<std::string> leaves =
                unknownLeafNames(candidate);
            const std::string spelled =
                bareConstructSpelling(expr);
            reportError(
                expr,
                (spelled.empty()
                     ? "This value could be `" +
                           candidate.describeDiagnostic() + "`"
                     : "`" + spelled + "` is a case of choice `" +
                           candidate.name + "`") +
                    ", and " + contextName +
                    " requires a `Show` value, but nothing "
                    "determines its type argument" +
                    (leaves.size() == 1 ? " " : "s ") +
                    joinNames(leaves) +
                    ". Hint: annotate the value first, for example "
                    "`val value: " +
                    undeterminedExampleType(*this, candidate) +
                    " = " +
                    (spelled.empty() ? std::string("...") : spelled) +
                    "`, then use `value` here; or construct a case "
                    "whose payload determines " +
                    joinNames(leaves) + ".",
                "CAT0116");
            analyzeExpr(expr, &candidate);
            type = makeUnknownType();
            return true;
        }
        // One candidate without `Show`: the caller's ordinary
        // print/f-string diagnostic names that type exactly.
        type = analyzeExpr(expr, &candidate);
        return true;
    }
    reportBareCaseAmbiguous(
        expr, candidates,
        "no candidate is selected by `Show` for " + contextName);
    analyzeExpr(expr, &candidates.front());
    type = makeUnknownType();
    return true;
}

ResolvedType SemanticAnalyzer::analyzeConditionExpr(Expr* expr) {
    if (!bareCaseNamesInExpectedPosition(expr).empty() &&
        !bareCaseExprShadowed(expr)) {
        const std::vector<ResolvedType> candidates =
            bareCaseConstructCandidates(expr);
        if (candidates.size() == 1) {
            if (typeHasUnknownLeaf(candidates.front())) {
                reportBareCaseAmbiguous(
                    expr, candidates,
                    "a condition must be `Bool` and nothing "
                    "determines the candidate's type argument");
                analyzeExpr(expr, &candidates.front());
                return makeUnknownType();
            }
            return analyzeExpr(expr, &candidates.front());
        }
        if (candidates.size() > 1) {
            reportBareCaseAmbiguous(
                expr, candidates,
                "a condition must be `Bool`, which selects none "
                "of the candidates");
            analyzeExpr(expr, &candidates.front());
            return makeUnknownType();
        }
    }
    if (dynamic_cast<CallExpr*>(expr)) {
        const ResolvedType boolType = makePlainType("Bool");
        return analyzeExpr(expr, &boolType);
    }
    return analyzeExpr(expr);
}

std::optional<ResolvedType> SemanticAnalyzer::bareCaseSoleCandidate(
    Expr* expr, bool& ambiguous) const {
    ambiguous = false;
    if (bareCaseNamesInExpectedPosition(expr).empty() ||
        bareCaseExprShadowed(expr)) {
        return std::nullopt;
    }
    const std::vector<ResolvedType> candidates =
        bareCaseConstructCandidates(expr);
    if (candidates.size() == 1) {
        return candidates.front();
    }
    ambiguous = candidates.size() > 1;
    return std::nullopt;
}

bool SemanticAnalyzer::analyzeBareCaseOperand(
    Expr* expr, ResolvedType& type,
    const std::string& contextPhrase) {
    if (bareCaseNamesInExpectedPosition(expr).empty() ||
        bareCaseExprShadowed(expr)) {
        return false;
    }
    const std::vector<ResolvedType> candidates =
        bareCaseConstructCandidates(expr);
    if (candidates.empty()) {
        return false;
    }
    if (candidates.size() == 1) {
        if (typeHasUnknownLeaf(candidates.front())) {
            reportBareCaseAmbiguous(
                expr, candidates,
                contextPhrase +
                    ", and nothing determines the candidate's "
                    "type argument");
            analyzeExpr(expr, &candidates.front());
            type = makeUnknownType();
            return true;
        }
        type = analyzeExpr(expr, &candidates.front());
        return true;
    }
    reportBareCaseAmbiguous(expr, candidates, contextPhrase);
    analyzeExpr(expr, &candidates.front());
    type = makeUnknownType();
    return true;
}

bool SemanticAnalyzer::analyzeBareConstructWithoutContext(
    Expr* expr, ResolvedType& type) {
    if (bareCaseNamesInExpectedPosition(expr).empty() ||
        bareCaseExprShadowed(expr) ||
        dynamic_cast<IdentExpr*>(expr)) {
        return false;
    }
    const std::vector<ResolvedType> candidates =
        bareCaseConstructCandidates(expr);
    if (candidates.empty()) {
        return false;
    }
    if (candidates.size() > 1) {
        reportBareCaseAmbiguous(
            expr, candidates,
            "no expected type here selects one candidate");
        analyzeExpr(expr, &candidates.front());
        type = makeUnknownType();
        return true;
    }
    const ResolvedType& candidate = candidates.front();
    const std::string spelled = bareConstructSpelling(expr);
    if (typeHasUnknownLeaf(candidate)) {
        const std::vector<std::string> leaves =
            unknownLeafNames(candidate);
        reportError(
            expr,
            (spelled.empty()
                 ? "This expression could be `" +
                       candidate.describeDiagnostic() + "`"
                 : "`" + spelled + "` is a case of choice `" +
                       candidate.name + "`") +
                ", but no expected type here determines its type "
                "argument" +
                (leaves.size() == 1 ? " " : "s ") +
                joinNames(leaves) +
                ". Hint: annotate the binding, for example `val "
                "value: " +
                undeterminedExampleType(*this, candidate) + " = " +
                (spelled.empty() ? std::string("...") : spelled) +
                "`, or pass it where that type is expected.",
            "CAT0116");
        analyzeExpr(expr, &candidate);
        type = makeUnknownType();
        return true;
    }
    reportError(
        expr,
        (spelled.empty()
             ? "This expression could be constructed as `" +
                   candidate.describeDiagnostic() + "`"
             : "`" + spelled +
                   "` is constructed where the expected type is "
                   "known") +
            ", but no expected type determines it here; the case "
            "name alone does not say the type is `" +
            candidate.describeDiagnostic() +
            "`. Hint: annotate the binding, for example `val "
            "value: " +
            candidate.describeDiagnostic() + " = " +
            (spelled.empty() ? std::string("...") : spelled) +
            "`, or pass it where a `" + candidate.describeDiagnostic() +
            "` is expected.",
        "CAT0116");
    type = analyzeExpr(expr, &candidate);
    return true;
}


bool SemanticAnalyzer::rejectBareMemberValue(MemberExpr* member,
                                             ResolvedType& type) {
    const auto* objectIdent =
        dynamic_cast<const IdentExpr*>(member->object.get());
    if (!objectIdent) {
        return false;
    }
    const std::string& name = objectIdent->name;
    const auto sym = lookupSymbol(name);
    const bool builtinHead =
        !sym && (typeCatalog.isBuiltinTypeName(name) ||
                 isBuiltinContractName(name));
    if (!builtinHead &&
        (!sym || (sym->kind != SymbolKind::Shape &&
                  sym->kind != SymbolKind::Choice &&
                  sym->kind != SymbolKind::Contract))) {
        return false;
    }

    std::string spelled = name;
    if (!member->typeArgs.empty()) {
        spelled += "[";
        for (size_t i = 0; i < member->typeArgs.size(); ++i) {
            if (i != 0) {
                spelled += ", ";
            }
            spelled += spellTypeNode(*member->typeArgs[i]);
        }
        spelled += "]";
    }
    const std::string path = spelled + "." + member->member;
    const std::string& memberName = member->member;

    if (sym && sym->kind == SymbolKind::Choice) {
        const ChoiceInfo* info = lookupChoice(name);
        if (info && info->variants.contains(memberName)) {
            const std::string caseSpelled =
                info->variants.at(memberName).payloadTypes.empty()
                    ? memberName
                    : memberName + "(...)";
            reportError(
                spanOr(member->memberSpan, member->span),
                "`" + path +
                    "` is not how a case is constructed: cases "
                    "are written by their bare name where the "
                    "expected type is known, for example `val "
                    "value: " +
                    (member->typeArgs.empty()
                         ? spelledChoiceType(name, info)
                         : spelled) +
                    " = " + caseSpelled + "`.", "CAT0116");
            type = makeUnknownType(name);
            analysisResult.exprTypes[member] = type;
            return true;
        }
    }

    if (sym && sym->kind == SymbolKind::Contract) {
        const auto it = analysisResult.contractsByName.find(name);
        const FunctionSignature* method = nullptr;
        if (it != analysisResult.contractsByName.end()) {
            const auto methodIt = it->second.methods.find(memberName);
            if (methodIt != it->second.methods.end()) {
                method = &methodIt->second;
            }
        }
        if (method && method->receiverType.has_value()) {
            reportError(
                spanOr(member->memberSpan, member->span),
                "`" + memberName + "` is a contract method of `" +
                    name +
                    "` and needs a receiver value, so it cannot "
                    "be read through the contract name. Hint: call "
                    "it on a value whose type implements `" +
                    name + "`, for example `value." + memberName +
                    "(...)`.", "CAT0116");
        } else if (method) {
            reportError(
                spanOr(member->memberSpan, member->span),
                "`" + memberName +
                    "` is an associated function of contract `" +
                    name + "`, but `" + path +
                    "` names no implementing type to call it on. "
                    "Hint: call it through the implementing type, "
                    "for example `Point." +
                    memberName + "(...)`.", "CAT0116");
        } else {
            reportError(
                spanOr(member->memberSpan, member->span),
                "`" + name + "` does not declare a member `" +
                    memberName +
                    "`. Hint: call contract methods on a value "
                    "whose type implements `" +
                    name + "`, for example `value.method(...)`.", "CAT0103");
        }
        type = makeUnknownType(name);
        analysisResult.exprTypes[member] = type;
        return true;
    }

    if (builtinHead) {
        const bool knownAssociated =
            memberName == "default" ||
            (name == "String" && memberName == "from") ||
            (name == "Char" && memberName == "from") ||
            (name == "Anchor" && memberName == "new") ||
            (name == "Arena" && memberName == "new") ||
            (name == "Pool" && memberName == "new");
        if (name == "String" && memberName == "from") {
            // Staged by name (ratified design decision, 2026-12-23): not a value and
            // not a usable call today; Str goes through
            // to_string(), a non-Str source is not ratified yet.
            reportError(
                spanOr(member->memberSpan, member->span),
                "`String.from` is staged for a future non-`Str` "
                "source and accepts no source yet. Hint: for a "
                "`Str` source write `value.to_string()`; that is "
                "the one way from `Str` to owned `String`.", "CAT0113");
        } else if (knownAssociated) {
            reportError(
                spanOr(member->memberSpan, member->span),
                "`" + path +
                    "` is a function, not a value. Hint: call it, "
                    "for example `" +
                    path +
                    (memberName == "default" ? "()`." : "(...)`."), "CAT0116");
        } else if (isBuiltinContractName(name)) {
            reportError(
                spanOr(member->memberSpan, member->span),
                "`" + name + "` is a builtin contract, not a "
                "value, and it declares no member `" +
                    memberName +
                    "`. Hint: use it as a bound, for example "
                    "`with T: " +
                    name + "`.", "CAT0116");
        } else {
            reportError(
                spanOr(member->memberSpan, member->span),
                "`" + name + "` does not declare a member `" +
                    memberName + "`. " + builtinTypeHint(name), "CAT0103");
        }
        type = makeUnknownType(name);
        analysisResult.exprTypes[member] = type;
        return true;
    }

    // Shape or choice head: an associated function, a receiver
    // method, a field, or an unknown member.
    const FunctionSignature* signature =
        lookupFunctionSignature(name + "." + memberName);
    if (signature && !signature->receiverType.has_value()) {
        reportError(
            spanOr(member->memberSpan, member->span),
            "`" + path +
                "` is a function, not a value. Hint: call it, for "
                "example `" +
                path +
                "(...)`; to pass behavior as a value, wrap it in "
                "a closure.", "CAT0116");
    } else if (signature || memberName == "show") {
        reportError(
            spanOr(member->memberSpan, member->span),
            "`" + memberName + "` is a method of `" + name +
                "` and needs a receiver value, so it cannot be "
                "read through the type name. Hint: call it on a "
                "value, for example `value." +
                memberName + "(...)`.", "CAT0116");
    } else if (memberName == "default") {
        reportError(
            spanOr(member->memberSpan, member->span),
            "`" + path +
                "` is a function, not a value. Hint: call it, for "
                "example `" +
                path + "()`.", "CAT0116");
    } else if (const ShapeInfo* info = lookupShape(name);
               info && info->fields.contains(memberName)) {
        reportError(
            spanOr(member->memberSpan, member->span),
            "`" + path + "` is a field of `" + name +
                "` and needs a receiver value, so it cannot be "
                "read through the type name. Hint: read it on a "
                "value, for example `value." +
                memberName + "`.", "CAT0116");
    } else if (sym->kind == SymbolKind::Choice) {
        const ChoiceInfo* info = lookupChoice(name);
        std::string hint =
            "Hint: construct a case where the expected type is "
            "known, for example `val value: " +
            spelledChoiceType(name, info) + " = " +
            exampleCase(info) + "`";
        if (info && !info->variantOrder.empty()) {
            hint += "; the cases are " +
                    joinNames(info->variantOrder);
        }
        reportError(member, "`" + name +
                                "` does not declare a member `" +
                                memberName + "`. " + hint + ".", "CAT0103");
    } else {
        reportError(
            spanOr(member->memberSpan, member->span),
            "`" + name + "` does not declare a member `" +
                memberName +
                "`. Hint: fields are read on a value "
                "(`value.field`), receiver methods are called on "
                "a value (`value.method(...)`), and associated "
                "functions are called through the type (`" +
                name + ".new(...)`).", "CAT0103");
    }
    type = makeUnknownType(name);
    analysisResult.exprTypes[member] = type;
    return true;
}

bool SemanticAnalyzer::rejectBareIndexValue(IndexExpr* index,
                                            ResolvedType& type) {
    const auto* headIdent =
        dynamic_cast<const IdentExpr*>(index->object.get());
    if (!headIdent) {
        return false;
    }
    const std::string& name = headIdent->name;
    const auto sym = lookupSymbol(name);
    const bool builtinHead =
        !sym && (typeCatalog.isBuiltinTypeName(name) ||
                 isBuiltinContractName(name));
    if (!builtinHead &&
        (!sym || sym->kind == SymbolKind::Variable)) {
        return false;
    }

    std::string spelled = name;
    if (auto decoded = decodeTypeExpr(index)) {
        spelled = spellTypeNode(*decoded);
    }

    if (sym && sym->kind == SymbolKind::Choice) {
        reportError(index, "`" + spelled +
                               "` is a choice type, not a value. " +
                               choiceValueHint(spelled,
                                               lookupChoice(name)), "CAT0116");
    } else if (sym && sym->kind == SymbolKind::Shape) {
        reportError(
            index,
            "`" + spelled +
                "` is a shape type, not a value. Hint: construct "
                "it with a literal where the expected type is "
                "known, for example `val value: " +
                spelled + " = " + name + " { ... }`.", "CAT0116");
    } else if (sym && sym->kind == SymbolKind::Contract) {
        reportError(index, "`" + spelled +
                               "` is a contract, not a value. "
                               "Hint: use it as a bound, for "
                               "example `with T: " +
                               name + "`.", "CAT0116");
    } else if (sym && sym->kind == SymbolKind::Module) {
        reportError(index, "`" + spelled +
                               "` is a module, not a value. Hint: "
                               "call a shared function through it, "
                               "for example `" +
                               name + ".function(...)`.", "CAT0116");
    } else if (sym && sym->kind == SymbolKind::Function) {
        reportError(
            index,
            "`" + name +
                "` is a function, not a value: a named `fn` is "
                "only called, for example `" +
                name +
                "(...)`, and it cannot be indexed. Hint: to pass "
                "behavior as a value, write a closure `|x| " +
                name + "(x)` with a `fn(A) -> R` type.", "CAT0116");
    } else if (isBuiltinContractName(name)) {
        reportError(index, "`" + spelled +
                               "` is a builtin contract, not a "
                               "value. Hint: use it as a bound, "
                               "for example `with T: " +
                               name + "`.", "CAT0116");
    } else {
        reportError(index, "`" + spelled +
                               "` is a builtin type, not a value. " +
                               builtinTypeHint(name), "CAT0116");
    }
    type = makeUnknownType(name);
    analysisResult.exprTypes[index] = type;
    return true;
}

bool SemanticAnalyzer::rejectBareNameCall(CallExpr* call,
                                          ResolvedType& type) {
    const auto* calleeIdent =
        dynamic_cast<const IdentExpr*>(call->callee.get());
    if (!calleeIdent) {
        return false;
    }
    const std::string& name = calleeIdent->name;
    const auto sym = lookupSymbol(name);
    const bool builtinHead =
        !sym && (typeCatalog.isBuiltinTypeName(name) ||
                 isBuiltinContractName(name));
    if (!builtinHead &&
        (!sym || sym->kind == SymbolKind::Variable ||
         sym->kind == SymbolKind::Function)) {
        return false;
    }

    for (auto& arg : call->args) {
        analyzeExpr(arg.get());
    }
    if (sym && sym->kind == SymbolKind::Choice) {
        const ChoiceInfo* info = lookupChoice(name);
        reportError(
            call,
            "`" + name +
                "` is a choice type, not a callable. " +
                choiceValueHint(spelledChoiceType(name, info),
                                info), "CAT0116");
    } else if (sym && sym->kind == SymbolKind::Contract) {
        reportError(
            call,
            "`" + name +
                "` is a contract, not a callable. Hint: use it "
                "as a bound, for example `with T: " +
                name +
                "`, or call its methods on a value whose type "
                "implements it.", "CAT0116");
    } else if (sym && sym->kind == SymbolKind::Shape) {
        reportError(
            call,
            "`" + name +
                "` is a shape type, not a callable. Hint: "
                "construct it with `" +
                name + " { ... }` or an associated function such "
                       "as `" +
                name + ".new(...)`.", "CAT0116");
    } else if (sym && sym->kind == SymbolKind::Module) {
        reportError(
            call,
            "`" + name +
                "` is a module, not a callable. Hint: call a "
                "shared function through it, for example `" +
                name + ".function(...)`.", "CAT0116");
    } else if (isBuiltinContractName(name)) {
        reportError(call, "`" + name +
                              "` is a builtin contract, not a "
                              "callable. Hint: use it as a bound, "
                              "for example `with T: " +
                              name + "`.", "CAT0116");
    } else {
        reportError(call, "`" + name +
                              "` is a builtin type, not a "
                              "callable. " +
                              builtinTypeHint(name), "CAT0116");
    }
    type = makeUnknownType(name);
    analysisResult.exprTypes[call] = type;
    return true;
}

} // namespace claw::frontend
