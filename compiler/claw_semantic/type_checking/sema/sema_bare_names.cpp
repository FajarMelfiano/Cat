#include "claw_semantic/type_checking/sema/sema_bare_names_internal.h"
#include "claw_semantic/type_checking/numeric_literals.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cctype>
#include <functional>

#include <functional>

// Bare names as values: a type, contract, module, or function
// name names a declaration, not a stored value. Simple means
// one spelling per meaning, so each of these is rejected where
// a value is read, with a tutor hint naming the one legal
// spelling (a case where the expected type is known, a literal,
// an associated call, a method on a value, a closure). Before
// this seal a choice or contract name typed as an unknown value
// and only failed in the native backend, and a named function
// read as a value did the same.

namespace claw::frontend {

using namespace sema_detail;

namespace sema_detail {

std::string joinNames(const std::vector<std::string>& names) {
    std::string text;
    for (size_t i = 0; i < names.size(); ++i) {
        if (i != 0) {
            text += ", ";
        }
        text += "`" + names[i] + "`";
    }
    return text;
}

// `Packet[T]` spelled with concrete example arguments so the
// hint can show a typed binding: `Packet[Int32]`, and for the
// builtin two-parameter choice `Result[Int32, String]`.
std::string spelledChoiceType(const std::string& name,
                              const ChoiceInfo* info) {
    if (!info || info->typeParams.empty()) {
        return name;
    }
    std::string text = name + "[";
    for (size_t i = 0; i < info->typeParams.size(); ++i) {
        if (i != 0) {
            text += ", ";
        }
        text += (name == "Result" && i == 1) ? "String" : "Int32";
    }
    return text + "]";
}

// The case a hint should construct: the first payload-less case
// when one exists (`on`, `None`, `empty`), otherwise the first
// case with its payload spelled as a call (`data(...)`).
std::string exampleCase(const ChoiceInfo* info) {
    if (!info || info->variantOrder.empty()) {
        return "a case";
    }
    for (const auto& variant : info->variantOrder) {
        const auto it = info->variants.find(variant);
        if (it != info->variants.end() && it->second.payloadTypes.empty()) {
            return variant;
        }
    }
    return info->variantOrder.front() + "(...)";
}

std::string choiceValueHint(const std::string& spelled,
                            const ChoiceInfo* info) {
    std::string hint = "Hint: construct a case where the expected "
                       "type is known, for example `val value: " +
                       spelled + " = " + exampleCase(info) +
                       "`, or pass the case where a `" + spelled +
                       "` is expected";
    if (info && !info->variantOrder.empty()) {
        hint += "; the cases are " + joinNames(info->variantOrder);
    }
    return hint + ".";
}

std::string builtinTypeHint(const std::string& name) {
    if (name == "String") {
        return "Hint: construct one with `\"...\".to_string()`, or "
               "use `String` only as a type.";
    }
    if (name == "Str") {
        return "Hint: a string literal is a `Str` value, or use "
               "`Str` only as a type.";
    }
    if (name == "Vec") {
        return "Hint: construct one with the `vec[...]` literal, "
               "or use `Vec[T]` only as a type.";
    }
    if (name == "Span") {
        return "Hint: make one from a collection with "
               "`values.span(start, end)`, or use `Span[T]` only "
               "as a type.";
    }
    if (name == "Array") {
        return "Hint: construct one with an array literal where "
               "the expected type is known, for example "
               "`val values: Array[Int32, 3] = [1, 2, 3]`.";
    }
    if (name == "Anchor") {
        return "Hint: construct one with `Anchor.new(value)`, or "
               "use `Anchor[T]` only as a type.";
    }
    if (name == "Unit") {
        return "Hint: the unit value is written `()`, or use "
               "`Unit` only as a type.";
    }
    if (name == "Fn") {
        return "Hint: a function value type is written "
               "`fn(A) -> R`; `Fn` is not a type you can write.";
    }
    if (name == "Tuple") {
        return "Hint: a tuple type is written `(A, B)` and a "
               "tuple value `(a, b)`.";
    }
    return "Hint: write a value of the type where it is "
           "expected, or use `" +
           name + "` only as a type.";
}

std::string spellTypeNode(const TypeNode& node) {
    if (node.isFnType) {
        std::string text = node.viewKind.empty() ? "fn(" : node.viewKind + " fn(";
        for (size_t i = 0; i < node.params.size(); ++i) {
            if (i != 0) {
                text += ", ";
            }
            text += spellTypeNode(*node.params[i]);
        }
        text += ") -> ";
        text += node.fnReturnType ? spellTypeNode(*node.fnReturnType) : "Unit";
        return text;
    }
    if (node.isTuple) {
        std::string text = "(";
        for (size_t i = 0; i < node.params.size(); ++i) {
            if (i != 0) {
                text += ", ";
            }
            text += spellTypeNode(*node.params[i]);
        }
        return text + ")";
    }
    std::string text = node.name;
    if (!node.params.empty()) {
        text += "[";
        for (size_t i = 0; i < node.params.size(); ++i) {
            if (i != 0) {
                text += ", ";
            }
            text += spellTypeNode(*node.params[i]);
        }
        text += "]";
    }
    return text;
}

} // namespace sema_detail

bool SemanticAnalyzer::rejectBareNameValue(
    IdentExpr* ident, const std::shared_ptr<Symbol>& sym,
    ResolvedType& type) {
    const std::string& name = ident->name;
    if (!sym) {
        if (isBuiltinContractName(name)) {
            reportError(
                ident,
                "`" + name + "` is a builtin contract, not a value. " +
                    (name == "Show"
                         ? "Hint: use it as a bound (`with T: Show`), "
                           "derive it with `@derive(Show)`, or call "
                           "`show()` on a value."
                     : name == "Default"
                         ? "Hint: use it as a bound (`with T: "
                           "Default`), derive it with "
                           "`@derive(Default)`, or call "
                           "`Type.default()` on the type."
                         : "Hint: use it only as a bound, for "
                           "example `with T: " +
                               name + "`."), "CAT0116");
            type = makeUnknownType(name);
            return true;
        }
        if (typeCatalog.isBuiltinTypeName(name)) {
            reportError(ident, "`" + name +
                                   "` is a builtin type, not a "
                                   "value. " +
                                   builtinTypeHint(name), "CAT0116");
            type = makeUnknownType(name);
            return true;
        }
        return false;
    }

    switch (sym->kind) {
    case SymbolKind::Variable:
        return false;
    case SymbolKind::Choice: {
        const ChoiceInfo* info = lookupChoice(name);
        reportError(ident, "`" + name +
                               "` is a choice type, not a value. " +
                               choiceValueHint(
                                   spelledChoiceType(name, info), info), "CAT0116");
        break;
    }
    case SymbolKind::Contract: {
        std::string method = "method";
        const auto it = analysisResult.contractsByName.find(name);
        if (it != analysisResult.contractsByName.end() &&
            !it->second.methodOrder.empty()) {
            method = it->second.methodOrder.front();
        }
        reportError(
            ident,
            "`" + name +
                "` is a contract, not a value. Hint: use it as a "
                "bound, for example `with T: " +
                name + "`, or call `" + method +
                "(...)` on a value whose type implements `" + name +
                "`.", "CAT0116");
        break;
    }
    case SymbolKind::Shape: {
        const ShapeInfo* info = lookupShape(name);
        if (info && info->isViewShape) {
            reportError(
                ident,
                "`" + name +
                    "` is a view shape type, not a value. Hint: "
                    "construct it inside its scope, for example "
                    "`scope s { val view = " +
                    name + "[s] { ... } }`.", "CAT0116");
        } else if (info && !info->typeParams.empty()) {
            std::string spelled = name + "[";
            for (size_t i = 0; i < info->typeParams.size(); ++i) {
                if (i != 0) {
                    spelled += ", ";
                }
                spelled += "Int32";
            }
            spelled += "]";
            reportError(
                ident,
                "`" + name +
                    "` is a shape type, not a value. Hint: "
                    "construct it with a literal where the expected "
                    "type is known, for example `val value: " +
                    spelled + " = " + name + " { ... }`.", "CAT0116");
        } else {
            reportError(ident, "'" + name +
                                   "' is a shape type, not a value. "
                                   "Hint: construct it with `" +
                                   name + " { ... }`.", "CAT0116");
        }
        break;
    }
    case SymbolKind::Module: {
        std::string example = name + ".function(...)";
        if (sym->moduleInfo) {
            std::vector<std::string> functions;
            for (const auto& [member, binding] :
                 sym->moduleInfo->exportedItems) {
                if (binding.kind == SymbolKind::Function) {
                    functions.push_back(member);
                }
            }
            std::sort(functions.begin(), functions.end());
            if (!functions.empty()) {
                example = name + "." + functions.front() + "(...)";
            }
        }
        reportError(
            ident,
            "`" + name +
                "` is a module, not a value. Hint: call a shared "
                "function through it, for example `" +
                example +
                "`, or import a shared type by name, for example "
                "`import ...{ TypeName }`.", "CAT0116");
        break;
    }
    case SymbolKind::Function:
        reportError(
            ident,
            "`" + name +
                "` is a function, not a value: a named `fn` is "
                "only called, for example `" +
                name +
                "(...)`. Hint: to pass behavior as a value, write "
                "a closure `|x| " +
                name + "(x)` with a `fn(A) -> R` type.", "CAT0116");
        break;
    }
    type = makeUnknownType(name);
    return true;
}

// A bare case name (`green`, `some(1)`, `None`) where no
// expected choice type is known: the name is a declared case,
// not an undefined variable, so name the choice(s) declaring
// it and tutor the one legal spelling -- annotate the binding
// with the choice, or pass the case where that choice is
// expected. A case-only miss (`none` for `None`) names the
// exact spelling. Returns false when no visible choice
// declares a case of this name, leaving the ordinary
// undefined-variable diagnostic in place.
bool SemanticAnalyzer::rejectBareVariantValue(IdentExpr* ident,
                                              ResolvedType& type) {
    struct Match {
        std::string choice;
        const ChoiceInfo* info;
        std::string variant;
        bool hasPayload;
    };
    const auto folded = [](const std::string& text) {
        std::string lower = text;
        for (char& ch : lower) {
            ch = static_cast<char>(
                std::tolower(static_cast<unsigned char>(ch)));
        }
        return lower;
    };
    std::vector<Match> exact;
    std::vector<Match> caseOnly;
    for (const auto& [choiceName, info] : analysisResult.choicesByName) {
        // Skip the lowercase canonical alias of a builtin choice
        // (`maybe` beside `Maybe`); one entry per choice.
        if (choiceName.empty() ||
            !std::isupper(static_cast<unsigned char>(choiceName.front()))) {
            continue;
        }
        for (const std::string& variant : info.variantOrder) {
            const auto it = info.variants.find(variant);
            const bool hasPayload =
                it != info.variants.end() && !it->second.payloadTypes.empty();
            if (variant == ident->name) {
                exact.push_back({choiceName, &info, variant, hasPayload});
            } else if (folded(variant) == folded(ident->name)) {
                caseOnly.push_back({choiceName, &info, variant, hasPayload});
            }
        }
    }
    const bool caseMiss = exact.empty();
    std::vector<Match>& matches = caseMiss ? caseOnly : exact;
    if (matches.empty()) {
        return false;
    }
    std::sort(matches.begin(), matches.end(),
              [](const Match& a, const Match& b) {
                  return a.choice < b.choice;
              });
    const auto example = [](const Match& match) {
        return "`val value: " +
               spelledChoiceType(match.choice, match.info) + " = " +
               match.variant + (match.hasPayload ? "(...)" : "") + "`";
    };
    std::string message;
    if (caseMiss) {
        message = "`" + ident->name +
                  "` is not a case spelling here; did you mean `" +
                  matches.front().variant + "`, a case of choice `" +
                  matches.front().choice +
                  "`? Cases are case-sensitive. Hint: construct the case "
                  "where the expected type is known, for example " +
                  example(matches.front()) + ".";
    } else if (matches.size() == 1) {
        message = "`" + ident->name + "` is a case of choice `" +
                  matches.front().choice +
                  "`, not a variable: a case is constructed where the "
                  "expected type is known. Hint: annotate the binding, for "
                  "example " +
                  example(matches.front()) +
                  ", or pass the case where a `" +
                  spelledChoiceType(matches.front().choice,
                                    matches.front().info) +
                  "` is expected.";
    } else {
        std::string choices;
        std::string examples;
        for (size_t i = 0; i < matches.size(); ++i) {
            if (i != 0) {
                choices += i + 1 == matches.size() ? " and " : ", ";
                examples += " or ";
            }
            choices += "`" + matches[i].choice + "`";
            examples += example(matches[i]);
        }
        message = "`" + ident->name + "` is a case of choices " + choices +
                  ", not a variable: a case is constructed where the "
                  "expected type is known, and the name alone does not say "
                  "which choice. Hint: annotate the binding with the "
                  "choice you mean, for example " +
                  examples +
                  ", or pass the case where that choice is expected.";
    }
    reportError(ident, message, "CAT0116");
    type = makeUnknownType(ident->name);
    return true;
}

// Bare-case sibling/generic inference. The rule is the one
// the annotation, return, concrete-argument, and
// comparison-operand forms already follow: a bare case is
// constructed where its expected type is determined. A branch
// tail (or generic-call argument) holding a bare case in an
// expected-type position is therefore analyzed once, after
// the sibling branches (or the generic binding from the other
// arguments / expected result) are known, against the unique
// candidate type that declares the case -- so branch and
// argument order never change the result, two sibling choices
// declaring the same case stay ambiguous (CAT0116), and a
// generic argument with no other binder stays CAT0116.

namespace sema_detail {

Expr* bareBlockTailExpr(BlockStmt* block) {
    if (!block || block->statements.empty()) {
        return nullptr;
    }
    auto* tail = dynamic_cast<ExprStmt*>(block->statements.back().get());
    return tail ? tail->expr.get() : nullptr;
}

} // namespace sema_detail




std::vector<std::string>
SemanticAnalyzer::bareCaseNamesInExpectedPosition(Expr* expr) const {
    if (!expr) {
        return {};
    }
    const auto isDeclaredCase = [this](const std::string& name) {
        for (const auto& [choiceName, info] : analysisResult.choicesByName) {
            (void)choiceName;
            if (info.variants.contains(name)) {
                return true;
            }
        }
        return false;
    };
    std::vector<std::string> caseNames;
    const auto addName = [&caseNames](const std::string& name) {
        if (std::find(caseNames.begin(), caseNames.end(), name) ==
            caseNames.end()) {
            caseNames.push_back(name);
        }
    };
    // Collect the bare cases sitting in positions an expected
    // type propagates into, or whose own context (a method
    // receiver, a closure return, an `is`/comparison operand,
    // a `Show` position) can determine them once a sibling or
    // generic binding supplies the outer type: the expression
    // itself, a payload argument, a nested if/pick branch
    // tail, a collection element, a generic call's argument,
    // an Anchor payload, a closure result, a method receiver
    // and its arguments. Names bound inside the construct
    // (closure parameters, block bindings, pick pattern
    // bindings, scan items) are variables, never cases, and
    // are not collected. Deferring a construct whose bare
    // case a concrete parameter or field already determines
    // is harmless: resolution falls back to the plain
    // analysis when no sibling candidate determines it.
    using BoundNames = std::unordered_set<std::string>;
    std::function<void(Expr*, BoundNames)> collect;
    std::function<void(BlockStmt*, BoundNames)> collectBlock;
    std::function<void(Stmt*, BoundNames&)> collectStmt;
    const std::function<void(const PickPattern*, BoundNames&)>
        collectPatternNames =
            [&](const PickPattern* pattern, BoundNames& bound) {
                if (!pattern) {
                    return;
                }
                if (pattern->kind == PickPatternKind::Binding &&
                    pattern->name != "_") {
                    bound.insert(pattern->name);
                }
                for (const auto& element : pattern->elements) {
                    collectPatternNames(element.get(), bound);
                }
            };
    collectBlock = [&](BlockStmt* block, BoundNames bound) {
        if (!block) {
            return;
        }
        for (auto& stmt : block->statements) {
            collectStmt(stmt.get(), bound);
        }
    };
    collectStmt = [&](Stmt* stmt, BoundNames& bound) {
        if (!stmt) {
            return;
        }
        if (auto* bind = dynamic_cast<BindingStmt*>(stmt)) {
            collect(bind->value.get(), bound);
            if (bind->tuplePattern) {
                collectPatternNames(bind->tuplePattern.get(), bound);
            } else if (!bind->name.empty()) {
                bound.insert(bind->name);
            }
        } else if (auto* tryStmt = dynamic_cast<TryStmt*>(stmt)) {
            collect(tryStmt->expr.get(), bound);
            if (!tryStmt->name.empty()) {
                bound.insert(tryStmt->name);
            }
            BoundNames failBound = bound;
            if (!tryStmt->failName.empty()) {
                failBound.insert(tryStmt->failName);
            }
            collectBlock(tryStmt->failBlock.get(), failBound);
        } else if (auto* assign = dynamic_cast<AssignStmt*>(stmt)) {
            collect(assign->target.get(), bound);
            collect(assign->value.get(), bound);
        } else if (auto* exprStmt = dynamic_cast<ExprStmt*>(stmt)) {
            collect(exprStmt->expr.get(), bound);
        } else if (auto* returnStmt =
                       dynamic_cast<ReturnStmt*>(stmt)) {
            collect(returnStmt->value.get(), bound);
        } else if (auto* ifStmt = dynamic_cast<IfStmt*>(stmt)) {
            collect(ifStmt->condition.get(), bound);
            collectBlock(ifStmt->thenBlock.get(), bound);
            collectBlock(ifStmt->elseBlock.get(), bound);
        } else if (auto* loop = dynamic_cast<LoopStmt*>(stmt)) {
            collect(loop->condition.get(), bound);
            collectBlock(loop->body.get(), bound);
        } else if (auto* scan = dynamic_cast<ScanStmt*>(stmt)) {
            collect(scan->iterable.get(), bound);
            BoundNames scanBound = bound;
            scanBound.insert(scan->itemName);
            if (!scan->indexName.empty()) {
                scanBound.insert(scan->indexName);
            }
            collectBlock(scan->body.get(), scanBound);
        } else if (auto* pick = dynamic_cast<PickStmt*>(stmt)) {
            collect(pick->value.get(), bound);
            for (auto& branch : pick->branches) {
                BoundNames branchBound = bound;
                collectPatternNames(branch.pattern.get(),
                                    branchBound);
                collectBlock(branch.body.get(), branchBound);
            }
        } else if (auto* nested = dynamic_cast<BlockStmt*>(stmt)) {
            collectBlock(nested, bound);
        } else if (auto* scope = dynamic_cast<ScopeStmt*>(stmt)) {
            collectBlock(scope->body.get(), bound);
        } else if (auto* raw = dynamic_cast<RawStmt*>(stmt)) {
            collectBlock(raw->body.get(), bound);
        }
    };
    collect = [&](Expr* node, BoundNames bound) {
        if (!node) {
            return;
        }
        if (auto* ident = dynamic_cast<IdentExpr*>(node)) {
            if (!bound.contains(ident->name) &&
                isDeclaredCase(ident->name)) {
                addName(ident->name);
            }
            return;
        }
        if (auto* closure = dynamic_cast<ClosureExpr*>(node)) {
            for (const auto& param : closure->params) {
                bound.insert(param.name);
            }
            collect(closure->bodyExpr.get(), bound);
            collectBlock(closure->bodyBlock.get(), bound);
            return;
        }
        if (auto* call = dynamic_cast<CallExpr*>(node)) {
            auto* calleeIdent =
                dynamic_cast<IdentExpr*>(call->callee.get());
            if (calleeIdent && !bound.contains(calleeIdent->name) &&
                isDeclaredCase(calleeIdent->name) &&
                !lookupFunctionSignature(calleeIdent->name)) {
                addName(calleeIdent->name);
            } else if (!calleeIdent) {
                collect(call->callee.get(), bound);
            }
            for (auto& arg : call->args) {
                collect(arg.get(), bound);
            }
            return;
        }
        if (auto* member = dynamic_cast<MemberExpr*>(node)) {
            collect(member->object.get(), bound);
            return;
        }
        if (auto* index = dynamic_cast<IndexExpr*>(node)) {
            collect(index->object.get(), bound);
            collect(index->index.get(), bound);
            return;
        }
        if (auto* binary = dynamic_cast<BinaryExpr*>(node)) {
            collect(binary->left.get(), bound);
            // The right side of `is` is a variant tag, not a
            // case construction.
            if (binary->op != "is") {
                collect(binary->right.get(), bound);
            }
            return;
        }
        if (auto* unary = dynamic_cast<UnaryExpr*>(node)) {
            collect(unary->operand.get(), bound);
            return;
        }
        if (auto* borrow = dynamic_cast<BorrowExpr*>(node)) {
            collect(borrow->target.get(), bound);
            return;
        }
        if (auto* tuple = dynamic_cast<TupleExpr*>(node)) {
            for (auto& element : tuple->elements) {
                collect(element.get(), bound);
            }
            return;
        }
        if (auto* shape = dynamic_cast<ShapeInitExpr*>(node)) {
            for (auto& field : shape->fields) {
                collect(field.value.get(), bound);
            }
            return;
        }
        if (auto* fstring = dynamic_cast<FStringExpr*>(node)) {
            for (auto& part : fstring->parts) {
                collect(part.expr.get(), bound);
            }
            return;
        }
        if (auto* ifExpr = dynamic_cast<IfExpr*>(node)) {
            collect(ifExpr->condition.get(), bound);
            collectBlock(ifExpr->thenBlock.get(), bound);
            collectBlock(ifExpr->elseBlock.get(), bound);
            return;
        }
        if (auto* pickExpr = dynamic_cast<PickExpr*>(node)) {
            collect(pickExpr->value.get(), bound);
            for (auto& branch : pickExpr->branches) {
                BoundNames branchBound = bound;
                collectPatternNames(branch.pattern.get(),
                                    branchBound);
                collectBlock(branch.body.get(), branchBound);
            }
            return;
        }
        if (auto* arrayExpr = dynamic_cast<ArrayExpr*>(node)) {
            for (auto& element : arrayExpr->elements) {
                collect(element.get(), bound);
            }
            return;
        }
    };
    collect(expr, {});
    return caseNames;
}

bool SemanticAnalyzer::registerDeferredBareCase(Expr* expr, size_t index) {
    if (!expr || deferredBareCaseExprs.contains(expr)) {
        return false;
    }
    std::vector<std::string> caseNames =
        bareCaseNamesInExpectedPosition(expr);
    if (caseNames.empty()) {
        return false;
    }
    DeferredBareCaseExpr record;
    record.expr = expr;
    record.caseNames = std::move(caseNames);
    record.index = index;
    deferredBareCaseExprs[expr] = std::move(record);
    return true;
}

bool SemanticAnalyzer::bareCaseCandidateDetermines(
    Expr* expr, const std::vector<std::string>& caseNames,
    const ResolvedType& rawCandidate) const {
    ResolvedType candidate =
        numeric_literals::normalizeInferredLiteralType(rawCandidate);
    if (candidate.isUnknown() || candidate.isOpaqueExternal() ||
        candidate.name == "Never") {
        return false;
    }
    const std::string candidateView = candidate.viewKind;
    candidate = peelRefType(candidate);
    (void)caseNames;
    // The candidate must match the construct's outer shape
    // and determine every bare case inside it at the position
    // that case occupies: a direct case needs the candidate
    // itself to be its choice (a Vec[Color] sibling does not
    // construct a bare `green` branch), a collection literal
    // needs the same collection with an element type that
    // determines its elements, a closure needs an `fn`
    // candidate whose return type determines its results, and
    // a construct with its own determining context (a method
    // receiver, an `is`/comparison operand, a `Show`
    // position) needs the candidate to be the one type that
    // construct can produce. Anything else is a sibling
    // mismatch, never a determination by a type that merely
    // mentions the case's choice somewhere inside it.
    const auto subDetermines = [this](Expr* node,
                                      const ResolvedType& expected) {
        const std::vector<std::string> names =
            bareCaseNamesInExpectedPosition(node);
        if (names.empty() || bareCaseExprShadowed(node)) {
            const auto peek = peekBareCaseExprType(node);
            return !peek.has_value() ||
                   mergeCandidateTypes(peelRefType(*peek),
                                       peelRefType(expected))
                       .has_value() ||
                   bareArgOptionViable(*peek, expected);
        }
        return bareCaseCandidateDetermines(node, names, expected);
    };
    if (auto* ident = dynamic_cast<IdentExpr*>(expr)) {
        const ChoiceInfo* info = lookupChoiceForType(candidate);
        return info && info->variants.contains(ident->name);
    }
    if (auto* closure = dynamic_cast<ClosureExpr*>(expr)) {
        if (candidate.name != "Fn" || candidate.params.empty()) {
            return false;
        }
        if (candidate.params.size() - 1 != closure->params.size()) {
            // The sibling `fn` type still selects this closure
            // for the precise arity diagnostic.
            return true;
        }
        std::vector<Expr*> results;
        collectClosureResultExprs(closure, results);
        return std::all_of(
            results.begin(), results.end(), [&](Expr* result) {
                return subDetermines(result, candidate.params.back());
            });
    }
    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        if (isAnchorStaticConstructorCall(call->callee.get())) {
            return candidate.name == "Anchor" &&
                   candidate.params.size() == 1 &&
                   !call->args.empty() &&
                   subDetermines(call->args.front().get(),
                                 candidate.params.front());
        }
        if (auto* calleeIdent =
                dynamic_cast<IdentExpr*>(call->callee.get());
            calleeIdent &&
            !bareCaseOwners(calleeIdent->name).empty() &&
            !lookupFunctionSignature(calleeIdent->name)) {
            const ChoiceInfo* info = lookupChoiceForType(candidate);
            if (!info || !info->variants.contains(calleeIdent->name)) {
                return false;
            }
            const auto templates = substitutedPayloadTemplates(
                info, candidate, calleeIdent->name);
            for (size_t i = 0; i < call->args.size() &&
                                i < templates.size();
                 ++i) {
                if (!subDetermines(call->args[i].get(),
                                   templates[i])) {
                    return false;
                }
            }
            return true;
        }
    }
    if (auto* arrayExpr = dynamic_cast<ArrayExpr*>(expr)) {
        const std::string expectedName = arrayExpr->isVec    ? "Vec"
                                         : arrayExpr->isSet  ? "Set"
                                         : arrayExpr->isMap  ? "Map"
                                                             : "Array";
        if (candidate.name != expectedName ||
            candidate.params.empty()) {
            return false;
        }
        for (size_t i = 0; i < arrayExpr->elements.size(); ++i) {
            const size_t pool = arrayExpr->isMap ? i % 2 : 0;
            if (pool >= candidate.params.size() ||
                !subDetermines(arrayExpr->elements[i].get(),
                               candidate.params[pool])) {
                return false;
            }
        }
        return true;
    }
    if (auto* tuple = dynamic_cast<TupleExpr*>(expr)) {
        if (candidate.name != "Tuple" ||
            candidate.params.size() != tuple->elements.size()) {
            return false;
        }
        for (size_t i = 0; i < tuple->elements.size(); ++i) {
            if (!subDetermines(tuple->elements[i].get(),
                               candidate.params[i])) {
                return false;
            }
        }
        return true;
    }
    if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        Expr* tails[] = {bareBlockTailExpr(ifExpr->thenBlock.get()),
                         bareBlockTailExpr(ifExpr->elseBlock.get())};
        return std::all_of(
            std::begin(tails), std::end(tails), [&](Expr* tail) {
                return !tail || subDetermines(tail, candidate);
            });
    }
    if (auto* pickExpr = dynamic_cast<PickExpr*>(expr)) {
        return std::all_of(
            pickExpr->branches.begin(), pickExpr->branches.end(),
            [&](PickBranch& branch) {
                Expr* tail = bareBlockTailExpr(branch.body.get());
                return !tail || subDetermines(tail, candidate);
            });
    }
    if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
        return (candidateView == "ref" ||
                candidateView == "ref mut") &&
               subDetermines(borrow->target.get(), candidate);
    }
    // Constructs with their own determining context, and
    // calls whose return type is already fixed: the candidate
    // determines the construct when exactly one type it can
    // produce merges with the candidate. The final analysis
    // against the candidate then runs the construct's own
    // context filter (method, tag, `Equal`, `Show`) with the
    // candidate as its expected result.
    const std::vector<ResolvedType> options =
        bareCaseConstructCandidates(expr);
    size_t merging = 0;
    for (const ResolvedType& option : options) {
        if (mergeCandidateTypes(peelRefType(option), candidate)
                .has_value()) {
            ++merging;
        }
    }
    return merging == 1;
}

bool SemanticAnalyzer::deferredBareCaseHasDeterminingCandidate(
    Expr* expr, const std::vector<ResolvedType>& candidates) const {
    const auto it = deferredBareCaseExprs.find(expr);
    if (it == deferredBareCaseExprs.end()) {
        return false;
    }
    // Exactly one distinct determining candidate, mirroring
    // resolveDeferredBareCase: two determining siblings stay
    // ambiguous and resolve last, with the CAT0116 tutor.
    std::vector<ResolvedType> determining;
    for (const ResolvedType& candidate : candidates) {
        if (!bareCaseCandidateDetermines(expr, it->second.caseNames,
                                         candidate)) {
            continue;
        }
        ResolvedType normalized =
            numeric_literals::normalizeInferredLiteralType(candidate);
        if (normalized.viewKind == "ref" ||
            normalized.viewKind == "ref mut") {
            normalized.viewKind.clear();
            normalized.viewScope.clear();
            normalized.scopeName.clear();
        }
        if (std::none_of(determining.begin(), determining.end(),
                         [&normalized](const ResolvedType& seen) {
                             return sameType(seen, normalized);
                         })) {
            determining.push_back(normalized);
        }
    }
    return determining.size() == 1;
}

bool SemanticAnalyzer::deferredBareCaseSelfDetermining(Expr* expr) {
    if (!expr) {
        return false;
    }
    // A construct whose own context or concrete subexpression
    // already determines its type resolves before its deferred
    // siblings, so its type can determine them in either
    // order. A construct whose bare cases only agree with
    // each other (both branch tails bare, both closure
    // returns bare) is not self-determining: agreement of
    // names alone never determines a type.
    if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        Expr* tails[] = {bareBlockTailExpr(ifExpr->thenBlock.get()),
                         bareBlockTailExpr(ifExpr->elseBlock.get())};
        return std::any_of(std::begin(tails), std::end(tails),
                           [this](Expr* tail) {
                               return tail &&
                                      (bareCaseNamesInExpectedPosition(tail)
                                           .empty() ||
                                       deferredBareCaseSelfDetermining(tail));
                           });
    }
    if (auto* pickExpr = dynamic_cast<PickExpr*>(expr)) {
        return std::any_of(
            pickExpr->branches.begin(), pickExpr->branches.end(),
            [this](PickBranch& branch) {
                Expr* tail = bareBlockTailExpr(branch.body.get());
                return tail &&
                       (bareCaseNamesInExpectedPosition(tail).empty() ||
                        deferredBareCaseSelfDetermining(tail));
            });
    }
    if (auto* closure = dynamic_cast<ClosureExpr*>(expr)) {
        std::vector<Expr*> results;
        collectClosureResultExprs(closure, results);
        const bool concreteResult = std::any_of(
            results.begin(), results.end(), [this](Expr* result) {
                return bareCaseNamesInExpectedPosition(result)
                           .empty() ||
                       deferredBareCaseSelfDetermining(result);
            });
        if (!concreteResult) {
            return false;
        }
        const std::vector<ResolvedType> candidates =
            bareCaseConstructCandidates(expr);
        return candidates.size() == 1 &&
               !typeHasUnknownLeaf(candidates.front());
    }
    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        if (dynamic_cast<MemberExpr*>(call->callee.get())) {
            // A method receiver selected by its method, or a
            // `Show` position selected by the contract.
            const std::vector<ResolvedType> candidates =
                bareCaseConstructCandidates(expr);
            return candidates.size() == 1 &&
                   !typeHasUnknownLeaf(candidates.front());
        }
        // A concrete function (or closure variable) parameter
        // determines a bare argument exactly like an annotated
        // binding: `choose_pick(left)` needs no annotation on
        // the binding holding its result.
        if (auto* calleeIdent =
                dynamic_cast<IdentExpr*>(call->callee.get())) {
            std::vector<ResolvedType> paramTypes;
            bool concreteParams = false;
            if (const FunctionSignature* signature =
                    lookupFunctionSignature(calleeIdent->name);
                signature && !signature->isGeneric()) {
                paramTypes = signature->paramTypes;
                concreteParams = true;
            } else if (const auto symbol =
                           lookupSymbol(calleeIdent->name);
                       symbol &&
                       symbol->kind == SymbolKind::Variable &&
                       symbol->type.name == "Fn" &&
                       !symbol->type.params.empty()) {
                paramTypes.assign(symbol->type.params.begin(),
                                  symbol->type.params.end() - 1);
                concreteParams = true;
            }
            if (concreteParams) {
                for (size_t i = 0; i < call->args.size(); ++i) {
                    Expr* arg = call->args[i].get();
                    const std::vector<std::string> names =
                        bareCaseNamesInExpectedPosition(arg);
                    if (names.empty() || bareCaseExprShadowed(arg) ||
                        deferredBareCaseSelfDetermining(arg)) {
                        continue;
                    }
                    if (i >= paramTypes.size() ||
                        !bareCaseCandidateDetermines(
                            arg, names, peelRefType(paramTypes[i]))) {
                        return false;
                    }
                }
                return true;
            }
        }
        return std::any_of(
            call->args.begin(), call->args.end(),
            [this](std::unique_ptr<Expr>& arg) {
                return bareCaseNamesInExpectedPosition(arg.get())
                           .empty() ||
                       deferredBareCaseSelfDetermining(arg.get());
            });
    }
    if (auto* shape = dynamic_cast<ShapeInitExpr*>(expr)) {
        // A non-generic shape literal's field types determine
        // bare field values like annotated bindings.
        const ShapeInfo* info = lookupShape(shape->name);
        if (!info || !info->typeParams.empty()) {
            return false;
        }
        return std::all_of(
            shape->fields.begin(), shape->fields.end(),
            [this, info](const ShapeInitField& field) {
                const std::vector<std::string> names =
                    bareCaseNamesInExpectedPosition(field.value.get());
                if (names.empty() ||
                    bareCaseExprShadowed(field.value.get()) ||
                    deferredBareCaseSelfDetermining(
                        field.value.get())) {
                    return true;
                }
                const auto it = info->fields.find(field.name);
                return it != info->fields.end() &&
                       bareCaseCandidateDetermines(
                           field.value.get(), names,
                           peelRefType(it->second));
            });
    }
    if (auto* arrayExpr = dynamic_cast<ArrayExpr*>(expr)) {
        // A concrete sibling element determines the pool; a
        // map's key and value pools determine separately, so
        // both pools need a concrete or self-determining
        // element before the literal resolves first.
        const auto poolDetermined = [this, arrayExpr](size_t pool) {
            bool any = false;
            for (size_t i = 0; i < arrayExpr->elements.size();
                 ++i) {
                if (arrayExpr->isMap && i % 2 != pool) {
                    continue;
                }
                any = true;
                Expr* element = arrayExpr->elements[i].get();
                if (bareCaseNamesInExpectedPosition(element)
                        .empty() ||
                    deferredBareCaseSelfDetermining(element)) {
                    return true;
                }
            }
            return !any;
        };
        return poolDetermined(0) &&
               (!arrayExpr->isMap || poolDetermined(1));
    }
    if (auto* binary = dynamic_cast<BinaryExpr*>(expr)) {
        // `is`, a comparison, and an operator method carry
        // their own determining context.
        const std::vector<ResolvedType> candidates =
            bareCaseConstructCandidates(expr);
        return candidates.size() == 1 &&
               !typeHasUnknownLeaf(candidates.front());
    }
    if (auto* member = dynamic_cast<MemberExpr*>(expr)) {
        return deferredBareCaseSelfDetermining(member->object.get());
    }
    if (auto* index = dynamic_cast<IndexExpr*>(expr)) {
        return deferredBareCaseSelfDetermining(index->object.get());
    }
    if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
        return deferredBareCaseSelfDetermining(borrow->target.get());
    }
    if (auto* unary = dynamic_cast<UnaryExpr*>(expr)) {
        return unary->op == "not" ||
               deferredBareCaseSelfDetermining(unary->operand.get());
    }
    if (auto* fstring = dynamic_cast<FStringExpr*>(expr)) {
        return std::all_of(
            fstring->parts.begin(), fstring->parts.end(),
            [this](FStringPart& part) {
                if (!part.expr ||
                    bareCaseNamesInExpectedPosition(part.expr.get())
                        .empty()) {
                    return true;
                }
                const std::vector<ResolvedType> candidates =
                    bareCaseConstructCandidates(part.expr.get());
                size_t viable = 0;
                for (const ResolvedType& candidate : candidates) {
                    if (!typeHasUnknownLeaf(candidate) &&
                        satisfiesContract(candidate, "Show", {},
                                          currentBounds)) {
                        ++viable;
                    }
                }
                return viable == 1;
            });
    }
    if (auto* tuple = dynamic_cast<TupleExpr*>(expr)) {
        return std::all_of(
            tuple->elements.begin(), tuple->elements.end(),
            [this](std::unique_ptr<Expr>& element) {
                return bareCaseNamesInExpectedPosition(element.get())
                           .empty() ||
                       deferredBareCaseSelfDetermining(element.get());
            });
    }
    return false;
}

bool SemanticAnalyzer::tryDeferBareCaseExpr(
    Expr* expr, const ResolvedType* expectedType, bool valueRequired) {
    const auto it = deferredBareCaseExprs.find(expr);
    if (it == deferredBareCaseExprs.end() || expectedType ||
        !valueRequired) {
        return false;
    }
    // A local variable of the same name keeps its meaning (the
    // comparison-operand rule): `val green: Color = red` then a
    // branch tail or generic argument `green` reads the
    // variable, never constructs the case. The same holds for
    // a closure variable shadowing a generic function or a
    // payload case name in call position.
    const IdentExpr* head = dynamic_cast<const IdentExpr*>(expr);
    if (!head) {
        if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
            head = dynamic_cast<const IdentExpr*>(call->callee.get());
        }
    }
    if (head) {
        const auto sym = lookupSymbol(head->name);
        if (sym && sym->kind == SymbolKind::Variable) {
            return false;
        }
    }
    it->second.scope = scopes.currentScope();
    it->second.lexicalDepth = lexicalScopeDepth;
    it->second.conditionalDepth = conditionalDepth;
    it->second.rawDepth = rawDepth;
    it->second.encountered = true;
    it->second.fnCategories = snapshotFnCategories();
    analysisResult.exprTypes[expr] = makeUnknownType();
    return true;
}

bool SemanticAnalyzer::deferredBareCaseEncountered(const Expr* expr) const {
    const auto it = deferredBareCaseExprs.find(expr);
    return it != deferredBareCaseExprs.end() && it->second.encountered;
}

void SemanticAnalyzer::eraseDeferredBareCase(const Expr* expr) {
    deferredBareCaseExprs.erase(expr);
}

} // namespace claw::frontend
