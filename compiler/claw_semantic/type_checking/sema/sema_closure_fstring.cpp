#include "claw_semantic/type_checking/sema/sema_internal.h"
#include "claw_semantic/type_checking/numeric_literals.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace claw::frontend {

using namespace sema_detail;
using namespace numeric_literals;

namespace {

// Free-variable collection for closure captures. A name is a capture
// candidate when it is read (or assigned) inside the closure body
// without being bound there; semantic analysis then keeps only the
// candidates that resolve to outer variables. Nested closures bind
// their own parameters, and their free names are captures of the
// outer closure too.
struct CaptureCollector {
    std::vector<std::string> uses;
    std::vector<std::string> mutations;
    // Method calls whose receiver root is a capture candidate.
    // Whether the method mutates (`ref mut self`) is only known
    // after the body is analyzed, so the callee is recorded here
    // and resolved against the recorded method signature then:
    // a mutating method on a capture is a capture mutation exactly
    // like an assignment to it (the environment slot must be the
    // storage the method writes through, across calls).
    std::vector<std::pair<std::string, const Expr*>> methodCalls;
    // View-alias tracking: a local binding that may hold
    // the same borrowed view as a capture (`var s = r`,
    // an if/pick merge of `r`, a pick payload of
    // `Some(r)`, a nested closure returning `r`, an
    // extraction from a container holding it). Writing
    // through the alias writes through the capture, but
    // the assignment root is the bound local, so the
    // plain mutation walk missed it: check passed, the
    // write landed in the environment snapshot copy and
    // never reached the owner (or native admission
    // rejected it as unsupported). Alias mutations are
    // recorded against the underlying free names and
    // only applied when that capture is a borrowed view;
    // an owned copy alias (`var s = x; s = 42`) stays a
    // plain local write.
    std::unordered_map<std::string,
                       std::unordered_set<std::string>>
        aliases;
    std::unordered_map<std::string,
                       std::unordered_set<std::string>>
        closureReturnAliases;
    std::unordered_set<std::string> aliasMutations;
    // Call arguments that may be lent `ref mut` to a
    // helper (`grow(text)` where grow takes
    // `ref mut String`): resolved against the callee
    // signature after the body is analyzed, exactly like
    // mutating method calls. `viaAlias` arguments only
    // mutate when the capture is a borrowed view.
    struct RefMutArgCall {
        std::string root;
        const Expr* call;
        size_t argIndex;
        bool viaAlias;
    };
    std::vector<RefMutArgCall> refMutArgCalls;

    // Root variable of a place chain (`p.field`, `a[i].field`).
    static std::string rootName(const Expr* node) {
        while (node != nullptr) {
            if (auto* ident = dynamic_cast<const IdentExpr*>(node)) {
                return ident->name;
            }
            if (auto* member = dynamic_cast<const MemberExpr*>(node)) {
                node = member->object.get();
            } else if (auto* index = dynamic_cast<const IndexExpr*>(node)) {
                node = index->object.get();
            } else {
                return {};
            }
        }
        return {};
    }

    void use(const std::string& name, const std::unordered_set<std::string>& bound) {
        if (!bound.contains(name) &&
            std::find(uses.begin(), uses.end(), name) == uses.end()) {
            uses.push_back(name);
        }
    }

    void mutate(const std::string& name, const std::unordered_set<std::string>& bound) {
        use(name, bound);
        if (!bound.contains(name) &&
            std::find(mutations.begin(), mutations.end(), name) == mutations.end()) {
            mutations.push_back(name);
        }
    }

    void mutateAlias(const std::string& root) {
        const auto found = aliases.find(root);
        if (found == aliases.end()) {
            return;
        }
        for (const std::string& underlying : found->second) {
            aliasMutations.insert(underlying);
        }
    }

    // Free names whose borrowed view `node` may alias.
    std::unordered_set<std::string> aliasRoots(
        const Expr* node,
        const std::unordered_set<std::string>& bound) {
        std::unordered_set<std::string> roots;
        if (!node) {
            return roots;
        }
        if (auto* ident = dynamic_cast<const IdentExpr*>(node)) {
            const auto found = aliases.find(ident->name);
            if (found != aliases.end()) {
                return found->second;
            }
            if (!bound.contains(ident->name)) {
                roots.insert(ident->name);
            }
            return roots;
        }
        if (auto* borrow = dynamic_cast<const BorrowExpr*>(node)) {
            return aliasRoots(borrow->target.get(), bound);
        }
        if (auto* member = dynamic_cast<const MemberExpr*>(node)) {
            return aliasRoots(member->object.get(), bound);
        }
        if (auto* index = dynamic_cast<const IndexExpr*>(node)) {
            return aliasRoots(index->object.get(), bound);
        }
        if (auto* ifExpr = dynamic_cast<const IfExpr*>(node)) {
            for (const BlockStmt* branch :
                 {ifExpr->thenBlock.get(),
                  ifExpr->elseBlock.get()}) {
                if (branch && !branch->statements.empty()) {
                    if (auto* tail = dynamic_cast<const ExprStmt*>(
                            branch->statements.back().get())) {
                        const auto part =
                            aliasRoots(tail->expr.get(), bound);
                        roots.insert(part.begin(), part.end());
                    }
                }
            }
            return roots;
        }
        if (auto* pick = dynamic_cast<const PickExpr*>(node)) {
            const auto scrutinee =
                aliasRoots(pick->value.get(), bound);
            for (const auto& branch : pick->branches) {
                const auto saved = aliases;
                std::unordered_set<std::string> branchBound =
                    bound;
                patternNames(branch.pattern.get(), branchBound);
                for (const std::string& name : branchBound) {
                    if (!bound.contains(name)) {
                        aliases[name] = scrutinee;
                    }
                }
                if (branch.body &&
                    !branch.body->statements.empty()) {
                    if (auto* tail = dynamic_cast<const ExprStmt*>(
                            branch.body->statements.back().get())) {
                        const auto part =
                            aliasRoots(tail->expr.get(),
                                       branchBound);
                        roots.insert(part.begin(), part.end());
                    }
                }
                aliases = saved;
            }
            return roots;
        }
        if (auto* call = dynamic_cast<const CallExpr*>(node)) {
            if (auto* ident =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                const auto found =
                    closureReturnAliases.find(ident->name);
                if (found != closureReturnAliases.end()) {
                    return found->second;
                }
                // Choice/carrier constructor wrapping the
                // view: the payload aliases the argument.
                for (const auto& arg : call->args) {
                    const auto part =
                        aliasRoots(arg.get(), bound);
                    roots.insert(part.begin(), part.end());
                }
                return roots;
            }
            if (auto* member = dynamic_cast<const MemberExpr*>(
                    call->callee.get())) {
                static const std::unordered_set<std::string>
                    extractions = {"get", "get_mut", "try_get",
                                   "try_get_mut", "pop", "span",
                                   "try_span", "replace",
                                   "remove", "insert"};
                if (extractions.contains(member->member)) {
                    return aliasRoots(member->object.get(),
                                      bound);
                }
            }
            return roots;
        }
        if (auto* tuple = dynamic_cast<const TupleExpr*>(node)) {
            for (const auto& element : tuple->elements) {
                const auto part =
                    aliasRoots(element.get(), bound);
                roots.insert(part.begin(), part.end());
            }
            return roots;
        }
        if (auto* array = dynamic_cast<const ArrayExpr*>(node)) {
            for (const auto& element : array->elements) {
                const auto part =
                    aliasRoots(element.get(), bound);
                roots.insert(part.begin(), part.end());
            }
            return roots;
        }
        if (auto* shape = dynamic_cast<const ShapeInitExpr*>(node)) {
            for (const auto& field : shape->fields) {
                const auto part =
                    aliasRoots(field.value.get(), bound);
                roots.insert(part.begin(), part.end());
            }
            return roots;
        }
        return roots;
    }

    void patternNames(const PickPattern* pattern, std::unordered_set<std::string>& bound) {
        if (!pattern) {
            return;
        }
        if (pattern->kind == PickPatternKind::Binding && pattern->name != "_") {
            bound.insert(pattern->name);
        }
        for (const auto& element : pattern->elements) {
            patternNames(element.get(), bound);
        }
    }

    void expr(const Expr* node, std::unordered_set<std::string> bound) {
        if (!node) {
            return;
        }
        if (auto* ident = dynamic_cast<const IdentExpr*>(node)) {
            use(ident->name, bound);
        } else if (auto* binary = dynamic_cast<const BinaryExpr*>(node)) {
            expr(binary->left.get(), bound);
            // `value is variant`: the right side is a variant tag,
            // not a variable read.
            if (binary->op != "is") {
                expr(binary->right.get(), bound);
            }
        } else if (auto* unary = dynamic_cast<const UnaryExpr*>(node)) {
            expr(unary->operand.get(), bound);
        } else if (auto* call = dynamic_cast<const CallExpr*>(node)) {
            if (auto* member = dynamic_cast<const MemberExpr*>(call->callee.get())) {
                const std::string root = rootName(member->object.get());
                if (!root.empty() && !bound.contains(root)) {
                    methodCalls.emplace_back(root, call->callee.get());
                }
                if (!root.empty()) {
                    const auto found = aliases.find(root);
                    if (found != aliases.end()) {
                        for (const std::string& underlying :
                             found->second) {
                            methodCalls.emplace_back(
                                underlying, call->callee.get());
                        }
                    }
                }
            }
            expr(call->callee.get(), bound);
            for (size_t i = 0; i < call->args.size(); ++i) {
                const Expr* arg = call->args[i].get();
                if (!dynamic_cast<const BorrowExpr*>(arg)) {
                    const std::string direct = rootName(arg);
                    const auto roots = aliasRoots(arg, bound);
                    if (!direct.empty() &&
                        !bound.contains(direct) &&
                        roots.contains(direct)) {
                        refMutArgCalls.push_back(
                            {direct, call, i, false});
                    } else {
                        for (const std::string& root : roots) {
                            refMutArgCalls.push_back(
                                {root, call, i, true});
                        }
                    }
                }
                expr(arg, bound);
            }
        } else if (auto* member = dynamic_cast<const MemberExpr*>(node)) {
            expr(member->object.get(), bound);
        } else if (auto* index = dynamic_cast<const IndexExpr*>(node)) {
            expr(index->object.get(), bound);
            expr(index->index.get(), bound);
        } else if (auto* borrow = dynamic_cast<const BorrowExpr*>(node)) {
            expr(borrow->target.get(), bound);
            // `ref mut capture` lends the capture's storage out for
            // mutation, so the capture is mutated storage exactly
            // like an assignment target.
            if (borrow->isMutable) {
                const std::string root = rootName(borrow->target.get());
                if (!root.empty()) {
                    mutate(root, bound);
                    mutateAlias(root);
                }
            }
        } else if (auto* tuple = dynamic_cast<const TupleExpr*>(node)) {
            for (const auto& element : tuple->elements) {
                expr(element.get(), bound);
            }
        } else if (auto* array = dynamic_cast<const ArrayExpr*>(node)) {
            for (const auto& element : array->elements) {
                expr(element.get(), bound);
            }
        } else if (auto* shape = dynamic_cast<const ShapeInitExpr*>(node)) {
            for (const auto& field : shape->fields) {
                expr(field.value.get(), bound);
            }
        } else if (auto* ifExpr = dynamic_cast<const IfExpr*>(node)) {
            expr(ifExpr->condition.get(), bound);
            block(ifExpr->thenBlock.get(), bound);
            block(ifExpr->elseBlock.get(), bound);
        } else if (auto* pick = dynamic_cast<const PickExpr*>(node)) {
            expr(pick->value.get(), bound);
            const auto roots = aliasRoots(pick->value.get(), bound);
            for (const auto& branch : pick->branches) {
                std::unordered_set<std::string> branchBound = bound;
                patternNames(branch.pattern.get(), branchBound);
                const auto saved = aliases;
                for (const std::string& name : branchBound) {
                    if (!bound.contains(name) && !roots.empty()) {
                        aliases[name] = roots;
                    }
                }
                block(branch.body.get(), branchBound);
                aliases = saved;
            }
        } else if (auto* closure = dynamic_cast<const ClosureExpr*>(node)) {
            for (const auto& param : closure->params) {
                bound.insert(param.name);
            }
            expr(closure->bodyExpr.get(), bound);
            block(closure->bodyBlock.get(), bound);
        } else if (auto* fstring = dynamic_cast<const FStringExpr*>(node)) {
            for (const auto& part : fstring->parts) {
                expr(part.expr.get(), bound);
            }
        }
    }

    void block(const BlockStmt* node, std::unordered_set<std::string> bound) {
        if (!node) {
            return;
        }
        for (const auto& statement : node->statements) {
            stmt(statement.get(), bound);
        }
    }

    void stmt(const Stmt* node, std::unordered_set<std::string>& bound) {
        if (!node) {
            return;
        }
        if (auto* bind = dynamic_cast<const BindingStmt*>(node)) {
            expr(bind->value.get(), bound);
            const auto roots = aliasRoots(bind->value.get(), bound);
            if (bind->tuplePattern) {
                std::unordered_set<std::string> names;
                patternNames(bind->tuplePattern.get(), names);
                for (const std::string& name : names) {
                    if (!roots.empty()) {
                        aliases[name] = roots;
                    }
                }
                patternNames(bind->tuplePattern.get(), bound);
            } else if (!bind->name.empty()) {
                if (!roots.empty()) {
                    aliases[bind->name] = roots;
                }
                if (auto* closure = dynamic_cast<const ClosureExpr*>(
                        bind->value.get())) {
                    std::unordered_set<std::string> innerBound =
                        bound;
                    for (const auto& param : closure->params) {
                        innerBound.insert(param.name);
                    }
                    std::unordered_set<std::string> returned;
                    if (closure->bodyExpr) {
                        returned = aliasRoots(
                            closure->bodyExpr.get(), innerBound);
                    } else if (closure->bodyBlock &&
                               !closure->bodyBlock->statements
                                    .empty()) {
                        if (auto* tail =
                                dynamic_cast<const ExprStmt*>(
                                    closure->bodyBlock->statements
                                        .back()
                                        .get())) {
                            returned = aliasRoots(
                                tail->expr.get(), innerBound);
                        }
                    }
                    if (!returned.empty()) {
                        closureReturnAliases[bind->name] =
                            returned;
                    }
                }
                bound.insert(bind->name);
            }
        } else if (auto* tryStmt = dynamic_cast<const TryStmt*>(node)) {
            expr(tryStmt->expr.get(), bound);
            if (!tryStmt->name.empty()) {
                const auto roots =
                    aliasRoots(tryStmt->expr.get(), bound);
                if (!roots.empty()) {
                    aliases[tryStmt->name] = roots;
                }
                bound.insert(tryStmt->name);
            }
            std::unordered_set<std::string> failBound = bound;
            if (!tryStmt->failName.empty()) {
                failBound.insert(tryStmt->failName);
            }
            block(tryStmt->failBlock.get(), failBound);
        } else if (auto* assign = dynamic_cast<const AssignStmt*>(node)) {
            // Assignment to a capture, a field of it, or an element
            // of it all write the capture's storage.
            expr(assign->target.get(), bound);
            const std::string root = rootName(assign->target.get());
            if (!root.empty()) {
                mutate(root, bound);
                mutateAlias(root);
            }
            expr(assign->value.get(), bound);
            if (auto* ident = dynamic_cast<const IdentExpr*>(
                    assign->target.get())) {
                const auto roots =
                    aliasRoots(assign->value.get(), bound);
                if (!roots.empty()) {
                    aliases[ident->name] = roots;
                }
            }
        } else if (auto* exprStmt = dynamic_cast<const ExprStmt*>(node)) {
            expr(exprStmt->expr.get(), bound);
        } else if (auto* returnStmt = dynamic_cast<const ReturnStmt*>(node)) {
            expr(returnStmt->value.get(), bound);
        } else if (auto* ifStmt = dynamic_cast<const IfStmt*>(node)) {
            expr(ifStmt->condition.get(), bound);
            block(ifStmt->thenBlock.get(), bound);
            block(ifStmt->elseBlock.get(), bound);
        } else if (auto* loop = dynamic_cast<const LoopStmt*>(node)) {
            expr(loop->condition.get(), bound);
            block(loop->body.get(), bound);
        } else if (auto* scan = dynamic_cast<const ScanStmt*>(node)) {
            expr(scan->iterable.get(), bound);
            std::unordered_set<std::string> scanBound = bound;
            scanBound.insert(scan->itemName);
            if (!scan->indexName.empty()) {
                scanBound.insert(scan->indexName);
            }
            const auto saved = aliases;
            const auto roots =
                aliasRoots(scan->iterable.get(), bound);
            if (!roots.empty()) {
                aliases[scan->itemName] = roots;
            }
            block(scan->body.get(), scanBound);
            aliases = saved;
        } else if (auto* pick = dynamic_cast<const PickStmt*>(node)) {
            expr(pick->value.get(), bound);
            const auto roots = aliasRoots(pick->value.get(), bound);
            for (const auto& branch : pick->branches) {
                std::unordered_set<std::string> branchBound = bound;
                patternNames(branch.pattern.get(), branchBound);
                const auto saved = aliases;
                for (const std::string& name : branchBound) {
                    if (!bound.contains(name) && !roots.empty()) {
                        aliases[name] = roots;
                    }
                }
                block(branch.body.get(), branchBound);
                aliases = saved;
            }
        } else if (auto* nested = dynamic_cast<const BlockStmt*>(node)) {
            block(nested, bound);
        } else if (auto* scope = dynamic_cast<const ScopeStmt*>(node)) {
            block(scope->body.get(), bound);
        } else if (auto* raw = dynamic_cast<const RawStmt*>(node)) {
            block(raw->body.get(), bound);
        }
    }
};


// A block closure whose every path returns has block type Never;
// its return type is the type of the returned values.
void collectReturnTypes(
    const SemanticAnalyzer& sema, const Stmt* stmt,
    std::vector<ResolvedType>& out) {
    if (!stmt) {
        return;
    }
    if (auto* returnStmt = dynamic_cast<const ReturnStmt*>(stmt)) {
        if (returnStmt->value) {
            if (const ResolvedType* type = sema.lookupExprType(returnStmt->value.get())) {
                out.push_back(*type);
            }
        } else {
            ResolvedType unit;
            unit.name = "Unit";
            unit.category = TypeCategory::Plain;
            out.push_back(unit);
        }
        return;
    }
    if (auto* block = dynamic_cast<const BlockStmt*>(stmt)) {
        for (const auto& nested : block->statements) {
            collectReturnTypes(sema, nested.get(), out);
        }
    } else if (auto* ifStmt = dynamic_cast<const IfStmt*>(stmt)) {
        collectReturnTypes(sema, ifStmt->thenBlock.get(), out);
        collectReturnTypes(sema, ifStmt->elseBlock.get(), out);
    } else if (auto* loop = dynamic_cast<const LoopStmt*>(stmt)) {
        collectReturnTypes(sema, loop->body.get(), out);
    } else if (auto* scan = dynamic_cast<const ScanStmt*>(stmt)) {
        collectReturnTypes(sema, scan->body.get(), out);
    } else if (auto* pick = dynamic_cast<const PickStmt*>(stmt)) {
        for (const auto& branch : pick->branches) {
            collectReturnTypes(sema, branch.body.get(), out);
        }
    } else if (auto* scope = dynamic_cast<const ScopeStmt*>(stmt)) {
        collectReturnTypes(sema, scope->body.get(), out);
    } else if (auto* raw = dynamic_cast<const RawStmt*>(stmt)) {
        collectReturnTypes(sema, raw->body.get(), out);
    }
    // Nested closures keep their own returns; do not descend into
    // expression statements.
}

bool isBuiltinShowType(const ResolvedType& type) {
    static const std::unordered_set<std::string> showTypes = {
        "Bool", "Char", "Str", "String",
        "Int8", "Int16", "Int32", "Int64", "Int128",
        "UInt8", "UInt16", "UInt32", "UInt64", "UInt128",
        "Float32", "Float64", "USize",
        // Unsuffixed literals interpolate as their default types
        // (Int32/Float64), exactly as print renders them.
        "IntLiteral", "FloatLiteral"};
    return showTypes.contains(canonicalTypeName(type.name));
}

} // namespace

bool SemanticAnalyzer::typeHasShow(const ResolvedType& type) const {
    ResolvedType peeled = type;
    peeled.viewKind.clear();
    peeled.viewScope.clear();
    if (peeled.isUnknown() || peeled.name == "Unit") {
        return false;
    }
    if (isBuiltinShowType(peeled)) {
        return true;
    }
    // The same satisfaction `.show()` uses: hand-written and
    // `@derive`d impls, containers of Show values, and a generic
    // parameter whose bound promises Show. Set/Map/Queue do not
    // satisfy it (no decided text form), so interpolation of
    // one rejects here in `check`, like every Show position.
    return typeImplementsContract(peeled, "Show", {});
}

void SemanticAnalyzer::reportBorrowClosureStore(
    const Expr* value, const ResolvedType& valueType,
    const std::string& storedWhere) {
    if (valueType.name != "Fn" || !valueType.isView()) {
        return;
    }
    reportError(
        value,
        "This closure captures by borrow, so it cannot be stored " +
            storedWhere +
            " where it may outlive the captured variables. Hint: "
            "write `move |...| ...` to take ownership of the "
            "captures, or keep the closure local and only call it.",
        "CAT0114");
}


namespace {

// True when a type tree carries an Fn node anywhere (the type
// itself, a Maybe/Result payload, a generic argument): only
// those symbols have a closure-capture category worth
// tracking flow-sensitively.
bool typeContainsFnDeep(const ResolvedType& type) {
    if (type.name == "Fn") {
        return true;
    }
    return std::any_of(
        type.params.begin(), type.params.end(),
        [](const ResolvedType& param) {
            return typeContainsFnDeep(param);
        });
}

void collectCategories(
    const ResolvedType& type, std::vector<TypeCategory>& out) {
    out.push_back(type.category);
    for (const ResolvedType& param : type.params) {
        collectCategories(param, out);
    }
}

bool applyCategories(
    ResolvedType& type, const std::vector<TypeCategory>& categories,
    size_t& index) {
    if (index >= categories.size()) {
        return false;
    }
    type.category = categories[index++];
    for (ResolvedType& param : type.params) {
        if (!applyCategories(param, categories, index)) {
            return false;
        }
    }
    return true;
}

// May-borrow lattice: a slot that may hold a borrow capture on
// some path is View, else may-owned is Owned, else Plain.
TypeCategory joinCategory(TypeCategory left, TypeCategory right) {
    if (left == TypeCategory::View || right == TypeCategory::View) {
        return TypeCategory::View;
    }
    if (left == TypeCategory::Owned || right == TypeCategory::Owned) {
        return TypeCategory::Owned;
    }
    if (left == TypeCategory::Plain || right == TypeCategory::Plain) {
        return TypeCategory::Plain;
    }
    return left;
}

} // namespace

FnCategoryState SemanticAnalyzer::snapshotFnCategories() {
    FnCategoryState state;
    std::unordered_set<const Symbol*> seen;
    for (Scope* scope = scopes.currentScope(); scope != nullptr;
         scope = scope->parent) {
        for (const auto& [name, symbol] : scope->symbols) {
            (void)name;
            // Fn presence first: most bindings carry no
            // fn category to snapshot, and checking that
            // before the dedup set keeps a deep scope
            // chain of plain bindings from allocating a
            // hash node per symbol per snapshot. The
            // dedup still guards fn symbols reachable
            // from more than one scope.
            if (!symbol || symbol->kind != SymbolKind::Variable ||
                !typeContainsFnDeep(symbol->type) ||
                !seen.insert(symbol.get()).second) {
                continue;
            }
            std::vector<TypeCategory> categories;
            collectCategories(symbol->type, categories);
            state.emplace_back(symbol, std::move(categories));
        }
    }
    return state;
}

void SemanticAnalyzer::restoreFnCategories(
    const FnCategoryState& state) {
    for (const auto& [symbol, categories] : state) {
        size_t index = 0;
        ResolvedType restored = symbol->type;
        if (applyCategories(restored, categories, index) &&
            index == categories.size()) {
            symbol->type = restored;
        }
    }
}

void SemanticAnalyzer::joinFnCategories(
    const FnCategoryState& entry,
    const std::vector<FnCategoryState>& ends, bool includeEntry) {
    if (ends.empty()) {
        // Every branch terminates: the merge is unreachable and
        // the entry state is the only honest one to keep.
        restoreFnCategories(entry);
        return;
    }
    FnCategoryState joined;
    for (const auto& [symbol, entryCategories] : entry) {
        std::vector<TypeCategory> categories =
            includeEntry ? entryCategories
                         : std::vector<TypeCategory>(
                               entryCategories.size(),
                               TypeCategory::Unknown);
        bool firstEnd = !includeEntry;
        for (const FnCategoryState& end : ends) {
            const auto found = std::find_if(
                end.begin(), end.end(),
                [&](const auto& item) { return item.first == symbol; });
            const std::vector<TypeCategory>& endCategories =
                found != end.end() && found->second.size() ==
                                         categories.size()
                    ? found->second
                    : entryCategories;
            if (firstEnd) {
                categories = endCategories;
                firstEnd = false;
                continue;
            }
            for (size_t i = 0; i < categories.size(); ++i) {
                categories[i] =
                    joinCategory(categories[i], endCategories[i]);
            }
        }
        joined.emplace_back(symbol, std::move(categories));
    }
    restoreFnCategories(joined);
}

void SemanticAnalyzer::copyFnCategories(
    ResolvedType& target, const ResolvedType& source) {
    if (!target.viewKind.empty() || target.name != source.name ||
        target.params.size() != source.params.size() ||
        !typeContainsFnDeep(target)) {
        return;
    }
    target.category = source.category;
    for (size_t i = 0; i < target.params.size(); ++i) {
        copyFnCategories(target.params[i], source.params[i]);
    }
}

void SemanticAnalyzer::joinFnCategoryTree(
    ResolvedType& common, const ResolvedType& branch) {
    if (common.name != branch.name ||
        common.params.size() != branch.params.size()) {
        return;
    }
    if (common.name == "Fn") {
        common.category =
            joinCategory(common.category, branch.category);
    }
    for (size_t i = 0; i < common.params.size(); ++i) {
        joinFnCategoryTree(common.params[i], branch.params[i]);
    }
}

ResolvedType SemanticAnalyzer::analyzeClosureExpr(
    ClosureExpr* closure, const ResolvedType* expectedType) {
    const bool expectedFn = expectedType && expectedType->name == "Fn" &&
        !expectedType->params.empty();
    if (expectedFn && expectedType->params.size() - 1 != closure->params.size()) {
        reportError(
            closure,
            "Closure takes " + std::to_string(closure->params.size()) +
                " parameter(s), but the expected type " + expectedType->describeDiagnostic() +
                " takes " + std::to_string(expectedType->params.size() - 1) + ".", "CAT0104");
    }

    std::vector<ResolvedType> paramTypes;
    std::unordered_set<std::string> seenParams;
    for (size_t i = 0; i < closure->params.size(); ++i) {
        ClosureParam& param = closure->params[i];
        if (!seenParams.insert(param.name).second) {
            reportError(param.span, "Duplicate closure parameter: " + param.name, "CAT0105");
        }
        if (param.type) {
            paramTypes.push_back(resolveTypeNode(param.type.get(), {}));
        } else if (expectedFn && i + 1 < expectedType->params.size()) {
            paramTypes.push_back(expectedType->params[i]);
        } else {
            reportError(
                param.span,
                "Cannot infer the type of closure parameter '" + param.name +
                    "'. Hint: annotate it, `|" + param.name +
                    ": Int32| ...`, or pass the closure where a "
                    "`fn(...) -> ...` type is expected.", "CAT0117");
            paramTypes.push_back(makeUnknownType());
        }
    }

    // Captures resolve against the enclosing scope, before the
    // closure parameters are defined.
    CaptureCollector collector;
    std::unordered_set<std::string> bound;
    for (const auto& param : closure->params) {
        bound.insert(param.name);
    }
    collector.expr(closure->bodyExpr.get(), bound);
    collector.block(closure->bodyBlock.get(), bound);
    closure->captures.clear();
    std::unordered_map<std::string, bool> captureIsView;
    for (const std::string& name : collector.uses) {
        const auto symbol = lookupSymbol(name);
        if (!symbol || symbol->kind != SymbolKind::Variable) {
            continue;
        }
        if (symbol->isStatic) {
            // A static is not captured: the outlined body
            // names the module static directly, exactly like
            // a named `fn` body does. Capturing it copied the
            // Pool bits into the closure environment, so
            // `pool.take()` inside the body claimed a copy
            // instead of the static (check passed, native
            // admission then rejected the mutated capture
            // with a hint a static cannot follow). A local
            // shadowing the static's name resolves to the
            // local symbol and captures normally.
            continue;
        }
        if (containsRawBorrowType(symbol->type)) {
            reportError(
                closure,
                rawBorrowConfinementMessage("be captured by a closure"),
                "CAT0115");
        }
        ClosureCapture capture;
        capture.name = name;
        capture.type = symbol->type.describeQualified();
        capture.bindingKey = symbol->backendBindingKey;
        capture.isMutable = symbol->isMutable;
        // Writing through a local alias of a borrowed-view
        // capture is writing through the capture itself
        // (see CaptureCollector alias tracking); an owned
        // copy alias is a plain local write and stays out.
        const bool mutated =
            std::find(collector.mutations.begin(),
                      collector.mutations.end(), name) !=
                collector.mutations.end() ||
            (symbol->type.isView() &&
             collector.aliasMutations.contains(name));
        capture.isMutated = mutated;
        captureIsView[name] = symbol->type.isView();
        closure->captures.push_back(std::move(capture));
        // A `move` capture of a borrowed view (`Str`, `ref T`,
        // `Span`, a carrier wrapping one) copies the view bits
        // into the heap environment; it does not own the viewed
        // storage. That is admitted exactly like the `Span`
        // and `Maybe[Str]` spellings (integration batch 30 parity: the
        // top-level `Str`/`ref` form was the odd one out): the
        // ownership capture guard keeps the owner alive and
        // unmutated while the closure may still run, and
        // returning or parameter-storing the closure is
        // CAT0202 at `check`, so the environment never
        // dangles.
        if (!closure->isMove && mutated) {
            reportError(
                closure,
                "Closure captures '" + name +
                    "' by borrow, so it cannot assign to it. Hint: write "
                    "`move |...| -> { ... }` to take ownership of '" + name +
                    "', or return the new value and assign it outside.", "CAT0114");
        }
        if (closure->isMove && !symbol->isMutable && mutated) {
            reportError(
                closure,
                "Closure assigns to captured '" + name +
                    "', but '" + name + "' is declared with `val`. Hint: "
                    "declare it with `var` before capturing it by `move`.", "CAT0112");
        }
        // A mutated carrier capture (`cell: ref mut
        // Maybe[String]` from `pool.get_mut(id)`, assigned
        // inside a `move` closure) cannot write through: the
        // environment holds a snapshot of the pointee bits,
        // not the owner's slot, so the assignment would land
        // in the snapshot (dropping the owner's value a
        // second time) and never reach the owner. This used
        // to pass `check` and fail native admission on the
        // doubled `ref mut ref mut` spelling; it is one
        // coded frontend error instead. Reading the carrier
        // inside the closure stays exact.
        if (closure->isMove && symbol->type.isView() &&
            mutated) {
            reportError(
                closure,
                "Closure assigns through captured '" + name +
                    "', but '" + name + "' is a borrowed view (`" +
                    symbol->type.describeDiagnostic() +
                    "`), so the closure environment holds a copy of "
                    "the viewed bits and the assignment cannot reach "
                    "the owner. Hint: assign through '" + name +
                    "' outside the closure, capture the owning value "
                    "by `move`, or return the new value and assign it "
                    "outside.", "CAT0114");
        }
    }

    const ResolvedType expectedReturn = expectedFn
        ? expectedType->params.back()
        : makeUnknownType();

    // The body runs later, against its environment: assigning
    // a captured Fn slot inside it (a `move` capture's
    // environment slot, never the outer binding) must not
    // restamp the outer slot's category at the creation point.
    const FnCategoryState outerCategories = snapshotFnCategories();
    enterSemanticScope();
    for (size_t i = 0; i < closure->params.size(); ++i) {
        defineVariable(
            closure->params[i].name,
            paramTypes[i],
            false,
            "Duplicate closure parameter: " + closure->params[i].name,
            closure->params[i].span,
            std::nullopt,
            nullptr,
            &closure->params[i].backendBindingKey,
            BindingOrigin::Parameter);
    }

    // `return` inside a closure leaves the closure (PRD section 22
    // point 10), and `stop`/`skip` cannot target an outer loop.
    FunctionSignature closureSignature;
    closureSignature.paramTypes = paramTypes;
    closureSignature.returnType = expectedReturn;
    const FunctionSignature* previousSignature = currentSignature;
    const int previousLoopDepth = loopDepth;
    const int previousRawDepth = rawDepth;
    currentSignature = &closureSignature;
    loopDepth = 0;
    rawDepth = 0;

    ResolvedType returnType;
    if (closure->bodyBlock) {
        // Without an expected `fn` type, the closure's own
        // returns determine each other exactly like sibling
        // branches: a bare-case return defers until a concrete
        // sibling return (or the tail) proves its type, and
        // returns that disagree are one CAT0101. Agreement of
        // bare cases alone determines nothing.
        std::vector<Expr*> resultExprs;
        if (!expectedFn) {
            collectClosureResultExprs(closure, resultExprs);
            for (size_t i = 0; i < resultExprs.size(); ++i) {
                registerDeferredBareCase(resultExprs[i], i);
            }
        }
        returnType = analyzeBlockValue(
            closure->bodyBlock.get(),
            expectedFn ? &expectedReturn : nullptr);
        if (!expectedFn && !resultExprs.empty()) {
            std::vector<ResolvedType> resultTypes;
            for (Expr* result : resultExprs) {
                const ResolvedType* actual = lookupExprType(result);
                resultTypes.push_back(actual ? *actual
                                             : makeUnknownType());
            }
            resolveDeferredBranchTails(resultExprs, resultTypes,
                                       "return");
            // An implicit fall-through is a Unit result: an
            // explicit `return 1` in one branch and no tail
            // value is a mismatch, not an Int32 closure.
            const bool hasTail = !closure->bodyBlock->statements.empty() &&
                dynamic_cast<ExprStmt*>(
                    closure->bodyBlock->statements.back().get()) &&
                dynamic_cast<ExprStmt*>(
                    closure->bodyBlock->statements.back().get())->expr;
            const bool fallsThrough =
                returnType.name != "Never" && !hasTail;
            std::optional<ResolvedType> common;
            const Expr* commonExpr = nullptr;
            bool mismatchReported = false;
            const auto consider = [&](const ResolvedType& raw,
                                      const Expr* at) {
                if (mismatchReported || raw.isUnknown() ||
                    raw.isOpaqueExternal() || raw.name == "Never") {
                    return;
                }
                const ResolvedType candidate =
                    normalizeInferredLiteralType(raw);
                if (!common.has_value()) {
                    common = candidate;
                    commonExpr = at;
                    return;
                }
                if (sameType(*common, candidate) ||
                    canAssignType(candidate, *common)) {
                    return;
                }
                if (canAssignType(*common, candidate)) {
                    common = candidate;
                    commonExpr = at;
                    return;
                }
                reportError(
                    at ? static_cast<const AstNode*>(at)
                       : static_cast<const AstNode*>(closure),
                    "Closure returns " + candidate.describeDiagnostic() +
                        " here, but another return produces " +
                        common->describeDiagnostic() +
                        ". Hint: every return and the tail of a "
                        "closure must produce one type; make this "
                        "return `" +
                        common->describeDiagnostic() +
                        "`, or change the other returns to `" +
                        candidate.describeDiagnostic() + "`.",
                    "CAT0101");
                mismatchReported = true;
                (void)commonExpr;
            };
            for (size_t i = 0; i < resultExprs.size(); ++i) {
                // A result that was never reached (after a
                // terminating statement) carries no type and
                // determines nothing.
                if (lookupExprType(resultExprs[i])) {
                    consider(resultTypes[i], resultExprs[i]);
                }
            }
            if (fallsThrough) {
                consider(makePlainType("Unit"), nullptr);
            }
            if (common.has_value()) {
                returnType = *common;
            } else if (returnType.name == "Never") {
                const bool anyUnknown = std::any_of(
                    resultTypes.begin(), resultTypes.end(),
                    [](const ResolvedType& type) {
                        return type.isUnknown();
                    });
                returnType = anyUnknown ? makeUnknownType()
                                        : makePlainType("Unit");
            }
        } else if (returnType.name == "Never" && !expectedFn) {
            std::vector<ResolvedType> returned;
            collectReturnTypes(*this, closure->bodyBlock.get(), returned);
            for (const ResolvedType& candidate : returned) {
                if (candidate.name != "Never") {
                    returnType = candidate;
                    break;
                }
            }
            if (returnType.name == "Never") {
                returnType = makePlainType("Unit");
            }
        }
        if (expectedFn && returnType.name != "Never" &&
            !canAssignType(normalizeInferredLiteralType(returnType), expectedReturn) &&
            !canCopyOutPlain(returnType, expectedReturn)) {
            reportError(
                closure,
                "Closure body returns " + returnType.describeDiagnosticWithOrigin() +
                    ", but the expected type " + expectedType->describeDiagnostic() +
                    " returns " + expectedReturn.describeDiagnosticWithOrigin() + ".", "CAT0101");
        }
    } else {
        returnType = analyzeExpr(
            closure->bodyExpr.get(),
            expectedFn ? &expectedReturn : nullptr);
        if (expectedFn && !canAssignType(returnType, expectedReturn) &&
            !canCopyOutPlain(returnType, expectedReturn)) {
            reportError(
                closure->bodyExpr.get(),
                "Closure body returns " + returnType.describeDiagnosticWithOrigin() +
                    ", but the expected type " + expectedType->describeDiagnostic() +
                    " returns " + expectedReturn.describeDiagnosticWithOrigin() + ".", "CAT0101");
        }
    }

    // A `ref mut self` method call on a capture mutates the
    // capture's storage across calls, like an assignment to it:
    // a borrow closure may not do it, and a `move` closure must
    // receive the capture as its environment slot (`ref mut T`
    // in the outlined body), not a per-call copy whose mutation
    // would be lost or alias the owner's storage.
    for (const auto& [root, callee] : collector.methodCalls) {
        const auto method = lookupMethodSignature(callee);
        if (!method.has_value() || method->receiverType.viewKind != "ref mut") {
            continue;
        }
        for (ClosureCapture& capture : closure->captures) {
            if (capture.name != root || capture.isMutated) {
                continue;
            }
            capture.isMutated = true;
            if (!closure->isMove) {
                reportError(
                    closure,
                    "Closure captures '" + root +
                        "' by borrow, so it cannot mutate it. Hint: write "
                        "`move |...| -> { ... }` to take ownership of '" +
                        root + "', or return the new value and assign it "
                        "outside.", "CAT0114");
            } else if (!capture.isMutable) {
                reportError(
                    closure,
                    "Closure mutates captured '" + root +
                        "', but '" + root +
                        "' is declared with `val`. Hint: declare it with "
                        "`var` before capturing it by `move`.", "CAT0112");
            } else if (
                capture.type.rfind("ref ", 0) == 0 ||
                capture.type.rfind("ref mut ", 0) == 0 ||
                capture.type.rfind("ref[", 0) == 0 ||
                capture.type.rfind("ref mut[", 0) == 0) {
                // Mutating method on a carrier capture: the
                // environment snapshot cannot write through to
                // the owner (see the assignment form above).
                reportError(
                    closure,
                    "Closure mutates captured '" + root +
                        "' through a method call, but '" + root +
                        "' is a borrowed view (`" + capture.type +
                        "`), so the closure environment holds a copy "
                        "of the viewed bits and the mutation cannot "
                        "reach the owner. Hint: mutate through '" +
                        root +
                        "' outside the closure, or capture the owning "
                        "value by `move`.", "CAT0114");
            }
        }
    }

    // A helper call lending a capture `ref mut`
    // (`grow(text)` inside the body) mutates the capture
    // exactly like a mutating method call: a borrow
    // closure may not do it, a `move` closure over a
    // borrowed view cannot write through its snapshot,
    // and an owned `var` capture lends its environment
    // slot. This used to pass `check` and fail native
    // admission as unsupported.
    for (const auto& candidate : collector.refMutArgCalls) {
        const auto* call =
            dynamic_cast<const CallExpr*>(candidate.call);
        if (!call) {
            continue;
        }
        std::optional<ResolvedType> paramType;
        if (const auto* ident = dynamic_cast<const IdentExpr*>(
                call->callee.get())) {
            if (const auto signature =
                    lookupFunctionSignature(ident->name);
                signature &&
                candidate.argIndex <
                    signature->paramTypes.size()) {
                paramType =
                    signature->paramTypes[candidate.argIndex];
            } else if (const auto symbol =
                           lookupSymbol(ident->name);
                       symbol && symbol->type.name == "Fn" &&
                       candidate.argIndex + 1 <
                           symbol->type.params.size()) {
                paramType =
                    symbol->type.params[candidate.argIndex];
            }
        } else if (dynamic_cast<const MemberExpr*>(
                       call->callee.get())) {
            if (const auto method =
                    lookupMethodSignature(call->callee.get());
                method &&
                candidate.argIndex <
                    method->function.paramTypes.size()) {
                paramType = method->function
                                .paramTypes[candidate.argIndex];
            }
        }
        if (!paramType.has_value() ||
            paramType->viewKind != "ref mut") {
            continue;
        }
        for (ClosureCapture& capture : closure->captures) {
            if (capture.name != candidate.root ||
                capture.isMutated) {
                continue;
            }
            const bool isView =
                captureIsView.contains(candidate.root) &&
                captureIsView[candidate.root];
            if (candidate.viaAlias && !isView) {
                continue;
            }
            capture.isMutated = true;
            if (!closure->isMove) {
                reportError(
                    closure,
                    "Closure captures '" + candidate.root +
                        "' by borrow, so it cannot mutate it. Hint: write "
                        "`move |...| -> { ... }` to take ownership of '" +
                        candidate.root +
                        "', or return the new value and assign it "
                        "outside.",
                    "CAT0114");
            } else {
                if (!capture.isMutable) {
                    reportError(
                        closure,
                        "Closure mutates captured '" +
                            candidate.root + "', but '" +
                            candidate.root +
                            "' is declared with `val`. Hint: declare it with "
                            "`var` before capturing it by `move`.",
                        "CAT0112");
                }
                if (isView) {
                    reportError(
                        closure,
                        "Closure assigns through captured '" +
                        candidate.root + "', but '" +
                        candidate.root +
                        "' is a borrowed view (`" + capture.type +
                        "`), so the closure environment holds a copy of "
                        "the viewed bits and the assignment cannot reach "
                        "the owner. Hint: assign through '" +
                        candidate.root +
                        "' outside the closure, capture the owning value "
                        "by `move`, or return the new value and assign it "
                        "outside.",
                        "CAT0114");
                }
            }
        }
    }

    currentSignature = previousSignature;
    loopDepth = previousLoopDepth;
    rawDepth = previousRawDepth;
    exitSemanticScope();
    restoreFnCategories(outerCategories);

    ResolvedType type;
    type.name = "Fn";
    // Borrow capture is borrowed storage: the value may be bound and
    // called locally, but returning or storing it is rejected until
    // it is written with `move`. A move closure owns its capture
    // environment, so the closure value itself is owned (moved, not
    // copied, and dropped exactly once) even when every capture is
    // a plain scalar. A non-capturing closure owns nothing.
    type.category = closure->captures.empty()
        ? TypeCategory::Plain
        : (closure->isMove ? TypeCategory::Owned : TypeCategory::View);
    type.params = paramTypes;
    type.params.push_back(expectedFn ? expectedReturn
                                    : normalizeInferredLiteralType(returnType));
    return type;
}

ResolvedType SemanticAnalyzer::analyzeFStringExpr(FStringExpr* fstring) {
    for (auto& part : fstring->parts) {
        if (!part.expr) {
            continue;
        }
        ResolvedType partType;
        const bool bareShowHandled =
            analyzeBareCaseShowContext(part.expr.get(), partType, false);
        if (!bareShowHandled) {
            partType = analyzeExpr(part.expr.get());
        }
        if (partType.isOpaqueExternal()) {
            reportError(
                part.expr.get(),
                opaqueExternalValueUseMessage(partType, "f-string interpolation"), "CAT0115");
            continue;
        }
        if (containsRawBorrowType(partType)) {
            reportError(
                part.expr.get(),
                rawBorrowConfinementMessage(
                    "be interpolated into an f-string"),
                "CAT0115");
            continue;
        }
        if (!partType.isUnknown() && !typeHasShow(partType)) {
            const std::string builtin_hint =
                noShowDefaultHint(partType, "Show");
            reportError(
                part.expr.get(),
                "F-string interpolation requires the `Show` contract, but `" +
                    partType.describeDiagnostic() +
                    "` does not implement `Show`." +
                    (builtin_hint.empty()
                         ? " Hint: implement `Show` for the type "
                           "(`implements " +
                               partType.name +
                               " with Show`), or interpolate a field "
                               "that already has `Show`, such as an "
                               "Int32 or Str field."
                         : builtin_hint) +
                    " There is no format mini-language; format with an "
                    "ordinary method first.", "CAT0109");
        }
    }
    // Expansion is compile-time string addition producing owned text.
    return makeOwnedType("String");
}

std::optional<ResolvedType> SemanticAnalyzer::closureFieldType(
    const MemberExpr* member, const ResolvedType& receiverType) {
    // A closure stored in a field: the declared field signature
    // is the callee type for every receiver form (binding,
    // temporary, nested projection, element, borrowed payload),
    // instantiated for a generic shape and adapted through a
    // `ref` receiver exactly like a plain field read. It wins
    // over a same-named method, as it already did for a named
    // receiver.
    if (receiverType.isUnknown()) {
        return std::nullopt;
    }
    if (const ShapeInfo* shape = lookupShapeForType(receiverType);
        shape != nullptr &&
        shape->fields.find(member->member) != shape->fields.end()) {
        ResolvedType fieldType = instantiateGenericType(
            shape->fields.at(member->member),
            shape->typeParams,
            receiverType.params,
            "shape '" + receiverType.name + "'");
        if (shape->isViewShape) {
            fieldType = bindFormalScopeName(
                fieldType, shape->scopeParamName, receiverType.scopeName);
        }
        ResolvedType adapted = adaptMemberType(receiverType, fieldType);
        if (adapted.name == "Fn" && !adapted.params.empty()) {
            // Same field-visibility rule as a plain field read;
            // reported here only on the closure path so a
            // non-closure field keeps its existing single
            // diagnostic in the method path.
            if (shape->isForeign && !shape->isViewShape &&
                !shape->sharedFields.contains(member->member)) {
                reportError(
                    spanOr(member->memberSpan, member->span),
                    "Field '" + member->member + "' of " +
                        receiverType.describeDiagnosticWithOrigin() +
                        " is private to its defining module: only "
                        "`share` fields are visible here. Hint: use a "
                        "`share fn` method from its module, or declare "
                        "the field `share " +
                        member->member + ": ...` there.", "CAT0110");
            }
            return adapted;
        }
        return std::nullopt;
    }
    if (receiverType.name == "Tuple") {
        const auto index = parseTupleProjectionIndex(member->member);
        if (index.has_value() && *index < receiverType.params.size()) {
            ResolvedType adapted =
                adaptMemberType(receiverType, receiverType.params[*index]);
            if (adapted.name == "Fn" && !adapted.params.empty()) {
                return adapted;
            }
        }
    }
    return std::nullopt;
}

} // namespace claw::frontend
